import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.WreathProducts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Tree
open Filter Topology RegularWreathProduct Wreath

theorem exists_difference_of_action {G Ω : Type} [Group G] [MulAction G Ω] {p m : ℕ} (hp : p.Prime)
    {x : G} (hx : ∀ ω : Ω, x ^ p ^ m • ω = ω) (f : Ω → ZMod p) (hf : ∀ ω, f (x • ω) = f ω)
    (h0 : ∀ ω, x • ω = ω → f ω = 0) : ∃ μ : Ω → ZMod p, ∀ ω, μ (x • ω) = μ ω + f ω := by
  let s := MulAction.orbitRel (Subgroup.zpowers x) Ω
  have (ω : Ω) : ∃ k : ℤ, x ^ k • ω = (Quotient.mk s ω).out := by
    obtain ⟨⟨_, k, rfl⟩, h⟩ := Quotient.mk_out (s := s) ω
    exact ⟨k, h⟩
  choose k hk using this
  refine ⟨fun ω => -k ω * f ω, fun ω => ?_⟩
  simp only [hf]
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (MulAction.pow_smul_eq_iff_period_dvd.1 (hx ω))
  obtain rfl | i0 := eq_or_ne i 0
  · simp [h0 ω (by simpa [hi] using MulAction.pow_period_smul x ω)]
  have h : x ^ (-k ω + (k (x • ω) + 1)) • ω = ω := by
    rw [zpow_add, zpow_add_one, mul_smul, mul_smul, zpow_neg, inv_smul_eq_iff, hk, hk]
    exact congrArg _ (Quotient.sound ⟨⟨x, Subgroup.mem_zpowers x⟩, rfl⟩)
  rw [MulAction.zpow_smul_eq_iff_period_dvd, hi, Nat.cast_pow] at h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ((dvd_pow_self _ i0).trans h)
  push_cast at this
  linear_combination -this * f ω

variable {G : Type} [Group G] [TopologicalSpace G] (Γ : Cut G)

theorem eq_of_conj {Q : Type} [Group Q] [Finite Q] {π F : G →* Q} (hπ : IsLocallyConstant π)
    (hF : IsLocallyConstant F) (q : Γ.Vertex → Q) (h1 : q Γ.root = 1)
    (hv : ∀ v, ∀ x ∈ Γ.group v, F x = q v * π x * (q v)⁻¹)
    (he : ∀ e, F (Γ.path e) =
      q (Γ.vertex (.inl (e, true))) * π (Γ.path e) * (q (Γ.vertex (.inl (e, false))))⁻¹) :
    F = π ∧ q = 1 :=
  Prod.mk.inj <| (Γ.universal Q (fun v => π.comp (Γ.group v).subtype) (fun e => π (Γ.path e))
    (fun _ => hπ.comp_continuous continuous_subtype_val)
    fun e => by simpa using congrArg π (Γ.glue e)).unique
      ⟨hF, h1, fun v x => hv v x x.2, he⟩ ⟨hπ, rfl, by simp, by simp⟩

def cross (e : Γ.Edge) (s : Bool) : G := bif s then Γ.path e else (Γ.path e)⁻¹

theorem cross_not (e : Γ.Edge) (s : Bool) : cross Γ e (!s) = (cross Γ e s)⁻¹ := by
  cases s <;> simp [cross]

theorem cross_conj (e : Γ.Edge) (s : Bool) :
    cross Γ e s * Γ.loop (.inl (e, !s)) * (cross Γ e s)⁻¹ = (Γ.loop (.inl (e, s)))⁻¹ := by
  cases s <;> simp [cross, eq_inv_of_mul_eq_one_right (Γ.glue e), mul_assoc]

variable [IsTopologicalGroup G]

theorem procyclicClosure_le_group (f) : procyclicClosure (Γ.loop f) ≤ Γ.group (Γ.vertex f) :=
  procyclicClosure_le (Γ.isClosed _) (Γ.loop_mem f)

theorem conj_cross_mem {e : Γ.Edge} {s : Bool} {g x : G} :
    (g * cross Γ e s)⁻¹ * x * (g * cross Γ e s) ∈ procyclicClosure (Γ.loop (.inl (e, !s))) ↔
      g⁻¹ * x * g ∈ procyclicClosure (Γ.loop (.inl (e, s))) := by
  rw [← procyclicClosure_inv (Γ.loop (.inl (e, s))), ← cross_conj, mem_procyclicClosure_conj]
  simp only [mul_inv_rev, mul_assoc]

variable [CompactSpace G]

theorem eventually_mul_eq {A : Type} {f : G → A} (hf : IsLocallyConstant f) :
    ∀ᶠ n in 𝓝 1, ∀ g, f (g * n) = f g := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun n g => f (g * n) = f g) fun g _ => ?_).mono fun n h g => h g trivial
  filter_upwards [(hf.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, g),
    (hf.comp_continuous continuous_snd).eventually_eq ((1 : G), g)] with z h h'
  exact h.trans (by simpa using h'.symm)

theorem eventually_mul_notMem {S T : Set G} (hS : IsClosed S) (hT : IsClosed T) {f : G → G}
    (hf : Continuous f) (h : ∀ g ∈ S, f g ∉ T) : ∀ᶠ n in 𝓝 1, ∀ g ∈ S, f g * n ∉ T :=
  hS.isCompact.eventually_forall_of_forall_eventually fun g hg =>
    (hT.isOpen_compl.preimage (by fun_prop : Continuous fun z : G × G => f z.2 * z.1)).mem_nhds
      (by simpa using h g hg)

variable [TotallyDisconnectedSpace G]

theorem exists_factor {ι A : Type} [Finite ι] {f : ι → G → A} (hf : ∀ i, IsLocallyConstant (f i)) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : G →* Q) (f' : ι → Q → A),
      IsLocallyConstant π ∧ Function.Surjective π ∧ f = fun i g => f' i (π g) := by
  obtain ⟨N, hN⟩ := exists_openNormal (eventually_all.2 fun i => eventually_mul_eq (hf i))
  refine ⟨G ⧸ N.toSubgroup, _, inferInstance, _, fun i q => f i q.out, isLocallyConstant_mk N,
    QuotientGroup.mk_surjective, funext₂ fun i g => ?_⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup g
  exact (hN n n.2 i g).symm.trans (congrArg _ hn.symm)

variable {A : Type} [AddCommGroup A] [Finite A]

theorem connected (ν : Γ.Vertex → G → A) (hν : ∀ v, IsLocallyConstant (ν v))
    (hv : ∀ v g, ∀ d ∈ Γ.group v, ν v (g * d) = ν v g)
    (he : ∀ e g, ν (Γ.vertex (.inl (e, false))) (g * Γ.path e) = ν (Γ.vertex (.inl (e, true))) g)
    (v : Γ.Vertex) (g : G) : ν v g = ν Γ.root 1 := by
  obtain ⟨Q, _, _, π, ν, hπ, hs, rfl⟩ := exists_factor hν
  simp only [map_mul] at hv he
  obtain ⟨hF, hq⟩ := eq_of_conj Γ (π := inl.comp π)
    (F := ((MulAut.conj (ofPeriods (ν Γ.root) 1)⁻¹).toMonoidHom.comp inl).comp π) (hπ.comp _)
    (by rw [MonoidHom.coe_comp]; exact hπ.comp _)
    (fun v => (ofPeriods (ν Γ.root) 1)⁻¹ * ofPeriods (ν v) 1) (inv_mul_cancel _)
    (fun v x hx => ext_period (by simp) (hs.forall.2 fun g => by simp [hv v g x hx, add_assoc]))
    fun e => ext_period (by simp) (hs.forall.2 fun g => by simp [he e g, add_assoc])
  have h1 : ν Γ.root (π g) = ν v (π g) := by
    simpa [neg_add_eq_zero] using congrArg (fun q => period (q v) (π g)) hq
  have h2 : ν Γ.root 1 = ν Γ.root (π g) := by
    simpa [neg_add_eq_zero] using congrArg (period · 1) (DFunLike.congr_fun hF g)
  simpa using (h2.trans h1).symm

theorem acyclic (μ : Γ.Edge → G → A) (hμ : ∀ e, IsLocallyConstant (μ e))
    (he : ∀ e g, μ e (g * Γ.loop (.inl (e, true))) = μ e g) :
    ∃ ν : Γ.Vertex → G → A, (∀ v, IsLocallyConstant (ν v)) ∧
      (∀ v g, ∀ d ∈ Γ.group v, ν v (g * d) = ν v g) ∧ ∀ e g,
      ν (Γ.vertex (.inl (e, false))) (g * Γ.path e) = ν (Γ.vertex (.inl (e, true))) g + μ e g := by
  obtain ⟨Q, _, _, π, μ, hπ, hs, rfl⟩ := exists_factor hμ
  obtain ⟨⟨F, q⟩, ⟨hF, h1, hv, ht⟩, -⟩ := Γ.universal (Multiplicative A ≀ᵣ Q)
    (fun v => inl.comp (π.comp (Γ.group v).subtype)) (fun e => ofPeriods (μ e) (π (Γ.path e)))
    (fun _ => (hπ.comp_continuous continuous_subtype_val).comp inl) fun e => by
      refine ext_period (by simpa using congrArg π (Γ.glue e)) (hs.forall.2 fun g => ?_)
      have := he e (g * (Γ.path e * Γ.loop (.inl (e, false)) * (Γ.path e)⁻¹))
      rw [mul_assoc g, Γ.glue] at this
      simpa [add_neg_eq_zero, mul_assoc] using this
  dsimp only at hF h1 hv ht
  obtain ⟨hr, hq⟩ := eq_of_conj Γ (F := rightHom.comp F) hπ (hF.comp rightHom) (fun v => (q v).right)
    (by simp [h1]) (fun v x hx => by simp [hv v ⟨x, hx⟩]) fun e => by simp [ht e]
  have hr (g) : (F g).right = π g := DFunLike.congr_fun hr g
  have hq (v) : (q v).right = 1 := congrFun hq v
  refine ⟨fun v g => period (F g * q v) 1, fun v => hF.comp fun w => period (w * q v) 1,
    fun v g d hd => ?_, fun e g => ?_⟩
  · simp [hv v ⟨d, hd⟩, mul_assoc]
  · simp [ht e, mul_assoc, hr, hq, add_assoc]

theorem exists_difference {p : ℕ} (hp : p.Prime) {x : G} (hx : IsProP p x) {C : Subgroup G}
    (hC : IsClosed (C : Set G)) {f : G → ZMod p} (hf : IsLocallyConstant f)
    (hr : ∀ g, ∀ c ∈ C, f (g * c) = f g) (hl : ∀ g, f (x * g) = f g)
    (h0 : ∀ g, g⁻¹ * x * g ∈ C → f g = 0) : ∃ μ : G → ZMod p, IsLocallyConstant μ ∧
      (∀ g, ∀ c ∈ C, μ (g * c) = μ g) ∧ ∀ g, μ (x * g) = μ g + f g := by
  obtain ⟨N, hN⟩ := exists_openNormal ((eventually_mul_eq hf).and
    (eventually_mul_notMem (hf {0}).isClosed_compl hC (f := fun g => g⁻¹ * x * g) (by fun_prop)
      fun g hg h => hg (h0 g h)))
  obtain ⟨m, hm⟩ := isProP_iff.1 hx N
  let H := C ⊔ N.toSubgroup
  have hout (g : G) : f (g : G ⧸ H).out = f g := by
    obtain ⟨⟨_, h⟩, e⟩ := QuotientGroup.mk_out_eq_mul H g
    obtain ⟨c, hc, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
    rw [e, ← mul_assoc, (hN n hn).1, hr g c hc]
  have hfix (y g : G) : y • (g : G ⧸ H) = g ↔ g⁻¹ * y * g ∈ H := by
    rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  obtain ⟨μ, hμ⟩ := exists_difference_of_action (Ω := G ⧸ H) hp (x := x) (m := m)
    (QuotientGroup.forall_mk.2 fun g =>
      (hfix _ g).2 (Subgroup.mem_sup_right (N.isNormal'.conj_mem' _ hm g))) (fun q => f q.out)
    (QuotientGroup.forall_mk.2 fun g => (hout (x * g)).trans ((hl g).trans (hout g).symm))
    (QuotientGroup.forall_mk.2 fun g h => (hout g).trans <| by_contra fun hg => by
      obtain ⟨c, hc, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 ((hfix x g).1 h)
      exact (hN n⁻¹ (inv_mem hn)).2 g hg (by simpa [← e] using hc))
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono (H₂ := H) le_sup_right N.isOpen)
  exact ⟨fun g => μ g, (IsLocallyConstant.of_discrete μ).comp_continuous QuotientGroup.continuous_mk,
    fun g c hc => congrArg μ (QuotientGroup.mk_mul_of_mem g (Subgroup.mem_sup_left hc)),
    fun g => hout g ▸ hμ g⟩

theorem fixed_connected {p : ℕ} (hp : p.Prime) {x : G} (hx : IsProP p x)
    (f : Γ.Vertex → G → ZMod p) (hf : ∀ v, IsLocallyConstant (f v))
    (hr : ∀ v g, ∀ d ∈ Γ.group v, f v (g * d) = f v g) (hl : ∀ v g, f v (x * g) = f v g)
    (he : ∀ e g, g⁻¹ * x * g ∈ procyclicClosure (Γ.loop (.inl (e, true))) →
      f (Γ.vertex (.inl (e, false))) (g * Γ.path e) = f (Γ.vertex (.inl (e, true))) g) :
    ∃ a, ∀ v g, g⁻¹ * x * g ∈ Γ.group v → f v g = a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  choose μ hμ hμr hμl using fun e => exists_difference hp hx
    (isClosed_procyclicClosure (Γ.loop (.inl (e, true))))
    (f := fun g => f (Γ.vertex (.inl (e, false))) (g * Γ.path e) - f (Γ.vertex (.inl (e, true))) g)
    (((hf _).comp_continuous (f := (· * Γ.path e)) (by fun_prop)).sub (hf _))
    (fun g c hc => by
      have := hr _ (g * Γ.path e) _ (procyclicClosure_le_group Γ _
        ((conj_cross_mem Γ (e := e) (s := true) (g := 1) (x := c)).2 (by simpa using hc)))
      rw [hr _ g c (procyclicClosure_le_group Γ _ hc)]
      simpa [cross, mul_assoc] using this)
    (fun g => by simp only [mul_assoc, hl]) fun g h => sub_eq_zero.2 (he e g h)
  obtain ⟨ν, hν, hνr, hνe⟩ := acyclic Γ μ hμ fun e g => hμr e g _ (mem_procyclicClosure_self _)
  have h := connected Γ (fun v g => f v g + ν v g - ν v (x * g))
    (fun v => ((hf v).add (hν v)).sub ((hν v).comp_continuous (f := (x * ·)) (by fun_prop)))
    (fun v g d hd => by simp only [← mul_assoc, hr v _ d hd, hνr v _ d hd])
    fun e g => by simp only [← mul_assoc, hνe, hμl]; ring
  refine ⟨_, fun v g hg => .trans ?_ (h v g)⟩
  simp [← hνr v g _ hg, mul_assoc]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Tree
