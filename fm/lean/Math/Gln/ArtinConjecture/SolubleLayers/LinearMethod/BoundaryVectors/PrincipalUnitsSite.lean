import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UniversalSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.OverconvergentValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

attribute [local instance] CoefficientExtension₂.ultra

theorem CoefficientExtension₂.norm_inc (z : Z2 p) : ‖inc z‖ = ‖z.1‖ := PadicComplex.norm_extends p z.1

variable (𝔈) in
theorem CoefficientExtension₂.exists_roots (η : ℤ_[p]ˣ) : ∃ z : Roots p ℂ_[p], ∀ x : ℚ_[p], (z.e (.ofAdd x) : ℂ_[p]) = ex 𝔈 (((η : ℤ_[p]) : ℚ_[p]) * x) :=
  ⟨.map ⟨𝔈.e.comp ⟨(AddMonoidHom.mulLeft ((η : ℤ_[p]) : ℚ_[p])).toMultiplicative, continuous_const_mul ((η : ℤ_[p]) : ℚ_[p])⟩,
    fun x => (𝔈.ker (((η : ℤ_[p]) : ℚ_[p]) * x)).trans (by simp)⟩ (algebraMap (PadicAlgCl p) ℂ_[p]), fun _ => rfl⟩

theorem isPoint_inc : IsPoint (inc (p := p)) := 
  isPoint_of_norm (fun z => (CoefficientExtension₂.norm_inc z).trans_le z.2.2) fun z h => (CoefficientExtension₂.norm_inc z).trans_lt (CoefficientExtension₂.mem_max.1 h)

structure Site.IsUniv (S : Site K E) : Prop where
  surj : ∀ g, ∃ u : Kˣ, ‖(u : K) - 1‖ < 1 ∧ S.π u = g
  inj : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → S.π u = 1 → u = 1
  ℓ_π : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = logNorm (u : K)

variable (K) in
theorem exists_isUniv : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G) (E : Edge p G)
    (S : Site K E), S.IsUniv := by
  have := CoefficientExtension₂.zpFinite p K
  obtain ⟨π, hπ⟩ := CoefficientExtension₂.exists_retract p K
  obtain ⟨ℓ, ne, hℓ⟩ := CoefficientExtension₂.exists_ℓ p K
  have e (u : Kˣ) (hu : ‖(u : K)‖ = 1) : (ℓ (π u)).toAdd = logNorm (u : K) := by
    obtain ⟨n, hn, k⟩ := HasLog.of_norm p hu
    replace k : u ^ n ∈ CoefficientExtension₂.U K := k.trans (Pow.inv_p_lt p)
    have := hℓ ⟨u ^ n, k⟩
    conv_lhs at this => rw [← hπ ⟨u ^ n, _⟩]
    simp only [map_pow π, map_pow ℓ, toAdd_pow] at this
    refine nsmul_right_injective hn (this.trans ((algebraMap ℚ_[p] (PadicAlgCl p)).injective ?_))
    rw [Units.val_pow_eq_pow_val, map_nsmul, logNorm, LocalCharacterWeights.padicLog_algebraNorm_eq_sum hu, LocalCharacterWeights.padicLog_algebraNorm_eq_sum (by rw [norm_pow, hu, one_pow]), (HasLog.of_norm p hu).padicLog_pow]
    simp [Finset.mul_sum]
  exact ⟨CoefficientExtension₂.U K, _, _, this, .of ℓ ⊤ (.subgroup ⊤ isClosed_univ) (ne.imp fun _ h => ⟨trivial, h⟩),
    ⟨π, fun _ _ => trivial, fun u hu => e u hu ▸ Iff.rfl⟩, fun g => ⟨g, g.2, hπ g⟩,
    fun u hu k => congrArg Subtype.val ((hπ ⟨u, hu⟩).symm.trans k), e⟩

namespace Site.IsUniv
variable {S : Site K E} (h : S.IsUniv)
include h

theorem D_eq : E.D = ⊤ := top_unique fun g _ => (h.surj g).elim fun u k => k.2 ▸ S.mem u (Pow.norm_of_sub_one k.1)

theorem exists_unit (g : G) : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ S.π u = g := (h.surj g).imp fun _ k => ⟨Pow.norm_of_sub_one k.1, k.2⟩

theorem exists_sec : ∃ s : G →ₜ* Kˣ, ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → s (S.π u) = u := by
  have := CoefficientExtension₂.zpFinite p K
  let e := MulEquiv.ofBijective (M := CoefficientExtension₂.U K) (N := G) (S.π.comp (CoefficientExtension₂.incl K)) ⟨(injective_iff_map_eq_one _).2 fun u k => Subtype.ext (h.inj u u.2 k),
    fun g => (h.surj g).elim fun u k => ⟨⟨u, k.1⟩, k.2⟩⟩
  exact ⟨(CoefficientExtension₂.incl K).comp ⟨e.symm.toMonoidHom, IsFiniteZpModule.continuous (p := p) e.symm.toMonoidHom⟩,
    fun u k => congrArg Subtype.val (e.symm_apply_apply ⟨u, k⟩)⟩

theorem exists_hom {G' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} (S' : Site K E') :
    ∃ φ : G →ₜ* G', E.IsHom E' φ ∧ ∀ u : Kˣ, ‖(u : K)‖ = 1 → φ (S.π u) = S'.π u := by
  obtain ⟨s, e⟩ := h.exists_sec
  replace e (u : Kˣ) (k : ‖(u : K)‖ = 1) : S'.π.comp s (S.π u) = S'.π u :=
    CoefficientExtension₂.hom_ext p (f := (S'.π.comp s).comp S.π) (fun v => congrArg S'.π (e v v.2)) k
  refine ⟨_, ⟨fun g _ => ?_, fun g _ => ?_⟩, e⟩ <;> obtain ⟨u, k, rfl⟩ := h.exists_unit g <;> rw [e u k]
  exacts [S'.mem u k, (S'.ker u k).trans (S.ker u k).symm]

theorem eventually_far {P : Pt K × Chars G ℂ_[p] → Prop} :
    (∀ᶠ y in S.far 𝔈 ℂ_[p], P y) ↔ ∀ᶠ x in Vec.far 𝔈 K, ∀ δ, S.Lifts δ x.χ → P (x, δ) := by
  refine ⟨fun k => ?_, fun k => eventually_inf_principal.2 ((k.prod_inl _).mono fun y k => k y.2)⟩
  obtain ⟨A, hA, B, hB, H⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 k)
  refine hA.mp (Vec.eventually_far.2 fun j => ?_)
  have p0 := Pow.inv_p_pos p
  have p1 := pow_lt_one₀ p0.le (Pow.inv_p_lt p) j.succ_ne_zero
  obtain ⟨k, hk⟩ := CoefficientExtension₂.exists_pow p K (pow_pos p0 (j + 1))
  obtain ⟨r, -, r1, hr⟩ := Pow.exists_of_pow p ℂ_[p] k p1
  refine (eventually_atTop.1 (eventually_prod_principal_iff.1 ((FarTwistSite.near_all r1).eventually hB))).imp fun n hB x hn hx a δ l => H a ?_ l
  obtain ⟨z, hz⟩ := CoefficientExtension₂.exists_roots 𝔈 x.η
  obtain ⟨δ, rfl⟩ := mul_left_surjective (E.θ z x.n) δ
  refine hB x.n hn (z, δ) fun g _ => hr _ ?_
  obtain ⟨u, hu, rfl⟩ := h.surj g
  replace hu : ‖((u ^ p ^ k : Kˣ) : K) - 1‖ ≤ _ := hk _ hu
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
  generalize u ^ p ^ k = v at hu
  have v1 := Pow.norm_of_sub_one (hu.trans_lt p1)
  have e : (E.θ z x.n (S.π v) : ℂ_[p]) * δ (S.π v) = x.χ v := l v v1
  rw [E.θ_apply, hz, h.ℓ_π v v1, ← mul_div_assoc, ← hx.sm_eq v hu,
    show x.χ v = sm x.χ v * algHom (integerWeights x.χ) v from (inv_mul_cancel_right _ _).symm, Units.val_mul, Units.mul_right_inj] at e
  exact e ▸ FarTwistSite.algHom_near (by positivity) p1 _ hu

theorem exists_character_weights_eq (w : Emb p K → ℤ) : ∃ δ : Chars G ℂ_[p], ∀ ξ, IsOfFinOrder ξ → ∀ z n,
    IsAlg ((E.θ z n * (δ * ξ)).comp S.π) ∧ integerWeights ((E.θ z n * (δ * ξ)).comp S.π) = w := by
  obtain ⟨s, e⟩ := h.exists_sec
  refine ⟨(algHom w).comp s, fun ξ hξ z n => isAlg_of_wt fun σ => (wt_congr ?_ σ).trans
    (((isAlg_algHom w).1 σ).trans (by rw [(isAlg_algHom w).2]))⟩
  obtain ⟨V, hV⟩ := Chars.exists_level hξ
  filter_upwards [(CoefficientExtension₂.isOpen_U K).mem_nhds (one_mem _),
    ((map_continuous S.π).tendsto' 1 1 (map_one _)).eventually ((E.θ_eventually z n).and V.mem_nhds_one)] with u a b
  show E.θ z n (S.π u) * (algHom w (s (S.π u)) * ξ (S.π u)) = _
  rw [b.1, e u a, hV _ b.2, one_mul, mul_one]

variable (𝔈) in
theorem exists_tendsto : ∃ z : Roots p ℂ_[p], ∀ δ,
    Tendsto (fun n => (⟨2 * n, 1, (E.θ z (2 * n) * δ).comp S.π⟩, E.θ z (2 * n) * δ) : ℕ → Pt K × _)
      (atTop ⊓ 𝓟 {n | IsAlg ((E.θ z (2 * n) * δ).comp S.π)}) (S.far 𝔈 ℂ_[p]) := by
  refine (CoefficientExtension₂.exists_roots 𝔈 1).imp fun z hz δ => tendsto_iff_eventually.2 fun P k => eventually_inf_principal.2 ?_
  filter_upwards [(tendsto_id.const_mul_atTop' two_pos).eventually ((S.far_of 1 (by simpa using h.ℓ_π) k).at δ)] with n a b
  simpa using a (even_two_mul n) z 1 hz _ b fun _ _ => rfl

variable (𝔈) in
theorem exists_seq (w : Emb p K → ℤ) : ∃ y : ℕ → Pt K × Chars G ℂ_[p], Tendsto y atTop (S.far 𝔈 ℂ_[p]) ∧
    (∀ n, IsAlg (y n).1.χ ∧ integerWeights (y n).1.χ = w) ∧ ∀ (α : Type) (A : α → E.𝔸 (Z2 p)) (c : ℕ), Bdry.Null c A →
      (∀ r : ℝ, 1 < r → ∀ᶠ n in atTop, ∀ a, ‖E.val inc (A a) (y n).2‖ ≤ r) ∧
      ((∀ a, ¬ IsUnit (A a)) → ∃ r : ℝ, r < 1 ∧ ∀ᶠ n in atTop, ∀ a, ‖E.val inc (A a) (y n).2‖ ≤ r) := by
  obtain ⟨δ, hδ⟩ := h.exists_character_weights_eq w
  obtain ⟨z, l⟩ := h.exists_tendsto 𝔈
  replace hδ := hδ 1 .one z
  rw [mul_one] at hδ
  replace l := (l δ).mono_left (le_inf le_rfl (le_principal_iff.2 (univ_mem' fun _ => (hδ _).1)))
  have n : Tendsto (fun n => E.θ z (2 * n) * δ) atTop (E.near ℂ_[p]) := (l.mono_right inf_le_left).snd
  have t (ρ : ℝ) (m : ℕ) : Tendsto (fun χ => ρ / ‖E.t χ‖ ^ m) (E.near ℂ_[p]) (𝓝 ρ) := by
    simpa [div_eq_mul_inv] using (((E.tendsto_norm_t ℂ_[p]).pow m).inv₀ (by simp)).const_mul ρ
  refine ⟨_, l, fun _ => hδ _, fun α A c ⟨⟨m, hm⟩, _⟩ => ?_⟩
  have o := n.eventually (E.eventually_conv (isPoint_inc (p := p)) c)
  refine ⟨fun r hr => ?_, fun k => ?_⟩
  · filter_upwards [o, n.eventually ((t 1 m).eventually_le_const hr)] with n o k a
    exact (o.norm_le (hm a)).trans ((one_div _).ge.trans k)
  obtain ⟨ρ, -, ρ1, hρ⟩ := Chars.exists_ball (p := p) δ
  obtain ⟨r, r0, r1⟩ := exists_between (max_lt ρ1 (Pow.inv_p_lt p))
  refine ⟨r, r1, ?_⟩
  filter_upwards [o, n.eventually ((t _ (c + m)).eventually_le_const r0)] with n o b a
  refine (CoefficientExtension₂.norm_of_mem o (CoefficientExtension₂.norm_ev isPoint_inc (fun z => (CoefficientExtension₂.norm_inc z).trans_le z.2.2) (fun z hz => le_max_of_le_right ?_)
    fun d _ e => le_max_of_le_left ?_) (hm a) (not_not.1 (mt (E.isUnit_iff h.D_eq).2 (k a)))).trans b
  · rwa [maximalIdeal_Z2, Ideal.mem_span_singleton, ← pow_one (p : Z2 p), CoefficientExtension₂.pow_dvd, pow_one, ← CoefficientExtension₂.norm_inc] at hz
  · simpa [E.θ_eq_one _ _ e] using hρ d trivial

theorem eq_zero (w : Emb p K → ℤ) {A : E.𝔸 (Z2 p)} (hA : A.IsOver)
    (e : ∀ᶠ y in S.far 𝔈 ℂ_[p], integerWeights y.1.χ = w → E.val inc A y.2 = 0) : A = 0 := by
  obtain ⟨δ, hδ⟩ := h.exists_character_weights_eq w
  obtain ⟨z, l⟩ := h.exists_tendsto 𝔈
  exact E.eq_zero isPoint_inc z ((algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective) hA δ fun ξ k =>
    (tendsto_id.const_mul_atTop' two_pos).frequently ((eventually_inf_principal.1 ((l (δ * ξ)).eventually e)).mono
      fun n a => a (hδ ξ k _ _).1 (hδ ξ k _ _).2).frequently

end Site.IsUniv

theorem exists_op {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Matrix ι ι (Q2 p)} (hΓ : IsUnit Γ) {c : ℕ}
    {A : Pole p ι → E.𝔸 (Z2 p)} (hA : Bdry.Null c A) : ∃ (B : Pole p ι → E.𝔸 (Z2 p)) (c' : ℕ), Bdry.Null c' B ∧
      (∀ b, Sums c' (fun a => 𝔈.mat Γ a b • A a) (B b)) ∧
      ∀ᶠ δ in E.near ℂ_[p], ∀ b, E.val inc (B b) δ = 𝔈.op Γ (fun a => E.val inc (A a) δ) b := by
  obtain ⟨B, hB, l⟩ := CoefficientExtension₂.exists_mat hA (M := fun a b => algebraMap (Z2 p) _ (𝔈.mat Γ a b)) fun a k => by
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 (𝔈.null_mat hΓ a) _ (pow_pos (Pow.inv_p_pos p) k)] with b hb
    obtain ⟨z, e⟩ := CoefficientExtension₂.pow_dvd.2 hb.le
    rw [e, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (E.natCast_mem_I _) k)
  simp only [← CoefficientExtension₂.smul_eq] at l
  refine ⟨B, _, hB, fun b j => (l b j).mono fun s h => by rw [← neg_sub, mul_neg]; exact h.neg, ?_⟩
  obtain ⟨⟨m, h1⟩, m', h2⟩ := And.intro (CoefficientExtension₂.null_mono hA c.le_succ).1 hB.1
  filter_upwards [E.eventually_conv (isPoint_inc (p := p)) (c + 1), CoefficientExtension₂.val_smul isPoint_inc ⟨c, hA⟩] with δ o e b
  refine (HasSum.tsum_eq (L := .unconditional _) ((o.tendsto (h2 b) (l b)).congr fun s => ?_)).symm
  rw [o.val_sum s fun a _ => CoefficientExtension₂.over_smul _ (h1 a)]
  exact Finset.sum_congr rfl fun a _ => (e _ a).trans (Algebra.smul_def (𝔈.mat Γ a b).1 _).symm

theorem Site.of_near (S : Site K E) {C : Type} [NormedField C] [Algebra ℂ_[p] C] {P : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, P χ) :
    ∀ᶠ y in S.far 𝔈 C, P y.2 := (h.prod_inr _).filter_mono inf_le_left
theorem Site.of_far (S : Site K E) {C : Type} [NormedField C] [Algebra ℂ_[p] C] {P : Pt K → Prop} (h : ∀ᶠ x in Vec.far 𝔈 K, P x) :
    ∀ᶠ y in S.far 𝔈 C, P y.1 := (h.prod_inl _).filter_mono inf_le_left
theorem Site.ev_lifts (S : Site K E) {C : Type} [NormedField C] [Algebra ℂ_[p] C] : ∀ᶠ y in S.far 𝔈 C, S.Lifts y.2 y.1.χ :=
  mem_inf_of_right (mem_principal_self _)

variable (F : Model 𝔈 K) (𝒱 : Weight N) (S : Site K E)

def IsOverconvergentVector (v : Pt K → M p (Two N F)) : Prop := ∃ A, Interp F 𝒱 S (fun x => v x) A

variable {F 𝒱 S} {v v' : Pt K → M p (Two N F)}

theorem IsOverconvergentVector.zero : IsOverconvergentVector F 𝒱 S 0 := ⟨0, (CoefficientExtension₂.nulls _ _ E).zero_mem, (S.of_near (CoefficientExtension₂.val_zero E isPoint_inc)).mono fun _ h _ _ => h⟩
theorem IsOverconvergentVector.congr (h : IsOverconvergentVector F 𝒱 S v) (e : ∀ᶠ x in far 𝔈 K, Pos F 𝒱 x → v x = v' x) : IsOverconvergentVector F 𝒱 S v' := 
  h.imp fun _ h => ⟨h.1, (h.2.and (S.of_far e)).mono fun _ h k a => by rw [h.1 k, h.2 k]⟩
theorem IsOverconvergentVector.add (h : IsOverconvergentVector F 𝒱 S v) (h' : IsOverconvergentVector F 𝒱 S v') : IsOverconvergentVector F 𝒱 S (v + v') := by
  obtain ⟨⟨A, h⟩, B, k⟩ := And.intro h h'
  refine ⟨A + B, (CoefficientExtension₂.nulls _ _ E).add_mem h.1 k.1, ?_⟩
  filter_upwards [h.2, k.2, S.of_near (CoefficientExtension₂.val_add isPoint_inc h.1 k.1)] with y h k e o a
  exact (e a).trans (congrArg₂ _ (h o a) (k o a))
theorem IsOverconvergentVector.smul (h : IsOverconvergentVector F 𝒱 S v) {c : ℂ_[p]} (hc : c ∈ W2 p) : IsOverconvergentVector F 𝒱 S (c • v) := by
  obtain ⟨⟨A, h⟩, z, hz, rfl⟩ := And.intro h hc
  refine ⟨_, (CoefficientExtension₂.nulls _ _ E).smul_mem (⟨z, hz⟩ : Z2 p) h.1, ?_⟩
  filter_upwards [h.2, S.of_near (CoefficientExtension₂.val_smul isPoint_inc h.1)] with y h e o a
  exact (e _ a).trans (congrArg _ (h o a))
theorem IsOverconvergentVector.twist (h : IsOverconvergentVector F 𝒱 S v) {u : Kˣ} (hu : ‖(u : K)‖ = 1) : IsOverconvergentVector F 𝒱 S fun x => (x.χ u : ℂ_[p]) • v x := by
  obtain ⟨A, h⟩ := h
  refine ⟨_, h.1.imp fun _ k => k.mul_left (m := 0) fun _ => Bdry.over_algebraMap (Iwasawa.of _ (S.π u)), ?_⟩
  filter_upwards [h.2, S.of_near (CoefficientExtension₂.val_mul isPoint_inc h.1), S.ev_lifts] with y h e l o a
  rw [e, h o, ev_of, l u hu]; rfl
theorem IsOverconvergentVector.pull (h : IsOverconvergentVector F 𝒱 S v) {Γ : Matrix (Two N F) (Two N F) (Q2 p)} (hΓ : IsUnit Γ) :
    IsOverconvergentVector F 𝒱 S fun x => 𝔈.pull Γ (v x) := by
  obtain ⟨A, ⟨c, hA⟩, h⟩ := h
  obtain ⟨B, d, hB, -, e⟩ := exists_op (𝔈 := 𝔈) hΓ hA
  refine ⟨B, ⟨d, hB⟩, ?_⟩
  filter_upwards [h, S.of_near e] with y h e o a
  rw [e, funext (h o), ← 𝔈.op_eq_pull hΓ]

end ArtinSoluble.L.Vec
