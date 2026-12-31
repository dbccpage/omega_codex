import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Hall

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Multiplicative Subgroup
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem continuous_mulAut_pow₂ {Q : Type} [Group Q] [TopologicalSpace Q] {α : MulAut Q} (cα : Continuous α) (k : ℕ) : Continuous (α ^ k : MulAut Q) := by
  induction k with
  | zero => rw [pow_zero]; exact continuous_id
  | succ k ih => rw [pow_succ]; exact ih.comp cα
section
variable {G : Type} [Group G] [TopologicalSpace G] {g : ℕ} {a b : Fin g → G}
theorem finite_continuous_characters_zmod (sf : IsProPSurfaceGroup p a b) : Finite {f : G →* Multiplicative (ZMod p) // Continuous f} := by
  refine Finite.of_injective (fun f => (f.1 ∘ a, f.1 ∘ b)) fun f f' e => Subtype.ext ?_
  have pg : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  have r1 : rel (f.1 ∘ a) (f.1 ∘ b) = 1 := List.prod_eq_one fun x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    show (f.1 ∘ a) i * (f.1 ∘ b) i * ((f.1 ∘ a) i)⁻¹ * ((f.1 ∘ b) i)⁻¹ = 1
    rw [mul_comm ((f.1 ∘ a) i), mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨t, -, u⟩ := sf.2.2 (Multiplicative (ZMod p)) pg _ _ r1
  exact (u f.1 ⟨(IsLocallyConstant.iff_continuous _).2 f.2, rfl, rfl⟩).trans
    (u f'.1 ⟨(IsLocallyConstant.iff_continuous _).2 f'.2, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩).symm
variable [IsTopologicalGroup G] [CompactSpace G]
theorem inv_mul_apply_mem_of_tame_fixes_characters (β : MulAut G) (cβ : Continuous β) (hW : ∀ W ∈ 𝓝 (1 : G), ∃ m, ¬ p ∣ m ∧ ∀ n d, d⁻¹ * (β ^ (m * n)) d ∈ W)
    (hf : ∀ f : G →* Multiplicative (ZMod p), Continuous f → ∀ y, f (β y) = f y) (A : Subgroup G) (oA : IsOpen (A : Set G)) [nA : A.Normal] {e : ℕ} (iA : A.index = p ^ e) (d : G) : d⁻¹ * β d ∈ A := by
  obtain ⟨m, pm, hm⟩ := hW A (oA.mem_nhds A.one_mem)
  have m0 : 0 < m := Nat.pos_of_ne_zero fun o => pm (o ▸ dvd_zero p)
  let A' : Subgroup G := ⨅ i : ℕ, A.comap (β ^ i).toMonoidHom
  have mA (x : G) : x ∈ A' ↔ ∀ i : ℕ, (β ^ i) x ∈ A := mem_iInf
  have ps (i : ℕ) (x : G) : (β ^ (i + 1)) x = (β ^ i) (β x) := by rw [pow_succ, MulAut.mul_apply]
  have oA' : IsOpen (A' : Set G) := isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((Filter.biInter_finset_mem (Finset.range m)).2 fun i _ =>
      (oA.preimage (continuous_mulAut_pow₂ cβ i)).mem_nhds (show (β ^ i) 1 ∈ A by rw [map_one]; exact A.one_mem)) fun x hx => (mA x).2 fun i => by
    have h1 : (β ^ (i % m)) x ∈ A := Set.mem_iInter₂.1 hx (i % m) (Finset.mem_range.2 (Nat.mod_lt _ m0))
    have h2 := hm (i / m) ((β ^ (i % m)) x)
    rw [← MulAut.mul_apply, ← pow_add, Nat.div_add_mod] at h2
    simpa using A.mul_mem h1 h2)
  have s1 : ∀ x ∈ A', β x ∈ A' := fun x hx => (mA _).2 fun i => ps i x ▸ (mA x).1 hx (i + 1)
  have s2 : ∀ x ∈ A', β⁻¹ x ∈ A' := fun x hx => (mA _).2 fun i => by
    cases i with
    | zero =>
      have h2 := hm 1 (β⁻¹ x)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
      rw [mul_one, Nat.succ_eq_add_one, ps, MulAut.apply_inv_self] at h2
      have := A.mul_mem ((mA x).1 hx j) (A.inv_mem h2)
      simpa using this
    | succ i => rw [ps, MulAut.apply_inv_self]; exact (mA x).1 hx i
  have nA' : A'.Normal := normal_iInf_normal fun i => nA.comap _
  have mp : A'.map β.toMonoidHom = A' := le_antisymm (by rintro _ ⟨q, h, rfl⟩; exact s1 q h) fun q h => ⟨_, s2 q h, MulAut.apply_inv_self _ β q⟩
  let α : MulAut (G ⧸ A') := QuotientGroup.congr _ _ β mp
  have pw : ∀ (k : ℕ) (q : G), (α ^ k) q = ((β ^ k) q : G) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun q => by rw [pow_succ, pow_succ]; exact ih _
  have := quotient_finite_of_isOpen _ oA'
  have := QuotientGroup.discreteTopology oA'
  have pg : IsPGroup p (G ⧸ A') := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨e, (QuotientGroup.eq_one_iff (x ^ p ^ e)).2 ((mA _).2 fun i => ?_)⟩
    rw [map_pow, ← iA]; exact A.pow_index_mem _
  obtain ⟨j, hj⟩ := MarkedExtensions₂.hall_exists_pow_prime_pow_eq_one_of_isPGroup pg α fun t q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact hf (t.comp (QuotientGroup.mk' _)) ((continuous_of_discreteTopology : Continuous t).comp (QuotientGroup.continuous_mk : Continuous (QuotientGroup.mk : G → G ⧸ A'))) x
  obtain ⟨m', pm', hm'⟩ := hW A' (oA'.mem_nhds A'.one_mem)
  have h' : α ^ m' = 1 := MulEquiv.ext fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [pw, MulAut.one_apply]
    exact (QuotientGroup.eq.2 (by simpa using hm' 1 x)).symm
  have o1 : orderOf α = 1 := Nat.eq_one_of_dvd_coprimes (((Nat.Prime.coprime_iff_not_dvd hp.out).2 pm').pow_left j) (orderOf_dvd_of_pow_eq_one hj) (orderOf_dvd_of_pow_eq_one h')
  have a1 := pw 1 d
  rw [orderOf_eq_one_iff.1 o1, one_pow, MulAut.one_apply, pow_one] at a1
  simpa using (mA _).1 (QuotientGroup.eq.1 a1) 0
theorem exists_coprime_pow_trivial_on_p_quotients (sf : IsProPSurfaceGroup p a b) (γ : MulAut G) (cγ : Continuous γ) (hW : ∀ W ∈ 𝓝 (1 : G), ∃ m, ¬ p ∣ m ∧ ∀ n d, d⁻¹ * (γ ^ (m * n)) d ∈ W) :
    ∃ m, ¬ p ∣ m ∧ ∀ (A : Subgroup G), IsOpen (A : Set G) → A.Normal → (∃ e, A.index = p ^ e) → ∀ d, d⁻¹ * (γ ^ m) d ∈ A := by
  haveI := finite_continuous_characters_zmod sf
  have o : (⋂ f : {f : G →* Multiplicative (ZMod p) // Continuous f}, (f.1 ⁻¹' {1} : Set G)) ∈ 𝓝 (1 : G) :=
    Filter.iInter_mem.2 fun f => ((isOpen_discrete _).preimage f.2).mem_nhds (map_one f.1)
  obtain ⟨m, pm, hm⟩ := hW _ o
  refine ⟨m, pm, fun A oA nA ⟨e, iA⟩ d => inv_mul_apply_mem_of_tame_fixes_characters (γ ^ m) (continuous_mulAut_pow₂ cγ m) (fun W hWn => ?_) (fun f cf y => ?_) A oA iA d⟩
  · obtain ⟨m', pm', h'⟩ := hW W hWn
    exact ⟨m', pm', fun n d => by rw [← pow_mul, Nat.mul_left_comm]; exact h' _ d⟩
  · have : f (y⁻¹ * (γ ^ (m * 1)) y) = 1 := Set.mem_iInter.1 (hm 1 y) ⟨f, cf⟩
    rw [mul_one, map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
end
theorem inv_mul_apply_mem_of_trivial_on_normal {P : Type} [Group P] {C K : Subgroup P} [nC : C.Normal] [K.Normal] (γ : MulAut P) (h1 : ∀ x ∈ C, x⁻¹ * γ x ∈ K)
    (h3 : ∀ d, (∀ u ∈ C, d * u * d⁻¹ * u⁻¹ ∈ K) → d ∈ K) (d : P) : d⁻¹ * γ d ∈ K := by
  refine h3 _ fun u hu => (QuotientGroup.eq_one_iff _).1 ?_
  have hq : ∀ x ∈ C, ((γ x : P) : P ⧸ K) = x := fun x hx => (QuotientGroup.eq.2 (h1 x hx)).symm
  have h := hq (d * u * d⁻¹) (nC.conj_mem u hu d)
  simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h ⊢
  rw [hq u hu] at h
  generalize ((γ d : P) : P ⧸ K) = E at h ⊢
  generalize (d : P ⧸ K) = D at h ⊢
  generalize (u : P ⧸ K) = V at h ⊢
  calc D⁻¹ * E * V * (D⁻¹ * E)⁻¹ * V⁻¹ = D⁻¹ * (E * V * E⁻¹) * D * V⁻¹ := by group
    _ = 1 := by rw [h]; group
theorem exists_coprime_pow_mem_proPQuotientKernel (st : ST) {X : Fr p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK} {c : MulAut X.P} (ac : X.ActsWithOrderPrimeToP N Φ c) (C : OpenSubgroup X.P) [nC : C.toSubgroup.Normal] (hC : ∀ d ∈ C, c d ∈ C) :
    ∃ o, ¬ p ∣ o ∧ ∀ n d, d⁻¹ * (c ^ (o * n)) d ∈ ProPQuotientKernel p C.toSubgroup := by
  have hW := exists_coprime_pow_tame_map_near_one ac
  have ps (i : ℕ) (x : X.P) : (c ^ (i + 1)) x = (c ^ i) (c x) := by rw [pow_succ, MulAut.mul_apply]
  have hCk : ∀ k, ∀ d ∈ C, (c ^ k) d ∈ C := fun k => by
    induction k with
    | zero => exact fun d m => m
    | succ k ih => exact fun d m => ps k d ▸ ih _ (hC d m)
  have hC' : ∀ d ∈ C, c⁻¹ d ∈ C := fun d m => by
    obtain ⟨j, pj, hj⟩ := hW C (C.isOpen.mem_nhds C.one_mem)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun o => pj (o ▸ dvd_zero p) : j ≠ 0)
    have h2 := hj 1 (c⁻¹ d)
    rw [mul_one, Nat.succ_eq_add_one, ps, MulAut.apply_inv_self] at h2
    have := C.mul_mem' (hCk i d m) (C.inv_mem' h2)
    simpa using this
  let γ : MulAut C.toSubgroup :=
    { toFun := fun x => ⟨c x, hC x x.2⟩
      invFun := fun x => ⟨c⁻¹ x, hC' x x.2⟩
      left_inv := fun x => Subtype.ext (MulAut.inv_apply_self _ c x)
      right_inv := fun x => Subtype.ext (MulAut.apply_inv_self _ c x)
      map_mul' := fun x y => Subtype.ext (map_mul c x.1 y.1) }
  have γk : ∀ k (x : C.toSubgroup), ((γ ^ k) x).1 = (c ^ k) x.1 := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun x => by rw [pow_succ, MulAut.mul_apply, ih, ps]; rfl
  have : CompactSpace C.toSubgroup := isCompact_iff_compactSpace.1 C.isClosed.isCompact
  obtain ⟨a, b, sf⟩ := X.sq.2 C p hp.out
  obtain ⟨o, po, ho⟩ := exists_coprime_pow_trivial_on_p_quotients sf γ ((ac.2.1.comp continuous_subtype_val).subtype_mk _) fun W hWn => by
    obtain ⟨m, pm, hm⟩ := hW (Subtype.val '' W) (C.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hWn)
    refine ⟨m, pm, fun n d => ?_⟩
    obtain ⟨y, hy, e⟩ := hm n d.1
    rwa [show y = d⁻¹ * (γ ^ (m * n)) d from Subtype.ext (by rw [e, coe_mul, coe_inv, γk])] at hy
  have h1 : ∀ x ∈ C, x⁻¹ * (c ^ o) x ∈ ProPQuotientKernel p C.toSubgroup := fun x hx =>
    ⟨(⟨x, hx⟩ : C.toSubgroup)⁻¹ * (γ ^ o) ⟨x, hx⟩, mem_sInf.2 fun A hA => ho A hA.1 hA.2.1 hA.2.2 _, by rw [coe_subtype, coe_mul, coe_inv, γk]⟩
  have h1n : ∀ n, ∀ x ∈ C, x⁻¹ * (c ^ (o * n)) x ∈ ProPQuotientKernel p C.toSubgroup := fun n => by
    induction n with
    | zero => exact fun x _ => by simp
    | succ n ih =>
      intro x hx
      have := (ProPQuotientKernel p C.toSubgroup).mul_mem (h1 x hx) (ih _ (hCk o x hx))
      rwa [mul_assoc, mul_inv_cancel_left, ← MulAut.mul_apply, ← pow_add, ← Nat.mul_succ] at this
  have := kn_normal₂ (p := p) C.toSubgroup
  exact ⟨o, po, fun n d => inv_mul_apply_mem_of_trivial_on_normal (c ^ (o * n)) (h1n n) (fun d h => (st p X C).2.2 d nC h) d⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
