import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
theorem card_zeros_linear_combination_le {k R α : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    [Module.Finite k[X] R] [Module.Free k[X] R] [Fintype α] (G : α → R) :
    ∃ B : ℕ, ∀ c : α → k, ∑ a, c a • G a ≠ 0 → ∀ Φ : Finset (R →ₐ[k] k), (∀ φ ∈ Φ, φ (∑ a, c a • G a) = 0) → Φ.card ≤ B := by
  let b := Module.Free.chooseBasis k[X] R
  set ι := Module.Free.ChooseBasisIndex k[X] R
  obtain ⟨D, hD⟩ := (Set.finite_range fun x : α × ι × ι => (Algebra.leftMulMatrix b (G x.1) x.2.1 x.2.2).natDegree).bddAbove
  refine ⟨Fintype.card ι * (Fintype.card ι * D), fun c hc Φ hΦ => ?_⟩
  set g := ∑ a, c a • G a with hg
  have hN : (Algebra.leftMulMatrix b g).det ≠ 0 := by
    rw [← Algebra.norm_eq_matrix_det]; exact Algebra.norm_ne_zero_iff.2 hc
  have he : ∀ i j, (Algebra.leftMulMatrix b g i j).natDegree ≤ D := by
    intro i j
    rw [hg, map_sum, Matrix.sum_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    rw [← algebraMap_smul k[X], map_smul, algebraMap_smul, Matrix.smul_apply]
    exact (natDegree_smul_le _ _).trans (hD ⟨(a, i, j), rfl⟩)
  have hdeg : (Algebra.leftMulMatrix b g).det.natDegree ≤ Fintype.card ι * D := by
    rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    exact (Finset.sum_le_card_nsmul _ _ D fun i _ => he _ _).trans (by simp)
  have ha : ∀ (φ : R →ₐ[k] k) (p : k[X]), φ (algebraMap k[X] R p) = p.eval (φ (algebraMap k[X] R X)) := by
    intro φ p
    have : φ.comp (IsScalarTower.toAlgHom k k[X] R) = aeval (φ (algebraMap k[X] R X)) := by ext; simp
    simpa using DFunLike.congr_fun this p
  have hb : ∀ (φ : R →ₐ[k] k) (r : R), φ r = ∑ i, (b.repr r i).eval (φ (algebraMap k[X] R X)) * φ (b i) := by
    intro φ r
    conv_lhs => rw [← b.sum_repr r, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, ha]
  refine (Finset.card_le_mul_card_image_of_maps_to (t := (Algebra.leftMulMatrix b g).det.roots.toFinset) (f := fun φ => φ (algebraMap k[X] R X)) (fun φ h => ?_) (Fintype.card ι) fun a _ => ?_).trans ?_
  · rw [Multiset.mem_toFinset, mem_roots hN, IsRoot, ← coe_evalRingHom, RingHom.map_det, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => φ (b i), fun h0 => ?_, ?_⟩
    · have := hb φ 1
      simp [show ∀ i, φ (b i) = 0 from congrFun h0] at this
    · ext j
      have := hb φ (g * b j)
      rw [map_mul, hΦ φ h, zero_mul] at this
      simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, coe_evalRingHom, Pi.zero_apply]
      rw [this]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · set Ψ := Φ.filter fun φ => φ (algebraMap k[X] R X) = a
    have : LinearIndependent k fun φ : Ψ => fun i => φ.1 (b i) := by
      have h1 := (linearIndependent_algHom_toLinearMap k R k).comp (fun φ : Ψ => φ.1) Subtype.val_injective
      rw [Fintype.linearIndependent_iff] at h1 ⊢
      intro w hw
      apply h1
      ext r
      have h2 : ∀ i, ∑ φ : Ψ, w φ * φ.1 (b i) = 0 := fun i => by simpa using congrFun hw i
      have h3 : ∀ φ : Ψ, w φ * φ.1 r = ∑ i, (b.repr r i).eval a * (w φ * φ.1 (b i)) := fun φ => by
        rw [hb φ.1 r, (Finset.mem_filter.1 φ.2).2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp, AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply, h3]
      rw [Finset.sum_comm]; simp only [← Finset.mul_sum, h2]; simp
    simpa using this.fintype_card_le_finrank
  · exact Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))
theorem card_zeros_linear_combination_le_general {k R α : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (h : Algebra.trdeg k R ≤ 1) [Fintype α] (G : α → R) :
    ∃ B : ℕ, ∀ c : α → k, ∑ a, c a • G a ≠ 0 → ∀ Φ : Finset (R →ₐ[k] k), (∀ φ ∈ Φ, φ (∑ a, c a • G a) = 0) → Φ.card ≤ B := by
  obtain ⟨s, g, hi, hf⟩ := exists_finite_inj_algHom_of_fg k R
  have hs : s ≤ 1 := by
    have := (trdeg_le_of_injective g hi).trans h
    simpa using this
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · have : Module.Finite k R := by
      have h1 : (g.comp (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toAlgHom).Finite := hf.comp (AlgHom.Finite.of_surjective _ (AlgEquiv.surjective _))
      rw [Subsingleton.elim (g.comp _) (Algebra.ofId k R)] at h1
      exact RingHom.finite_algebraMap.1 h1
    have := Fintype.ofFinite (R →ₐ[k] k)
    exact ⟨_, fun _ _ Φ _ => Finset.card_le_univ Φ⟩
  · let g' := g.comp (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom
    have h1 : g'.Finite := hf.comp (AlgHom.Finite.of_surjective _ (AlgEquiv.surjective _))
    let := g'.toRingHom.toAlgebra
    have : IsScalarTower k k[X] R := IsScalarTower.of_algebraMap_eq fun x => (g'.commutes x).symm
    have : Module.Finite k[X] R := h1
    have : FaithfulSMul k[X] R := (faithfulSMul_iff_algebraMap_injective _ _).2 (hi.comp (AlgEquiv.injective _))
    exact card_zeros_linear_combination_le G
theorem exists_ring_algHom_of_forall_aeval_eq_zero {k Ω σ : Type} [Field k] [Field Ω] [Algebra k Ω] [Fintype σ] (h : Algebra.trdeg k Ω ≤ 1) (t : σ → Ω) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.FiniteType k R) (v : σ → R), Algebra.trdeg k R ≤ 1 ∧
      ∀ z' : σ → k, (∀ P : MvPolynomial σ k, MvPolynomial.aeval t P = 0 → MvPolynomial.aeval z' P = 0) → ∃ φ : R →ₐ[k] k, ∀ i, φ (v i) = z' i := by
  have : (RingHom.ker (MvPolynomial.aeval (R := k) t)).IsPrime := RingHom.ker_isPrime _
  refine ⟨MvPolynomial σ k ⧸ RingHom.ker (MvPolynomial.aeval (R := k) t), inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => Ideal.Quotient.mk _ (MvPolynomial.X i), ?_, fun z' h2 => ?_⟩
  · exact (trdeg_le_of_injective _ (Ideal.kerLiftAlg_injective (MvPolynomial.aeval (R := k) t : MvPolynomial σ k →ₐ[k] Ω))).trans h
  · exact ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval z') fun P hP => h2 P (RingHom.mem_ker.1 hP), fun i => by simp⟩
theorem exists_card_zeros_le_of_sum_monomials {k Ω σ α : Type} [Field k] [Field Ω] [Algebra k Ω] [Fintype σ] [Fintype α] (h : Algebra.trdeg k Ω ≤ 1) (t : σ → Ω) (X : Set (σ → Ω))
    (hX : ∀ z ∈ X, ∃ z' : σ → k, (∀ i, z i = algebraMap k Ω (z' i)) ∧ ∀ P : MvPolynomial σ k, MvPolynomial.aeval t P = 0 → MvPolynomial.aeval z' P = 0)
    (ex : α → σ → ℕ) : ∃ B : ℕ, ∀ c : α → Ω, ∀ z₀ ∈ X, ∑ a, c a * ∏ i, z₀ i ^ ex a i ≠ 0 →
      ∀ Z : Finset (σ → Ω), (∀ z ∈ Z, z ∈ X ∧ ∑ a, c a * ∏ i, z i ^ ex a i = 0) → Z.card ≤ B := by
  obtain ⟨R, _, _, _, _, v, hR, hv⟩ := exists_ring_algHom_of_forall_aeval_eq_zero h t
  obtain ⟨B, hB⟩ := card_zeros_linear_combination_le_general hR
    (fun a => ∏ i, v i ^ ex a i)
  have hφ : ∀ z : X, ∃ φ : R →ₐ[k] k, ∀ i, z.1 i = algebraMap k Ω (φ (v i)) := by
    intro z
    obtain ⟨z', h1, h2⟩ := hX z.1 z.2
    obtain ⟨φ, h3⟩ := hv z' h2
    exact ⟨φ, fun i => by rw [h3, h1]⟩
  choose φ hφ using hφ
  refine ⟨B, fun c z₀ h0 hc Z hZ => ?_⟩
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero k hc
  have key : ∀ z : X, φ z (∑ a, L (c a) • ∏ i, v i ^ ex a i) = L (∑ a, c a * ∏ i, z.1 i ^ ex a i) := by
    intro z
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hφ z, ← map_pow (algebraMap k Ω), ← map_prod (algebraMap k Ω)]
    rw [mul_comm, ← Algebra.smul_def, map_smul, map_smul]; simp [mul_comm]
  have := hB (fun a => L (c a)) (fun h1 => hL (by rw [← key ⟨z₀, h0⟩, h1, map_zero])) (Z.attach.image fun z => φ ⟨z.1, (hZ _ z.2).1⟩) (by
    intro ψ hψ
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hψ
    rw [key, (hZ _ z.2).2, map_zero])
  rwa [Finset.card_image_of_injective, Finset.card_attach] at this
  intro z z' e
  ext i
  have a := hφ ⟨z.1, (hZ _ z.2).1⟩ i
  have b := hφ ⟨z'.1, (hZ _ z'.2).1⟩ i
  simp only at a b e
  rw [a, b, e]
theorem coeff_eq_zero_of_sum_prod_eq_zero {X ι Om : Type} [Field Om] [Fintype ι] (τ : ι → X → Om) (X₀ : Set X) (Y : Finset X) (hY : ∀ y ∈ Y, y ∈ X₀) (Ap : X → X → Prop) (act : ι → Prop) (B n L : ℕ)
    (hA : ∀ z ∈ Y, (Y.filter fun y => ¬ (Ap z y ∧ Ap y z)).card ≤ n)
    (hτ : ∀ E : Finset X, E.card ≤ L → ∀ w : ι → Om, (∀ y ∈ Y, y ∉ E → ∑ ρ, w ρ * τ ρ y = 0) → ∀ ρ, act ρ → w ρ = 0) (s : ℕ) :
    ∀ (g : (Fin s → X) → Prop) (E : Finset X) (D : (Fin s → ι) → Om), E.card + s * n + B ≤ L → (∃ x, (∀ a, x a ∈ X₀) ∧ g x) →
      (∀ x, (∀ a, x a ∈ X₀) → g x → ∀ a, (Y.filter fun z => ¬ g (Function.update x a z)).card ≤ B) →
      (∀ x : Fin s → X, (∀ a, x a ∈ Y ∧ x a ∉ E) → (∀ a a', a ≠ a' → Ap (x a) (x a')) → g x → ∑ I, D I * ∏ a, τ (I a) (x a) = 0) → ∀ I, (∀ a, act (I a)) → D I = 0 := by
  induction s with
  | zero =>
    rintro g E D - ⟨x, -, hx⟩ - h I -
    have := h x (by simp) (by simp) hx
    rw [Subsingleton.elim I default]; simpa using this
  | succ s ih =>
    rintro g E D hL ⟨x₀, h0, hx⟩ hB h I hI
    rw [← Fin.cons_self_tail I]
    refine hτ (E ∪ Y.filter fun z => ¬ g (Function.update x₀ 0 z)) ((Finset.card_union_le _ _).trans (by have := hB x₀ h0 hx 0; omega)) (fun ρ => D (Fin.cons ρ (Fin.tail I))) (fun z hz hE => ?_) (I 0) (hI 0)
    simp only [Finset.mem_union, Finset.mem_filter, not_or, hz, true_and, not_not] at hE
    refine ih (fun x => g (Fin.cons z x)) (E ∪ Y.filter fun y => ¬ (Ap z y ∧ Ap y z)) (fun J => ∑ ρ, D (Fin.cons ρ J) * τ ρ z) ?_ ⟨Fin.tail x₀, fun a => h0 _, ?_⟩ ?_ ?_ (Fin.tail I) fun a => hI _
    · have := Finset.card_union_le E (Y.filter fun y => ¬ (Ap z y ∧ Ap y z))
      have := hA z hz
      rw [add_mul] at hL; omega
    · have := hE.2
      rwa [← Fin.cons_self_tail x₀, Fin.update_cons_zero] at this
    · intro x hx1 hx2 a
      have := hB (Fin.cons z x) (fun a => Fin.cases (hY z hz) hx1 a) hx2 a.succ
      simpa only [Fin.cons_update] using this
    · intro x hx1 hx2 hx3
      simp only [Finset.mem_union, Finset.mem_filter, not_or] at hx1
      have hp : ∀ a, Ap z (x a) ∧ Ap (x a) z := fun a => by by_contra hh; exact (hx1 a).2.2 ⟨(hx1 a).1, hh⟩
      have := h (Fin.cons z x) (fun a => Fin.cases ⟨hz, hE.1⟩ (fun a => ⟨(hx1 a).1, (hx1 a).2.1⟩) a) (fun a a' => by
        refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun a' => ?_) a' <;> simp [hp]
        exact hx2 a a') hx3
      rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]
end PadicSections.G.FunctionFieldLanglands
