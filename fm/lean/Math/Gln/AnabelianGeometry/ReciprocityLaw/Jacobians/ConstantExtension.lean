import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.ConstantExtension
open TensorProduct ProPGrothendieck.FW

variable {K : Type} (k : Type) {F₀ : Type} [Field K] [Field k] [Field F₀] [Algebra K k]
  [Algebra K F₀]

theorem isUnit_sum_tmul [Algebra.IsAlgebraic K k] {R ι : Type} [CommRing R] [IsLocalRing R]
    [Algebra K R] (s : Finset ι) (r : ι → R) (c : ι → K) (b : ι → k)
    (hr : ∀ i, r i - algebraMap K R (c i) ∈ IsLocalRing.maximalIdeal R)
    (hc : ∑ i ∈ s, c i • b i ≠ 0) : IsUnit (∑ i ∈ s, r i ⊗ₜ[K] b i) := by
  by_contra h
  obtain ⟨M, hM, hx⟩ := exists_max_ideal_of_mem_nonunits h
  have hm := IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under R M)
  refine hM.ne_top (M.eq_top_of_isUnit_mem ?_
    (hc.isUnit.map (Algebra.TensorProduct.includeRight (R := K) (A := R))))
  rw [← M.sub_mem_iff_right hx, map_sum, ← Finset.sum_sub_distrib]
  refine M.sum_mem fun i _ => ?_
  convert M.mul_mem_right (1 ⊗ₜ b i) (Ideal.mem_comap.1 (hm.ge (hr i))) using 1
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  simp [sub_tmul, Algebra.algebraMap_eq_smul_one, smul_tmul]

theorem isField [Algebra.IsAlgebraic K k] (V : Pl K F₀)
    (hV : ∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F₀ c) < 1) :
    IsField (F₀ ⊗[K] k) := by
  refine ⟨exists_pair_ne _, mul_comm, fun {x} hx => IsUnit.exists_right_inv ?_⟩
  let b := Module.Free.chooseBasis K k
  obtain ⟨f, rfl⟩ := TensorProduct.eq_repr_basis_right b x
  obtain ⟨j, hj, hmax⟩ := f.support.exists_max_image (fun i => V.1.valuation (f i))
    (Finsupp.support_nonempty_iff.2 (by rintro rfl; simp at hx))
  have hj0 := Finsupp.mem_support_iff.1 hj
  have hmem (i) : f i / f j ∈ V.1 := by
    by_cases hi : f i = 0
    · simp [hi]
    · rw [← V.1.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax i (by simpa)) zero_le
  choose c hc using fun i => hV _ (hmem i)
  let _ : Algebra K V.1 := ((algebraMap K F₀).codRestrict V.1 V.2.1).toAlgebra
  let ι : V.1 →ₐ[K] F₀ := { V.1.subtype with commutes' _ := rfl }
  have hu := isUnit_sum_tmul k (R := V.1) f.support (fun i => ⟨_, hmem i⟩) c b
    (fun i => (V.1.valuation_lt_one_iff _).2 (hc i)) fun h => by
      simpa [linearIndependent_iff'.1 b.linearIndependent _ _ h j hj, hj0] using hc j
  convert (hu.map (Algebra.TensorProduct.map ι (.id K k))).mul
    (hj0.isUnit.map (algebraMap F₀ (F₀ ⊗[K] k))) using 1
  simp [Finsupp.sum, Finset.sum_mul, show ∀ z, ι z = z from fun _ => rfl, hj0]

theorem exists_isPushout [Algebra.IsAlgebraic K k] (V : Pl K F₀)
    (hV : ∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F₀ c) < 1) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : Algebra F₀ F)
      (_ : IsScalarTower K k F) (_ : IsScalarTower K F₀ F), Algebra.IsPushout K k F₀ F :=
  ⟨F₀ ⊗[K] k, (isField k V hV).toField, Algebra.TensorProduct.instAlgebra,
    Algebra.TensorProduct.rightAlgebra, Algebra.TensorProduct.leftAlgebra, _, _,
    TensorProduct.isPushout' (R := K) (S := F₀) (T := k)⟩

variable (F : Type) [Field F] [Algebra K F] [Algebra k F] [Algebra F₀ F] [IsScalarTower K k F]
  [IsScalarTower K F₀ F] [h : Algebra.IsPushout K k F₀ F]

theorem adjoin_image_eq_top {S : Set F₀} (hS : IntermediateField.adjoin K S = ⊤) :
    IntermediateField.adjoin k (algebraMap F₀ F '' S) = ⊤ := by
  have hle : IntermediateField.adjoin K S ≤ ((IntermediateField.adjoin k
      (algebraMap F₀ F '' S)).restrictScalars K).comap (IsScalarTower.toAlgHom K F₀ F) :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin k _ ⟨x, hx, rfl⟩
  rw [eq_top_iff]
  rintro x -
  induction x using h.out.inductionOn with
  | tmul z => exact hle (hS.ge trivial)
  | smul c z hz => exact IntermediateField.smul_mem _ hz
  | add y z hy hz => exact add_mem hy hz

variable (K F₀) in
theorem trdeg_eq [Algebra.IsAlgebraic K k] : Algebra.trdeg k F = Algebra.trdeg K F₀ := by
  have := h.symm
  have : Algebra.IsAlgebraic F₀ F := Algebra.IsPushout.isAlgebraic' K k F₀ F
  have e := (trdeg_add_eq K k (A := F)).trans (trdeg_add_eq K F₀ (A := F)).symm
  rwa [trdeg_eq_zero (R := K) (A := k), trdeg_eq_zero (R := F₀), zero_add, add_zero] at e

variable {k} (F₀) in
theorem exists_algEquiv (g : k ≃ₐ[K] k) : ∃ s : F ≃ₐ[K] F,
    (∀ c, s (algebraMap k F c) = algebraMap k F (g c)) ∧
      ∀ z, s (algebraMap F₀ F z) = algebraMap F₀ F z := by
  let e := (Algebra.IsPushout.equiv K k F₀ F).restrictScalars K
  have he (c z) : e (c ⊗ₜ z) = algebraMap k F c * algebraMap F₀ F z :=
    Algebra.IsPushout.equiv_tmul K k F₀ F c z
  let s := e.autCongr (Algebra.TensorProduct.congr g .refl)
  have hs (c z) : s (e (c ⊗ₜ z)) = e (g c ⊗ₜ z) := by simp [s]
  exact ⟨s, fun c => by simpa [he] using hs c 1, fun z => by simpa [he] using hs 1 z⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.ConstantExtension
