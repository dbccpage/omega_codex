import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Operations
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Steinitz

set_option autoImplicit false

open Module MvPolynomial NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Weight

variable {σ ι K F L : Type} [Fintype σ] [Field K] [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L] {H w : ℕ}

theorem span_eq_top_of_finrank_le {y : ι → L} (hy : Algebra.adjoin F (Set.range y) = ⊤)
    {S : ℕ → Set L} (hS : Monotone S) (h1 : ∀ k, 1 ∈ S k)
    (hmul : ∀ x k, ∀ z ∈ S k, y x * z ∈ S (k + 1)) (hH : finrank F L ≤ H) :
    Submodule.span F (S H) = ⊤ := by
  suffices h : ∀ k, Submodule.span F (S k) ≠ ⊤ → k ≤ finrank F (Submodule.span F (S k)) by
    by_contra hne
    exact (Submodule.finrank_lt hne).not_ge (hH.trans (h H hne))
  intro k hk
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hle := Submodule.span_mono (R := F) (hS k.le_succ)
    have hne := ne_top_of_le_ne_top hk hle
    refine (ih hne).trans_lt (Submodule.finrank_lt_finrank_of_lt (hle.lt_of_ne fun e => hne ?_))
    have : ∀ a ∈ Algebra.adjoin F (Set.range y), ∀ z ∈ Submodule.span F (S k),
        a * z ∈ Submodule.span F (S k) := fun a ha => by
      induction ha using Algebra.adjoin_induction with
      | mem _ h =>
        obtain ⟨x, rfl⟩ := h
        exact (Submodule.span_le (p := .comap (LinearMap.mulLeft F (y x)) (.span F (S k)))).2
          fun z hz => e.ge (Submodule.subset_span (hmul x k z hz))
      | algebraMap c => exact fun z hz => Algebra.smul_def c z ▸ Submodule.smul_mem _ c hz
      | add a b _ _ ha hb => exact fun z hz => add_mul a b z ▸ add_mem (ha z hz) (hb z hz)
      | mul a b _ _ ha hb => exact fun z hz => mul_assoc a b z ▸ ha _ (hb z hz)
    exact eq_top_iff.2 fun a _ => mul_one a ▸ this a (hy ▸ trivial) 1 (Submodule.subset_span (h1 k))

theorem hasWeight_trace [CharZero F] {t : σ → F} {z : L} (hH : finrank F L ≤ H)
    (hz : HasWeight (algebraMap F L ∘ t) w z) : HasWeight t (w + H) (Algebra.trace F L z) := by
  refine .of_map (algebraMap F (AlgebraicClosure F)).injective ?_
  rw [trace_eq_sum_embeddings]
  refine hasWeight_sum (fun φ _ => ?_) (by simpa using hH.trans Nat.lt_two_pow_self.le)
  simpa [Function.comp_def] using hz.map φ.toRingHom

theorem exists_basis {t : σ → L} {y : ι → L} (hy : Algebra.adjoin F (Set.range y) = ⊤)
    (hw : ∀ x, HasWeight t H (y x)) (hH : finrank F L ≤ H) :
    ∃ e : Basis (Fin (finrank F L)) F L,
      ∀ a, e a ∈ Submonoid.closure (Set.range y) ∧ HasWeight t (H * H) (e a) := by
  have h := span_eq_top_of_finrank_le hy
    (S := fun k => {z | z ∈ Submonoid.closure (Set.range y) ∧ HasWeight t (k * H) z})
    (fun k l h z hz => ⟨hz.1, hz.2.mono (Nat.mul_le_mul_right H h)⟩)
    (fun k => ⟨one_mem _, hasWeight_one⟩)
    (fun x k z hz => ⟨mul_mem (Submonoid.subset_closure ⟨x, rfl⟩) hz.1,
      ((hw x).mul hz.2).mono (le_of_eq (by ring))⟩) hH
  refine ⟨(Basis.ofSpan h.ge).reindex ((Basis.ofSpan h.ge).indexEquiv (finBasis F L)), fun a => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset h.ge ⟨_, rfl⟩

theorem hasWeight_discr_mul [CharZero F] {t : σ → F} (e : Basis (Fin (finrank F L)) F L) {z : L}
    (hH : finrank F L ≤ H) (he : ∀ a, HasWeight (algebraMap F L ∘ t) (H * H) (e a))
    (hz : HasWeight (algebraMap F L ∘ t) (H + H * H) z) (a : Fin (finrank F L)) :
    HasWeight t (5 * H ^ 3) (Algebra.discr F e * e.repr z a) := by
  have : Algebra.discr F e * e.repr z a =
      (Algebra.traceMatrix F e).cramer (fun i => Algebra.trace F L (z * e i)) a := by
    rw [← Algebra.traceMatrix_of_basis_mulVec, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [this, Matrix.cramer_apply]
  refine (hasWeight_det (H := H + H * H + H * H + H) fun i j => ?_).mono ?_
  · rw [Matrix.updateCol_apply]
    split_ifs
    · exact hasWeight_trace hH (hz.mul (he i))
    · exact hasWeight_trace hH (((he i).mono (Nat.le_add_left _ _)).mul (he j))
  rw [Fintype.card_fin]
  calc _ ≤ H * (5 * (H * H)) := Nat.mul_le_mul hH (by linarith [H.le_mul_self])
    _ = _ := by ring

theorem exists_polynomial [Algebra (MvPolynomial σ K) F] [IsFractionRing (MvPolynomial σ K) F]
    {α : F} (hα : HasWeight (algebraMap (MvPolynomial σ K) F ∘ X) w α) :
    ∃ P : MvPolynomial σ (𝓞 K), HasWeight X w P ∧
      algebraMap (MvPolynomial σ K) F (map (algebraMap (𝓞 K) K) P) = α := by
  obtain ⟨M, hM, h⟩ := hα.isIntegralElem
  rw [← comp_eval₂Hom_int, ← Polynomial.eval₂_map] at h
  obtain ⟨Q, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨_, hM.map _, h⟩
  have hQ := hα.of_map (IsFractionRing.injective _ F)
  have hint := hQ.isIntegralElem
  rw [show eval₂Hom (Int.castRingHom (MvPolynomial σ K)) X = map (algebraMap ℤ K) from
    ringHom_ext' (Subsingleton.elim _ _) (by simp)] at hint
  obtain ⟨P, rfl⟩ : Q ∈ Set.range (map (algebraMap (𝓞 K) K)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, MvPolynomial.isIntegral_iff_isIntegral_coeff.1 hint μ⟩, rfl⟩
  exact ⟨P, .of_map (map_injective _ RingOfIntegers.coe_injective)
    (by simpa [Function.comp_def] using hQ), rfl⟩

variable {Ω : Type} [Field Ω]

structure MonomialBasis (f : 𝓞 K →+* Ω) (t : σ → Ω) (H : ℕ) (ψ : ι → Ω) where
  rank : ℕ
  basis : Fin rank → Ω
  denominator : MvPolynomial σ (𝓞 K)
  matrix : ι → Fin rank → Fin rank → MvPolynomial σ (𝓞 K)
  rank_pos : 0 < rank
  rank_le : rank ≤ H
  basis_mem : ∀ a, basis a ∈ Submonoid.closure (Set.range ψ)
  hasWeight_basis : ∀ a, HasWeight t (H * H) (basis a)
  denominator_ne_zero : eval₂Hom f t denominator ≠ 0
  hasWeight_denominator : HasWeight X (5 * H ^ 3) denominator
  hasWeight_matrix : ∀ x a' a, HasWeight X (5 * H ^ 3) (matrix x a' a)
  mul_basis : ∀ x a,
    eval₂Hom f t denominator * ψ x * basis a = ∑ a', eval₂Hom f t (matrix x a' a) * basis a'
  independent : ∀ c : Fin rank → MvPolynomial σ (𝓞 K),
    ∑ a, eval₂Hom f t (c a) * basis a = 0 → ∀ a, c a = 0

theorem nonempty_monomialBasis_of_finrank_le [CharZero F] [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F] {f : 𝓞 K →+* Ω} {t : σ → Ω} {y : ι → L} (j : L →+* Ω)
    (hj : ∀ P, eval₂Hom f t P =
      j (algebraMap F L (algebraMap (MvPolynomial σ K) F (map (algebraMap (𝓞 K) K) P))))
    (hy : Algebra.adjoin F (Set.range y) = ⊤) (hw : ∀ x, HasWeight t H (j (y x)))
    (hH : finrank F L ≤ H) : Nonempty (MonomialBasis f t H (j ∘ y)) := by
  obtain rfl : t = j ∘ algebraMap F L ∘ algebraMap (MvPolynomial σ K) F ∘ X :=
    funext fun i => by simpa using hj (X i)
  replace hw := fun x => (hw x).of_map j.injective
  choose e hmem he using exists_basis hy hw hH
  let a₀ : Fin (finrank F L) := ⟨0, finrank_pos⟩
  obtain ⟨D, hD, eD⟩ := exists_polynomial
    (hasWeight_discr_mul e hH he ((he a₀).mono (Nat.le_add_left _ _)) a₀)
  rw [e.repr_self, Finsupp.single_eq_same, mul_one] at eD
  choose P hP eP using fun x a' a =>
    exists_polynomial (hasWeight_discr_mul e hH he ((hw x).mul (he a)) a')
  refine ⟨_, fun a => j (e a), D, P, finrank_pos, hH, fun a => ?_, fun a => (he a).map j, ?_, hD,
    hP, fun x a => ?_, fun c hc a => ?_⟩
  · rw [Set.range_comp, ← MonoidHom.map_mclosure]
    exact ⟨_, hmem a, rfl⟩
  · rw [hj, eD, map_ne_zero, map_ne_zero]
    exact Algebra.discr_not_zero_of_basis F e
  · simp only [hj, eD, eP, Function.comp_apply, ← map_mul j, ← map_sum j, ← Algebra.smul_def,
      mul_smul, ← Finset.smul_sum, e.sum_repr, smul_mul_assoc]
  · simp only [hj, ← map_mul j, ← map_sum j, ← Algebra.smul_def, map_eq_zero] at hc
    have := Fintype.linearIndependent_iff.1 e.linearIndependent _ hc a
    rwa [IsFractionRing.to_map_eq_zero_iff,
      map_eq_zero_iff _ (map_injective _ RingOfIntegers.coe_injective)] at this

theorem nonempty_monomialBasis [NumberField K] [IsAlgClosed Ω] [Algebra ℚ Ω] [Finite ι]
    {io : K →+* Ω} {t : σ → Ω} {ψ : ι → Ω} (hind : AlgebraicIndependent ℚ t)
    (hw : ∀ x, HasWeight t H (ψ x))
    (hH : ((fun τ : Ω ≃+* Ω => ⇑τ ∘ ψ) ''
      {τ | (∀ y, τ (io y) = io y) ∧ ∀ i, τ (t i) = t i}).encard ≤ H) :
    Nonempty (MonomialBasis (io.comp (algebraMap (𝓞 K) K)) t H ψ) := by
  have hinj : Function.Injective (eval₂Hom io t) := by
    let := io.toAlgebra
    exact hind.extendScalars K
  obtain ⟨F, _, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra (MvPolynomial σ K) F),
      CharZero F ∧ IsFractionRing (MvPolynomial σ K) F :=
    ⟨FractionRing (MvPolynomial σ K), inferInstance, inferInstance, inferInstance, inferInstance⟩
  let : Algebra F Ω := (IsFractionRing.lift hinj).toAlgebra
  have he : ∀ P, algebraMap F Ω (algebraMap (MvPolynomial σ K) F P) = eval₂Hom io t P :=
    IsFractionRing.lift_algebraMap hinj
  have hψ : ∀ x, IsIntegral F (ψ x) := fun x => by
    obtain ⟨M, hM, h⟩ := (hw x).isIntegralElem
    rw [show t = algebraMap F Ω ∘ algebraMap (MvPolynomial σ K) F ∘ X by ext; simp [he],
      ← comp_eval₂Hom_int, ← Polynomial.eval₂_map] at h
    exact ⟨_, hM.map _, h⟩
  let L := IntermediateField.adjoin F (Set.range ψ)
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 hψ)
  let y : ι → L := fun x => ⟨ψ x, IntermediateField.subset_adjoin F _ ⟨x, rfl⟩⟩
  change Nonempty (MonomialBasis _ t H (algebraMap L Ω ∘ y))
  refine nonempty_monomialBasis_of_finrank_le (F := F) _ (fun P => ?_) ?_ hw ?_
  · rw [← IsScalarTower.algebraMap_apply, he, eval₂Hom_map_hom]
  · refine Subalgebra.map_injective (f := L.val) Subtype.val_injective ?_
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, IntermediateField.range_val]
    exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (Set.forall_mem_range.2 fun x => (hψ x).isAlgebraic)).symm
  refine Nat.cast_le.1 (le_trans (finrank_adjoin_le_encard hψ fun τ => ?_) hH)
  have hτ : ∀ P, τ (eval₂Hom io t P) = eval₂Hom io t P := fun P => he P ▸ τ.commutes _
  exact ⟨τ.toRingEquiv, ⟨fun y => by simpa using hτ (C y), fun i => by simpa using hτ (X i)⟩, rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Bound.Weight
