import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.SeparableCountLemmas

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial

theorem separableExtensionCount_of_weightedDegreeRules (h : WeightedDegreeRules) : SeparableExtensionCount := by
  intro k L _ _ g _ _ _
  let _ : Algebra (MvPolynomial (Fin g) k) L :=
    ((algebraMap (FractionRing (MvPolynomial (Fin g) k)) L).comp
      (algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k)))).toAlgebra
  have _ : IsScalarTower (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k)) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  show Cnt (algebraMap (MvPolynomial (Fin g) k) L) _
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin g) k) L) :=
    (algebraMap (FractionRing (MvPolynomial (Fin g) k)) L).injective.comp
      (IsFractionRing.injective _ _)
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (MvPolynomial (Fin g) k)
    (FractionRing (MvPolynomial (Fin g) k)) L
  have hc : ∀ x, ∃ c, HasDegreeAtMost (algebraMap (MvPolynomial (Fin g) k) L) c (b x) := fun x => by
    obtain ⟨χ, hχ, hev⟩ := hb x
    exact (h k L g _ hinj).2.2.2.2.1 (b x) χ hχ hev
  choose cf hcf using hc
  have hbC : ∀ x, HasDegreeAtMost (algebraMap (MvPolynomial (Fin g) k) L) (∑ y, cf y) (b x) := fun x =>
    (h k L g _ hinj).2.2.2.1 _ _ _
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)) (hcf x)
  refine ⟨∑ y, cf y + 1, fun d N z hind hz => ?_⟩
  have hw : ∀ i x, HasDegreeAtMost (algebraMap (MvPolynomial (Fin g) k) L) (d + ∑ y, cf y) (z i * b x) :=
    fun i x => (h k L g _ hinj).2.1 _ _ _ _ (hz i) (hbC x)
  choose P hP hPt using fun i x => exists_mvPolynomial_eq_trace h (d + ∑ y, cf y) (z i * b x) (hw i x)
  let M : Matrix (s × (Fin g → Fin (d + ∑ y, cf y + 1))) (Fin N) k :=
    fun r i => (P i r.1).coeff (exponentOfFinFun r.2)
  have hinjM : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    apply hind a
    refine (traceForm_nondegenerate (FractionRing (MvPolynomial (Fin g) k)) L).1 _ ?_
    have hbx : ∀ x, Algebra.traceForm (FractionRing (MvPolynomial (Fin g) k)) L
        (∑ i, algebraMap (MvPolynomial (Fin g) k) L (MvPolynomial.C (a i)) * z i) (b x) = 0 := by
      intro x
      have hQ : ∑ i, MvPolynomial.C (a i) * P i x = 0 := by
        refine zero_of_coeff (d + ∑ y, cf y) _ ?_ ?_
        · intro j
          refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
          exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP i x j)
        · intro t
          have := congrFun ha (x, t)
          simp only [Pi.zero_apply, M] at this
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_C_mul]
          rw [← this]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [Algebra.traceForm_apply, Finset.sum_mul, map_sum]
      have hterm : ∀ i ∈ Finset.univ, Algebra.trace (FractionRing (MvPolynomial (Fin g) k)) L
          (algebraMap (MvPolynomial (Fin g) k) L (MvPolynomial.C (a i)) * z i * b x) =
          algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k))
            (MvPolynomial.C (a i) * P i x) := by
        intro i _
        rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin g) k)
          (FractionRing (MvPolynomial (Fin g) k)) L, mul_assoc, ← Algebra.smul_def,
          LinearMap.map_smul, smul_eq_mul, ← hPt i x, map_mul]
      rw [Finset.sum_congr rfl hterm, ← map_sum, hQ, map_zero]
    intro v
    have hf := b.ext (f₁ := Algebra.traceForm (FractionRing (MvPolynomial (Fin g) k)) L
      (∑ i, algebraMap (MvPolynomial (Fin g) k) L (MvPolynomial.C (a i)) * z i)) (f₂ := 0)
      (fun x => by rw [hbx x, LinearMap.zero_apply])
    rw [hf, LinearMap.zero_apply]
  have hle := LinearMap.finrank_le_finrank_of_injective hinjM
  rw [Module.finrank_fintype_fun_eq_card k, Module.finrank_fintype_fun_eq_card k] at hle
  rw [Module.finrank_eq_card_basis b]
  simpa [add_assoc] using hle

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
