import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.FiniteDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGeneratorsUnit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.WeightOneForms

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.E3

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
  (hF : T.Full)

def negCuspPlaceDivisorAtEveryPrime : Dv (Qb p) (T.M ⊤) := -∑ c, Finsupp.single (cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF c) 1

theorem negCuspDivisor_apply_atEveryPrime (b : Place (Qb p) (T.M ⊤)) :
    negCuspPlaceDivisorAtEveryPrime T hF b = -∑ c, (Finsupp.single (cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF c) (1 : ℤ)) b := by
  simp [negCuspPlaceDivisorAtEveryPrime]

theorem negCuspDivisor_nonpos_atEveryPrime (b : Place (Qb p) (T.M ⊤)) : negCuspPlaceDivisorAtEveryPrime T hF b ≤ 0 := by
  classical
  rw [negCuspDivisor_apply_atEveryPrime, neg_nonpos]
  exact Finset.sum_nonneg fun c _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem negCuspDivisor_cuspBasePlace_le_neg_one_atEveryPrime (c : Fin X.n) : negCuspPlaceDivisorAtEveryPrime T hF (cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF c) ≤ -1 := by
  classical
  rw [negCuspDivisor_apply_atEveryPrime, neg_le_neg_iff]
  have h := Finset.single_le_sum (f := fun c' => (Finsupp.single (cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF c') (1 : ℤ)) (cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF c))
    (fun c' _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num) (Finset.mem_univ c)
  simpa using h

include hG hO in
theorem mem_hodgeTateJetWeights_of_mem_weightOneFormSubspace_atEveryPrime (g : T.M ⊤) (hg : g ∈ weightOneFormSubspaceAtEveryPrime hO T) : g ∈ WW (negCuspPlaceDivisorAtEveryPrime T hF) := by
  obtain ⟨w, hw, hg⟩ := hg
  by_cases h0 : g = 0
  · left; exact h0
  right
  intro b
  obtain ⟨O, hOb⟩ := exists_fixedFieldPlace_top_eq_atEveryPrime T.toPre0AtEveryPrime b
  obtain ⟨ν, hν⟩ := (existsUnique_gen_top_atEveryPrime hG T.toPre0AtEveryPrime O).exists
  obtain ⟨g1, h1, hres⟩ := (((hO X A T ⊤ isOpen_coe_top_subgroup_atEveryPrime).1 w hw).2 _ hg).2.1
  have he : g1 = g := Subtype.ext h1
  subst he
  rcases (hres b O ν (by rw [← hOb]; rfl) hν).1 with h | ⟨h2, h3⟩
  · exact absurd h h0
  by_cases hν1 : ν = 1
  · have hwa : ∀ a b, w (a * b) = w a + w b := fun a b => hw.2.1 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
    rw [hν1] at h3
    exact (negCuspDivisor_nonpos_atEveryPrime T hF b).trans (h3 (additive_map_one_eq_zero_atEveryPrime hwa))
  · obtain ⟨c, hc⟩ := exists_fixedFieldPlace_eq_cuspBasePlace_atEveryPrime T.toPre0AtEveryPrime hF O hν hν1
    rw [← hOb, hc]
    rw [← hOb, hc] at h2
    exact (negCuspDivisor_cuspBasePlace_le_neg_one_atEveryPrime T hF c).trans h2

include hG hF in
theorem finiteDimensional_weightOneFormSubspace_atEveryPrime : FiniteDimensional (Qb p) (weightOneFormSubspaceAtEveryPrime hO T) := by
  have hRR := (riemannRochTheorem_holds (Qb p) (T.M ⊤) (negCuspPlaceDivisorAtEveryPrime T hF)).2.1
  have hle : weightOneFormSubspaceAtEveryPrime hO T ≤ Submodule.span (Qb p) (WW (negCuspPlaceDivisorAtEveryPrime T hF)) := fun g hg =>
    Submodule.subset_span (mem_hodgeTateJetWeights_of_mem_weightOneFormSubspace_atEveryPrime hG hO T hF g hg)
  exact Submodule.finiteDimensional_of_le hle

end

end

end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
