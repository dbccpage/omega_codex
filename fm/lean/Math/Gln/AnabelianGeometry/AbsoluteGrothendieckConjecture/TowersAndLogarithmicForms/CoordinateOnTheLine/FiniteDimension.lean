import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.WeightOneForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Characterisation

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.E3
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

section
variable (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
  (hF : T.Full)

def negCuspPlaceDivisor : Dv (Qb p) (T.M ⊤) := -∑ c, Finsupp.single (cuspBasePlace T.toPre0 hF c) 1

theorem negCuspDivisor_apply (b : Place (Qb p) (T.M ⊤)) :
    negCuspPlaceDivisor T hF b = -∑ c, (Finsupp.single (cuspBasePlace T.toPre0 hF c) (1 : ℤ)) b := by
  simp [negCuspPlaceDivisor]

theorem negCuspDivisor_nonpos (b : Place (Qb p) (T.M ⊤)) : negCuspPlaceDivisor T hF b ≤ 0 := by
  classical
  rw [negCuspDivisor_apply, neg_nonpos]
  exact Finset.sum_nonneg fun c _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem negCuspDivisor_cuspBasePlace_le_neg_one (c : Fin X.n) : negCuspPlaceDivisor T hF (cuspBasePlace T.toPre0 hF c) ≤ -1 := by
  classical
  rw [negCuspDivisor_apply, neg_le_neg_iff]
  have h := Finset.single_le_sum (f := fun c' => (Finsupp.single (cuspBasePlace T.toPre0 hF c') (1 : ℤ)) (cuspBasePlace T.toPre0 hF c))
    (fun c' _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num) (Finset.mem_univ c)
  simpa using h

include hG hO in
theorem mem_hodgeTateJetWeights_of_mem_weightOneFormSubspace (g : T.M ⊤) (hg : g ∈ weightOneFormSubspace hO T) : g ∈ WW (negCuspPlaceDivisor T hF) := by
  obtain ⟨w, hw, hg⟩ := hg
  by_cases h0 : g = 0
  · left; exact h0
  right
  intro b
  obtain ⟨O, hOb⟩ := exists_fixedFieldPlace_top_eq T.toPre0 b
  obtain ⟨ν, hν⟩ := (existsUnique_gen_top hG T.toPre0 O).exists
  obtain ⟨g1, h1, hres⟩ := (((hO X A T ⊤ isOpen_coe_top_subgroup).1 w hw).2 _ hg).2.1
  have he : g1 = g := Subtype.ext h1
  subst he
  rcases (hres b O ν (by rw [← hOb]; rfl) hν).1 with h | ⟨h2, h3⟩
  · exact absurd h h0
  by_cases hν1 : ν = 1
  · have hwa : ∀ a b, w (a * b) = w a + w b := fun a b => hw.2.1 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
    rw [hν1] at h3
    exact (negCuspDivisor_nonpos T hF b).trans (h3 (additive_map_one_eq_zero hwa))
  · obtain ⟨c, hc⟩ := exists_fixedFieldPlace_eq_cuspBasePlace T.toPre0 hF O hν hν1
    rw [← hOb, hc]
    rw [← hOb, hc] at h2
    exact (negCuspDivisor_cuspBasePlace_le_neg_one T hF c).trans h2

include hG hF in
theorem finiteDimensional_weightOneFormSubspace : FiniteDimensional (Qb p) (weightOneFormSubspace hO T) := by
  have hRR := (riemannRochTheorem_holds (Qb p) (T.M ⊤) (negCuspPlaceDivisor T hF)).2.1
  have hle : weightOneFormSubspace hO T ≤ Submodule.span (Qb p) (WW (negCuspPlaceDivisor T hF)) := fun g hg =>
    Submodule.subset_span (mem_hodgeTateJetWeights_of_mem_weightOneFormSubspace hG hO T hF g hg)
  exact Submodule.finiteDimensional_of_le hle

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
