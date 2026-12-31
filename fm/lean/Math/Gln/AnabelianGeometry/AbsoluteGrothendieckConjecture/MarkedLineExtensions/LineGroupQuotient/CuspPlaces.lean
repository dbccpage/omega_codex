import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.CuspInertia

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}
variable {Ω : Type} [Field Ω] [Algebra KK Ω] [IsAlgClosure KK Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω] [IsScalarTower (Qb p) KK Ω] [Algebra (RatFunc ℚ_[p]) Ω]
  [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
variable [Algebra (RatFunc ℚ_[p]) KK] [IsScalarTower (RatFunc ℚ_[p]) KK Ω] [CompactSpace E] [N.Normal]
  (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hc : Continuous pr) (hs : Function.Surjective (prG pr p ι))
  (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t)
  (hXK : algebraMap (RatFunc ℚ_[p]) KK RatFunc.X = t)
  (hCK : ∀ c : ℚ_[p], algebraMap (RatFunc ℚ_[p]) KK (RatFunc.C c) =
    algebraMap (Qb p) KK (algebraMap ℚ_[p] (Qb p) c))

include hXK hCK in
theorem exists_place_onto_finite_cusp (hN : N ≤ pr.ker) (hmem : ∀ c, x c ∈ pr.ker) (c : Fin (m + 2)) :
    ∃ (O : ValuationSubring Ω) (f : E), IsPlaceOverPoint ℚ_[p] O (algebraMap ℚ_[p] Ω (y c)) ∧
      Onto pr ℚ_[p] N (lineGroupToQuotient hT hc hs hX) O f (x c.castSucc) := by
  obtain ⟨O', f, hC, hnu, hS⟩ := hT.cusp c
  obtain ⟨O, rfl⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω) O'
  refine ⟨O, f, ⟨isAlgebraic_algebraMap _, fun c' ↦ ?_, ?_⟩,
    onto_of_isKernelPlaceStabiliser hT hc hs hX hXK hCK hN (hmem _) hS⟩
  · rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) Ω, IsScalarTower.algebraMap_apply (Qb p) KK Ω]
    exact hC _
  · rw [hX, IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) Ω, IsScalarTower.algebraMap_apply (Qb p) KK Ω,
      ← map_sub, ← mem_nonunits_comap_iff₂]
    exact hnu

include hXK hCK in
theorem exists_place_onto_cusp_at_infinity (hN : N ≤ pr.ker) (hmem : ∀ c, x c ∈ pr.ker) :
    ∃ (O : ValuationSubring Ω) (f : E), AtI ℚ_[p] O ∧
      Onto pr ℚ_[p] N (lineGroupToQuotient hT hc hs hX) O f (x (Fin.last (m + 2))) := by
  obtain ⟨O', f, hC, ht, hS⟩ := hT.cuspI
  obtain ⟨O, rfl⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω) O'
  refine ⟨O, f, ⟨fun c' ↦ ?_, ?_⟩, onto_of_isKernelPlaceStabiliser hT hc hs hX hXK hCK hN (hmem _) hS⟩
  · rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) Ω, IsScalarTower.algebraMap_apply (Qb p) KK Ω]
    exact hC _
  · rw [hX]
    exact ht

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
