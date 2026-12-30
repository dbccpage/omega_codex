import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.BaseFunctionField
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [IsGalois M Ω] {π : (Ω ≃ₐ[M] Ω) →* F}
  {s : G1 →* RingAut Ω} {S : Finset (Place (Qb p) M)}
  (hp : p ≠ 2) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1)
  (hG : CurveSurfaceGroup.Grp p S π)

variable (M) in
def linearParameter (a : Qb p) : M := algebraMap (RatFunc (Qb p)) M (RatFunc.X - RatFunc.C a)

theorem linearParameter_ne (a : Qb p) : linearParameter M a ≠ 0 := by
  unfold linearParameter
  rw [Ne, map_eq_zero]
  have : (RatFunc.X - RatFunc.C a : RatFunc (Qb p)) = algebraMap (Qb p)[X] (RatFunc (Qb p)) (X - C a) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this, map_eq_zero_iff _ (IsFractionRing.injective (Qb p)[X] (RatFunc (Qb p)))]
  exact X_sub_C_ne_zero a

theorem liesOver_X_sub_C_iff_valuation_linearParameter_lt_one (V : Place (Qb p) M) (a : Qb p) : LiesOver V (X - C a) ↔ V.1.valuation (linearParameter M a) < 1 := by
  unfold LiesOver linearParameter
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem kernelFieldTower_x_sub_eq_linearParameter (a : Qb p) : (kernelFieldTower hp hF hA hs hc hG).x - algebraMap (Qb p) (kernelFieldTower hp hF hA hs hc hG).KK a =
    (algebraMap M (kernelFixedField π) (linearParameter M a) : kernelFixedField π) := by
  unfold R.Pre0.x linearParameter
  rw [map_sub]
  show algebraMap M (kernelFixedField π) (algebraMap (RatFunc (Qb p)) M RatFunc.X) -
      algebraMap M (kernelFixedField π) (algebraMap (Qb p) M a) = _
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M, RatFunc.algebraMap_eq_C, ← map_sub]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem kernelFieldTower_par_top_x_sub_algebraMap (a0 : Qb p) (hL : ∀ V : Place (Qb p) M, LiesOver V (X - C a0) → IsUnif V (linearParameter M a0))
    (O : Place (Qb p) (kernelFieldTower hp hF hA hs hc hG).KK)
    (hO : O.1.valuation ((kernelFieldTower hp hF hA hs hc hG).x - algebraMap (Qb p) (kernelFieldTower hp hF hA hs hc hG).KK a0) < 1) :
    (kernelFieldTower hp hF hA hs hc hG).Par ⊤ O
      ((kernelFieldTower hp hF hA hs hc hG).x - algebraMap (Qb p) (kernelFieldTower hp hF hA hs hc hG).KK a0) := by
  rw [kernelFieldTower_x_sub_eq_linearParameter] at hO ⊢
  haveI := isIntegral_kernelFixedField (π := π)
  have hLO : LiesOver (placeBelowIntegralExtension algebraMap_kernelFixedField_apply (O : Place (Qb p) (kernelFixedField π))) (X - C a0) := by
    rw [liesOver_X_sub_C_iff_valuation_linearParameter_lt_one]
    exact (valuation_map_lt_one_iff_comap_valuation_lt_one _ O.1 _).1 hO
  obtain ⟨h0, -, h2⟩ := hL _ hLO
  refine ⟨(M_iff hp hF hA hs hc hG _).2 ⟨_, rfl⟩, fun h => h0 ?_, hO, fun z hz hz1 => ?_⟩
  · exact (algebraMap M (kernelFixedField π)).injective (h.trans (map_zero _).symm)
  · obtain ⟨m, rfl⟩ := (M_iff hp hF hA hs hc hG z).1 hz
    exact (valuation_map_le_iff_comap_valuation_le _ O.1 m _).2 (h2 m ((valuation_map_lt_one_iff_comap_valuation_lt_one _ O.1 m).1 hz1))

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
