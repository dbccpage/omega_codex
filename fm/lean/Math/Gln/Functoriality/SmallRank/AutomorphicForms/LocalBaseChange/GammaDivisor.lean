import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
theorem meromorphicOrderAt_const_mul {f : ℂ → ℂ} (hf : IsMeromorphicNowhereLocallyZero f) {c : ℂ} (c0 : c ≠ 0) (s : ℂ) :
    meromorphicOrderAt (fun s => c * f s) s = meromorphicOrderAt f s := by
  rw [IsMeromorphicNowhereLocallyZero.order_mul (isMeromorphicNowhereLocallyZero_const c0) hf s, meromorphicOrderAt_const]
  simp [c0]
theorem rankinSelbergPoleOrder_eq_of_multisetGamma_eq {x y : Pt} {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} (hG : GoodPsi x ψ) (hG' : GoodPsi y ψ')
    {S T : Multiset (Cl x)} {S' T' : Multiset (Cl y)} (hS : AllCuspidal S) (hT : AllCuspidal T) (hS' : AllCuspidal S') (hT' : AllCuspidal T')
    {c : ℂ} (c0 : c ≠ 0) (e : MeromorphicEq (multisetGammaFactor S' T' ψ') fun s => c * multisetGammaFactor S T ψ s) : FF S' T' = FF S T := by
  have d := BaseChangeAndInduction.G.gammaOrderProperties_of_allCuspidal hG hS hT
  have d' := BaseChangeAndInduction.G.gammaOrderProperties_of_allCuspidal hG' hS' hT'
  refine eq_of_sub_shift_eq_of_bounded_support d'.2.1 d.2.1 fun s => ?_
  have h1 := d'.1 s
  have h2 := d.1 s
  rw [e.order s, meromorphicOrderAt_const_mul (BaseChangeAndInduction.meromorphic_gamM_of_cuspidal hG hS hT) c0 s, h2] at h1
  exact_mod_cast h1.symm
theorem classScalarProduct_eq_of_multisetGamma_eq {x y : Pt} {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} (hG : GoodPsi x ψ) (hG' : GoodPsi y ψ')
    {S T : Multiset (Cl x)} {S' T' : Multiset (Cl y)} (hS : AllCuspidal S) (hT : AllCuspidal T) (hS' : AllCuspidal S') (hT' : AllCuspidal T')
    {c : ℂ} (c0 : c ≠ 0) (e : MeromorphicEq (multisetGammaFactor S' T' ψ') fun s => c * multisetGammaFactor S T ψ s) : ip S' (T'.map mirrorClass) = ip S (T.map mirrorClass) := by
  rw [← rankinSelbergPoleOrder_zero, ← rankinSelbergPoleOrder_zero, rankinSelbergPoleOrder_eq_of_multisetGamma_eq hG hG' hS hT hS' hT' c0 e]
end BaseChangeAndInduction.LocalBaseChange₃
