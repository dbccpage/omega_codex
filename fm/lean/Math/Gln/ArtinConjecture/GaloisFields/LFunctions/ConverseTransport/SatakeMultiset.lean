import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTransport.UnramifiedFrobenius
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
set_option maxHeartbeats 800000
namespace ArtinGaloisProofs.ConverseIsobaricTransport

theorem loc_sat (G : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] (A : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k)
    (D : Multiset (Cl (ptV k v))) (φ₀ : WeilDeligneTheory.Par (ptV k v))
    (hD : ∀ a ∈ D, ∃ z, a = BaseChangeAndInduction.ch (nu (ptV k v) z)) (hsum : (D.map R).sum = φ₀)
    (hsup : isobaricSupport A v = D.bind supp) (hS : SphI A v) : satI A v = SymmetricPowerDeduction.Loc.sat φ₀ := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Multiset ℂ, D = Y.map fun z => BaseChangeAndInduction.ch (nu (ptV k v) z) := multiset_exists_eq_map hD
  obtain ⟨e1, e2⟩ := BaseChangeAndInduction.CyclicBaseChange₃.satake_and_support_eq_formUnramifiedExponents BaseChangeAndInduction.Main.glob A v hS
  rw [BaseChangeAndInduction.CyclicBaseChange₃.bind_support_map_unramifiedChar, e2] at hsup
  have e3 := BaseChangeAndInduction.CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq hsup
  rw [BaseChangeAndInduction.CyclicBaseChange₃.qv_ptV_v_eq_qv] at e3
  rw [e1, e3, ← hsum, Multiset.map_map]
  simp only [Function.comp_def, R_nu G]
  have hs : (Y.map fun z => ({AutomorphicRepresentationsGL.Lc.un (ptV k v) z} : WeilDeligneTheory.Par (ptV k v))).sum =
      (Y.map (AutomorphicRepresentationsGL.Lc.un (ptV k v)) : WeilDeligneTheory.Par (ptV k v)) := sum_sing _ _
  rw [hs]
  unfold SymmetricPowerDeduction.Loc.sat
  erw [Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  have h1 := satake_unramified_singleton (ptV k v) z
  unfold SymmetricPowerDeduction.Loc.sat at h1
  erw [Multiset.map_singleton, Multiset.singleton_inj] at h1
  refine Eq.trans ?_ h1.symm
  rw [← BaseChangeAndInduction.CyclicBaseChange₃.qv_ptV_v_eq_qv, q_eq]

end ArtinGaloisProofs.ConverseIsobaricTransport
