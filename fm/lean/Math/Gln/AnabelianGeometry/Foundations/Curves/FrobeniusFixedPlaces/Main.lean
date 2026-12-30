import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.CountOffS
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.TraceComparison
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.FrobeniusTraceCount
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.FromTraceFormula

noncomputable section

namespace PadicSections
namespace G

open B FiniteLevelTraceDefs LayerFrobenius LayerPlacesOver SUnitsModPowers LayerFixedPlaces₂ LayerKummerTheory

attribute [local instance] layerConstantAlgebra

theorem layerOrbitCount_of (hTF : FrobeniusTraceFormula.TraceFormulaModPrimePower) (hW1 : HR.WeilSchmidtFrobenius) : TraceFormulaFiniteLevelParts.LayerTraceOrbitCount := by
  intro k L A _ _ _ _ _ l _ S Q ph hk hFb hL hA hAlg hl0 hHyp hne hF α hα' hα U hN hU hS W gx hW g m
  haveI := hk
  haveI := hN
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · haveI : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have hl : l.Prime := Fact.out
  have hb : twBase k L A l := ⟨hk, hL, hA, hAlg, hl, hl0⟩
  obtain ⟨hp, d, hd1, hQ⟩ := char_of_frob hF
  haveI : Fact (ringChar k).Prime := ⟨hp⟩
  haveI : CharP k (ringChar k) := ringChar.charP k
  have hQ0 : 0 < Q := by rw [hQ]; exact pow_pos hp.pos _
  have hG := isGalois_proLTower k L A l S
  haveI : CompactSpace (towerGaloisGroup₂ k L A l S) := (galois_towerGroup_isProL k L A l S hb).2.1
  have hst := stab_psi hN (ptStab_of_stable hα hS) g
  have hSfin := layerPlaces_finite hU hG hb hHyp.1 (U := U)
  let Sf := hSfin.toFinset
  have hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U := Set.Finite.coe_toFinset hSfin
  have hKe := keeps_layerPlaces hF hQ0 U g hst hSf
  obtain ⟨V0, hV0⟩ := layerPlaces_nonempty U hne
  have hV0' : V0 ∈ Sf := by rw [← Finset.mem_coe, hSf]; exact hV0
  have hFU : IsFunField k (towerLayerField U) := isFunField_openLayer hk hL U hU
  have hconst : ∀ a : k, (sU hF hQ0 U g hst).σ (algebraMap k (towerLayerField U) a) =
      algebraMap k (towerLayerField U) a ^ (ringChar k ^ d) := fun a => by
    apply Subtype.ext
    rw [coe_layerFrobenius_apply, ← hQ]
    exact psi_const hF g a
  have horb := finite_orbit_sU hF hQ0 hAlg U g hst
  obtain ⟨hfinAll, hXf, hXfin, hoff⟩ := off_count hTF hW1 hFb hFU (ringChar k) d hd1
    (sU hF hQ0 U g hst) hconst horb hKe V0 hV0' l m hl hl0 hm
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have htr := trace_unitsModPowers_eq_mul_trace_twistedConjAction (towerKummerTheory_of_layerTowerEqTower twLayer) hb hz hα hα' hF hQ0 hU hN hS g hst m hSf hKe
  have hcnt := card_off hα hF hQ0 hAlg hb hU hS g hst hSf W gx hW hfinAll
  rw [hcnt] at hoff
  rw [htr, ← hQ] at hoff
  push_cast at hoff
  linear_combination hoff

theorem layerTraceOrbitCount_holds : TraceFormulaFiniteLevelParts.LayerTraceOrbitCount :=
  layerOrbitCount_of FrobeniusTraceFormula.traceFormulaModPrimePower_holds (w1_fin FrobeniusTraceFormula.traceFormulaModPrimePower_holds)

end G
end PadicSections
