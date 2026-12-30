import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.ConstantRootsStatement
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.KummerValue

noncomputable section

namespace PadicSections
namespace G

open Polynomial RootReductionIntegrality ValuationTaylorExpansion NearbyMonicRoots FixedRootReduction KummerValueAtFixedRoot

theorem rc2RedA2_holds : PadicSections.G.Rc2RedA2 := by
  intro p _ x W N hFr c hc hcl A Bb hAk hBk hAm _ hsim hBne hfix
  haveI : CharP (HE.RatFuncZModClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)).injective p
  obtain ⟨hN, hxW, hxv⟩ := hFr
  have hcK : IsFrobeniusPowerFixed p c := hc
  have hcW : c ∈ W := k_mem W hcK
  have hXW : HE.cX p ∈ W := by
    have h := add_mem (mem_of_lt W hcl) hcW
    simpa using h
  have inner : ∀ P : Polynomial (HE.RatFuncZModClosure p), (∀ i, IsFrobeniusPowerFixed p (P.coeff i)) →
      P.eval (HE.cX p) ∈ W ∧ IsFrobeniusPowerFixed p (P.eval c) ∧
        W.valuation (P.eval c - P.eval (HE.cX p)) < 1 := fun P hP =>
    ⟨eval_mem W P (fun i => k_mem W (hP i)) hXW, k_eval P hP hcK,
      cl_eval W P P (fun i => k_mem W (hP i)) (fun i => by simp) hcW hXW (cl_symm W hcl)⟩
  have hAi : ∀ k, ∀ i, IsFrobeniusPowerFixed p ((A.coeff k).coeff i) := hAk
  have hBi : ∀ k, ∀ i, IsFrobeniusPowerFixed p ((Bb.coeff k).coeff i) := hBk
  have hFc : ∀ k, (A.map (evalRingHom (HE.cX p))).coeff k ∈ W := fun k => by
    rw [coeff_map, coe_evalRingHom]; exact (inner _ (hAi k)).1
  have hGk : ∀ k, IsFrobeniusPowerFixed p ((A.map (evalRingHom c)).coeff k) := fun k => by
    rw [coeff_map, coe_evalRingHom]; exact (inner _ (hAi k)).2.1
  have hFG : ∀ k, W.valuation ((A.map (evalRingHom c)).coeff k -
      (A.map (evalRingHom (HE.cX p))).coeff k) < 1 := fun k => by
    rw [coeff_map, coeff_map, coe_evalRingHom, coe_evalRingHom]; exact (inner _ (hAi k)).2.2
  have hBc : ∀ k, (Bb.map (evalRingHom (HE.cX p))).coeff k ∈ W := fun k => by
    rw [coeff_map, coe_evalRingHom]; exact (inner _ (hBi k)).1
  have hBGk : ∀ k, IsFrobeniusPowerFixed p ((Bb.map (evalRingHom c)).coeff k) := fun k => by
    rw [coeff_map, coe_evalRingHom]; exact (inner _ (hBi k)).2.1
  have hBB : ∀ k, W.valuation ((Bb.map (evalRingHom c)).coeff k -
      (Bb.map (evalRingHom (HE.cX p))).coeff k) < 1 := fun k => by
    rw [coeff_map, coeff_map, coe_evalRingHom, coe_evalRingHom]; exact (inner _ (hBi k)).2.2
  have hFm : (A.map (evalRingHom (HE.cX p))).Monic := hAm.map _
  have hGm : (A.map (evalRingHom c)).Monic := hAm.map _
  have hdeg : (A.map (evalRingHom (HE.cX p))).natDegree = (A.map (evalRingHom c)).natDegree := by
    rw [hAm.natDegree_map, hAm.natDegree_map]
  have hfix' : (A.map (evalRingHom (HE.cX p))).map (x.toRingEquiv : HE.RatFuncZModClosure p →+* HE.RatFuncZModClosure p) =
      A.map (evalRingHom (HE.cX p)) := by
    ext k; rw [coeff_map]; simpa using hfix k
  refine ⟨res (p := p) W (A.map (evalRingHom c)), ?_, ?_⟩
  · exact bij W x.toRingEquiv N hxW hxv _ _ hFm hGm hFc hGk hFG hdeg hsim hfix'
  · intro α hα hαx q hq1 hqd w hw hζ
    obtain ⟨hrk, hr0, har⟩ := res_spec W _ _ hFm hGm hFc hGk hFG hα
    exact kummer W x.toRingEquiv N hN hxv _ _ hBc hBGk hBB (root_mem W _ hFm hFc hα) hrk har
      (hBne _ hrk hr0) q hq1 hqd w hw hζ

end G
end PadicSections

end
