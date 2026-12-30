import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out ClassSubquotientOfProduct)
open BaseChangeAndInduction.G
namespace SplitPlaceConstant
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem psi_pull {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) : AutomorphicRepresentationsGL.Ld.pψ e (ψv w) = ψv v := by
  ext y
  show ((ψv w (e y) : Circle) : ℂ) = ψv v y
  rw [addChar_isSplitCompletionIso_incl hs y]
theorem gam_w (gl : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v)
    (τ : CF k') {w : AutomorphicTensorProduct.Pl k'} (hu : und C.le w = v) {e : (ptV k v).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl C.le) v w e) :
    MeromorphicEq (gam (localComponentClass τ.f w) (ch 1) (ψv w))
      (multisetGammaFactor ((supp (localComponentClass τ.f w)).map (pull e.toRingHom)) {ch 1} (ψv v)) := by
  obtain ⟨-, -, G, dT, gT, -⟩ := gl _ _ τ.f w τ.2
  have pT : 0 < dm (localComponentClass τ.f w) := dT.symm ▸ τ.2
  have hf := fd_split P C hd hu hv
  have ts : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := splE_incl he hf
  have c1 : Continuous (1 : Chr (ptV k' w)) := continuous_const
  have key := multisetGammaFactor_pull ts G (S := supp (localComponentClass τ.f w)) (T := {ch (1 : Chr (ptV k' w))})
    (fun a m => ⟨(allCuspidal_support pT a m).pos, (allCuspidal_support pT a m).gp G⟩)
    (fun a m => by
      rw [Multiset.mem_singleton.1 m]; exact ⟨(cuspidal_charClass c1).pos, (cuspidal_charClass c1).gp G⟩)
  have q : pull e.toRingHom (ch (1 : Chr (ptV k' w))) = ch (1 : Chr (ptV k v)) := by
    rw [pull_character_class]; rfl
  rw [Multiset.map_singleton, q, psi_pull he] at key
  rw [key]
  exact gam_supp_left G pT (cuspidal_charClass c1).pos gT ((cuspidal_charClass c1).gp G)
end SplitPlaceConstant
theorem constSplit (gl : Glob) (P : AutomorphicTensorProduct.Places) : CyclicBaseChange₃.ConstSplit := by
  intro k k' _ _ d s σ η C hd τ Sg uτ uS hW hE v c hv H
  have H1 := H 1 continuous_const
  have cN1 : ∀ w, cN C.le w (1 : Chr (ptV k v)) = 1 := fun _ => rfl
  simp only [cN1] at H1
  obtain ⟨-, -, Gv, dS, gS, -⟩ := gl _ _ Sg.f v Sg.2
  have pS : 0 < dm (localComponentClass Sg.f v) := dS.symm ▸ Sg.2
  have c1 : Continuous (1 : Chr (ptV k v)) := continuous_const
  have hx : ∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e := fun w m => exists_isSplitCompletionIso_of_splitIn P C hd (mem_placesOver₆.1 m) hv
  have hs := CompositumBaseChange.localSupport_eq_sum_of_exactInductionAtSplit hE v hx
  simp only [isobaricSupport, Multiset.singleton_bind] at hs
  have hg : IsMeromorphicNowhereLocallyZero (gam (localComponentClass Sg.f v) (ch 1) (ψv v)) := isMeromorphicNowhereLocallyZero_gamma Gv pS (cuspidal_charClass c1).pos gS ((cuspidal_charClass c1).gp Gv)
  have e1 : MeromorphicEq (gam (localComponentClass Sg.f v) (ch 1) (ψv v)) fun z => ∏ w ∈ ov C.le v, gam (localComponentClass τ.f w) (ch 1) (ψv w) z := by
    refine (gam_supp_left Gv pS (cuspidal_charClass c1).pos gS ((cuspidal_charClass c1).gp Gv)).trans ?_
    have e2 : multisetGammaFactor (supp (localComponentClass Sg.f v)) {ch 1} (ψv v) =
        fun z => ∏ w ∈ ov C.le v, multisetGammaFactor ((supp (localComponentClass τ.f w)).map (CompositumBaseChange.pOf C.le v w)) {ch 1} (ψv v) z := by
      rw [hs]
      exact multisetGamma_sum_left (ov C.le v).val fun w => (supp (localComponentClass τ.f w)).map (CompositumBaseChange.pOf C.le v w)
    rw [e2]
    refine MeromorphicEq.symm (MeromorphicEq.prod _ fun w m => ?_)
    obtain ⟨e, he⟩ := hx w m
    rw [CompositumBaseChange.pOf_eq he]
    exact SplitPlaceConstant.gam_w gl P C hd hv τ (mem_placesOver₆.1 m) he
  have e4 : MeromorphicEq (fun z => (1 : ℂ) * gam (localComponentClass Sg.f v) (ch 1) (ψv v) z) fun z => c * gam (localComponentClass Sg.f v) (ch 1) (ψv v) z := by
    simpa using e1.trans H1
  have := MeromorphicEq.cancel_right (f := fun _ => (1 : ℂ)) (g := fun _ => c) hg e4
  exact (congrFun (this.eq_of_cont continuous_const continuous_const) 0).symm
end BaseChangeAndInduction
