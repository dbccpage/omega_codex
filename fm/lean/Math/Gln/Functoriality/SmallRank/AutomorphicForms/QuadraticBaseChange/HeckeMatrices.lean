import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RationalFieldTower
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticRadicalTower
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct Dat)

theorem sq_nu {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a : Cl x} (w : IsGenericClass ψ a) (z : Fin 2 → ℂ)
    (e : supp a = (Finset.univ.val.map z).map fun u => ch (nu x u)) :
    ClassSubquotientOfProduct a (List.ofFn fun i => ch (nu x (z i))) := by
  have cu : ∀ u : ℂ, Cu (ch (nu x u)) := fun u => cuspidal_charClass (nu_cont _)
  set l : List (Cl x × ℕ) := List.ofFn fun i => (ch (nu x (z i)), 0) with hl
  have hl' : (Multiset.ofList l) = (Finset.univ.val.map z).map (fun u => (ch (nu x u), 0)) := by
    rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn]; rfl
  have c : AutomorphicTensorProduct.CuspidalMultisegment (Multiset.ofList l) := fun p hp => by
    rw [hl'] at hp
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hp
    exact cu u
  have e' : supp a = (Multiset.ofList l).bind AutomorphicTensorProduct.str := by
    rw [hl', Multiset.bind_map, e, ← Multiset.bind_singleton]
    refine Multiset.bind_congr fun u _ => ?_
    simp [AutomorphicTensorProduct.str, tw_nu_zero]
  have h := AutomorphicTensorProduct.sq_of_supp G w c e'
  have : l.map AutomorphicTensorProduct.qs = List.ofFn fun i => ch (nu x (z i)) := by
    rw [hl, List.map_ofFn]
    exact congrArg _ (funext fun i => AutomorphicTensorProduct.segmentClass_zero (cu _))
  rwa [this] at h

theorem heckeT (hG : Glob) : QuadraticBaseChangeDatum.HeckeT := by
  intro k k' _ _ h π π' v w e he hq hs hsph α hα
  obtain ⟨-, z, hz, hαz⟩ := hα
  have e1 := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := ptV k v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) hz
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := of_splE he hq.symm
  have e2 : supp (localComponentClass π' w) = (Finset.univ.val.map z).map fun u => ch (nu (ptV k' w) u) := by
    rw [hs, localComponentClass, e1, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by
      show pull e.symm.toRingHom (ch (nu (ptV k v) a)) = _
      rw [pull_character_class, nu_pull tp.symm]
  obtain ⟨g, -, G, -, gp, -⟩ := hG k' 2 π' w two_pos
  have hsq := sq_nu G gp z e2
  have d : Dat (borel 2) (fun i => (AutomorphicRepresentationsGL.triv _).tw (z i)) (List.ofFn fun i => ch (nu (ptV k' w) (z i))) :=
    ⟨fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) (z i)).symm (good_chr (nu_cont _)),
      congrArg List.ofFn (funext fun i => BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) (z i))⟩
  have hq' := LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.any g d hsq
  have e3 := AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := ptV k' w) (β := borel 2) (fun _ => AutomorphicRepresentationsGL.triv _) z
  rw [e3] at hq'
  exact ⟨hsph, z, hq', fun a => by rw [hαz a, hq]⟩
end BaseChangeAndInduction.QuadraticRadicalTower
end
end
section
namespace BaseChangeAndInduction

theorem splitImaginaryQuadraticTowerExists_holds : QuadraticBaseChangeDatum.SplitImaginaryQuadraticTowerExists := QuadraticRadicalTower.splitImaginaryQuadraticTower_exists

theorem heckeT (hG : Glob) : QuadraticBaseChangeDatum.HeckeT := QuadraticRadicalTower.heckeT hG

theorem maassBC_of' (hB : BC2) (hA2 : Arch2) (hN : WeakLiftNonSplitProperties) (hP1 : P1) (hG : Glob) (hE : LocalExponentBounds) (hWO : WeakLiftFormalProperties)
    (hP : AutomorphicTensorProduct.Places) (hSF : AutomorphicTensorProduct.SplitF) : MaassBC :=
  QuadraticBaseChangeDatum.maassBC_of hB hA2 hN hP1 hG hE hWO hP hSF splitImaginaryQuadraticTowerExists_holds (heckeT hG)

end BaseChangeAndInduction
end
