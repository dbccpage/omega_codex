import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FinitelyGeneratedTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ChevalleyExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem extendedTower_proL_finitelyGenerated (hIo : TowerEmbeddingExists) (hLim : TowerReductionExists) (hK : ConstantReductionRankOne)
    (hFg : TowerGroupTopologicallyFG) : GaloisGroupProLFinitelyGenerated := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hl0 hFb S hS
  obtain ⟨hk, hL, hA, hLA, hc, hli, hgen⟩ := hB
  obtain ⟨io, hio, -, -⟩ := hIo k L A F AA l ⟨hk, hL, hA, hLA, hc, hli, hgen⟩ hAA hAlg hl hl0 S hS.1
  haveI : IsAlgClosed k := hk
  have hinf : Infinite (HPlace k L) := (PadicSections.V.CBaseT_base k L hL).2.2.2.2.1
  obtain ⟨z, hz⟩ := (hS.1.infinite_compl).nonempty
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_algebraMap_eq (M := A) z.1
  obtain ⟨hOs, hkO, hsurj⟩ := rank_one_over_place k L A hk hL hA hLA O z hO
  let φ : k →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp ((algebraMap k A).codRestrict O.toSubring hkO)
  have hφ : ∀ (c : k) (h : algebraMap k A c ∈ O), IsLocalRing.residue O ⟨_, h⟩ = φ c := fun _ _ => rfl
  have hbij : Function.Bijective φ := ⟨φ.injective, fun b => by
    obtain ⟨c, h, hb⟩ := hsurj b
    exact ⟨c, (hφ c h).symm.trans hb⟩⟩
  let e := RingEquiv.ofBijective φ hbij
  letI : Algebra (IsLocalRing.ResidueField O) L := ((algebraMap k L).comp e.symm.toRingHom).toAlgebra
  have hcomp : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c := by
    intro c h
    rw [hφ c h]
    change algebraMap k L (e.symm (e c)) = _
    rw [e.symm_apply_apply]
  obtain ⟨G, hG, -⟩ := hK k A O hOs hkO hsurj L hcomp hL F hc hli hgen
  obtain ⟨R⟩ := hLim k L A F AA l ⟨hk, hL, hA, hLA, hc, hli, hgen⟩ hAA hAlg hl hl0 S z hS.1 hz O hO
    hcomp G hG io hio
  obtain ⟨-, -, -, hp⟩ := galois_towerGroup_isProL k L A l (insert z S) ⟨hk, hL, hA, hLA, hl, hl0⟩
  obtain ⟨s, hs⟩ := hFg k L A l S z ⟨hk, hFb, hL, hA, hLA, hl, hl0, hS⟩ hz
  exact ⟨proL_of_continuousMulEquiv l R.red hp, exists_dense_closure_of_continuousMulEquiv R.red s hs⟩

end G
end PadicSections
