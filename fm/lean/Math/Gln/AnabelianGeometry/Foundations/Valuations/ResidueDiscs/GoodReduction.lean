import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValuationReduction
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseDatumFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.GenericPlaceUnique
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

theorem constantReductionExists_holds : ConstantReductionExists := by
  intro hC k K _ _ _ _ hK Q s hs l c hl hc hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE T v hTadd hv O V hOV t ht
  classical
  have hB : IsBaseChangeFunctionField k K Om F := hSet.1
  have hk : IsAlgClosed k := hB.1
  have hA : IsAlgClosed Om := hB.2.2.1
  have hAlg := hB.2.2.2.1
  obtain ⟨hS, hkO, hsurj⟩ := rank_one_over_place k K Om hk hK hA hAlg O V hOV
  let e : k →+* IsLocalRing.ResidueField O :=
    { toFun := fun c => IsLocalRing.residue O ⟨algebraMap k Om c, hkO c⟩
      map_one' := by rw [← map_one (IsLocalRing.residue O)]; congr 1; ext; simp
      map_mul' := fun a b => by rw [← map_mul]; congr 1; ext; simp
      map_zero' := by rw [← map_zero (IsLocalRing.residue O)]; congr 1; ext; simp
      map_add' := fun a b => by rw [← map_add]; congr 1; ext; simp }
  have he : Function.Surjective e := fun b => by
    obtain ⟨c, h, hc⟩ := hsurj b; exact ⟨c, hc⟩
  let eq := RingEquiv.ofBijective e ⟨e.injective, he⟩
  let inst : Algebra (IsLocalRing.ResidueField O) K :=
    ((algebraMap k K).comp eq.symm.toRingHom).toAlgebra
  have hcompat : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) K (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k K c := by
    intro c h
    show algebraMap k K (eq.symm (IsLocalRing.residue O ⟨_, h⟩)) = _
    have h1 : IsLocalRing.residue O ⟨_, h⟩ = eq c := rfl
    rw [h1, RingEquiv.symm_apply_apply]
  have hC3 : ConstantReductionRankOne := constantCurve_goodReduction_of_genus_invariant genusInvariantUnderConstantExtension_main F0_holds.1 F0_holds.2.1
  obtain ⟨G, hGL, -, hbas, hxi, hRed⟩ := hC3 k Om O hS hkO hsurj K hcompat hK F hB.2.2.2.2.1
    hB.2.2.2.2.2.1 hB.2.2.2.2.2.2
  have hBase : BaseReductionDatum :=
    base_reduction_datum_of_funField hC3 F0_holds.1 F0_holds.2.2.1 (funFieldPlacesUnique_of_genericPlaceUnique generic_place_unique)
  obtain ⟨R, hRG⟩ := hBase k K Om F hB ∅ V Set.finite_empty (Set.notMem_empty V) O hOV
    hcompat G hGL
  subst hRG
  let τ : HPlace k K → HPlace (IsLocalRing.ResidueField O) K := fun W =>
    ⟨W.1, fun b => by show algebraMap k K (eq.symm b) ∈ W.1; exact W.2.1 _, W.2.2⟩
  let R' : GoodReductionWithPlaces Om O F K ∅ :=
    { Gr := R.Gr, nd := R.nd, h := R.h, hd := R.hd, hp := R.hp, fin := Set.finite_empty,
      inj := fun P hP => absurd hP (Set.notMem_empty P) }
  exact ⟨inst, R', τ V, τ P0, hS, ⟨hcompat, hGL, hbas, hxi, hRed⟩, rfl, rfl⟩

end FrobeniusTraceConstantExtension
end G
end PadicSections
