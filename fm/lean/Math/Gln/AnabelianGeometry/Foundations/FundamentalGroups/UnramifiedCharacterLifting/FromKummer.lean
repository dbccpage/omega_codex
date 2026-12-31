import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedCharacterLifting.UnramifiedCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedCharacterLifting.DivisorDivisibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedCharacterLifting.KummerCharacterReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspFibres
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramified_char_lifting_of_kummer (hK : TowerKummerTheory) : UnramifiedCharLifting₂ := by
  intro k L A _ _ _ _ _ l S hb hCI H hH c ch hch hur
  have := hb.1
  have hl : l.Prime := hb.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hb.2.2.2.2.2
  have hA : Algebra.IsAlgebraic L A := hb.2.2.2.1
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hl hl0
  letI := layerConstantAlgebra H
  have : IsScalarTower k L (towerLayerField H) := IsScalarTower.of_algebraMap_eq' rfl
  have := towerLayerField_finiteDimensional H hH
  have hFH : IsFunField k (towerLayerField H) := isFunField_of_finiteDimensional₅ (F := L) hb.2.1
  have hex := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  have hK1 := hK k L A l S hb z hz H hH 1
  have hKc := hK k L A l S hb z hz H hH (c + 1)
  have : NeZero l := ⟨hl.ne_zero⟩
  have hdvd : l ^ 1 ∣ l := by rw [pow_one]
  let ch1 : H →* Multiplicative (ZMod (l ^ 1)) :=
    (ZMod.castHom hdvd (ZMod (l ^ 1))).toAddMonoidHom.toMultiplicative.comp ch
  have hcharKerLe : ∀ g, ch g = 1 → ch1 g = 1 := fun g hg => by
    simp only [ch1, MonoidHom.coe_comp, Function.comp_apply, hg, map_one]
  have hval1 : ∀ g, (Multiplicative.toAdd (ch1 g)).val = (Multiplicative.toAdd (ch g)).val :=
    fun g => ZMod.val_cast_eq_val_of_lt (by rw [pow_one]; exact ZMod.val_lt _)
  have hch1 : IsOpen (ch1.ker : Set H) :=
    Subgroup.isOpen_mono (fun g hg => hcharKerLe g hg) hch
  have hur1 : IsUnramifiedTowerCharacter H ch1 := fun W g hg => hcharKerLe g (hur W g hg)
  obtain ⟨f, hf, hrel⟩ := hK1.2.1 ch1 hch1
  obtain ⟨D, hD, -⟩ := id hf
  have hdv : ∀ V, (l : ℤ) ∣ D V := by
    intro V
    obtain ⟨W, hW⟩ := ptCuspB_surj H V
    obtain ⟨si, hsi⟩ := (canonical_inertia_generators k L A l S hb z hz W).1.exists
    have h1 := hK1.2.2.2.2.2 f hf ch1 hrel W si hsi V hW
    rw [sdEval_placeElement_eq_zero_of_unramified z H hH ch1 hur1 W si hsi, ordAt_eq_of_isDivOf hex hD V] at h1
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (D V) (l ^ 1)).1 h1.symm
    simpa using h2
  obtain ⟨u, D', hD', hdv'⟩ := exists_isDivOf_mul_pow_dvd hCI hFH hl hl0 c f D hD hdv
  have hf' : f * u ^ l ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ (c + 1)) :=
    ⟨D', hD', fun V _ => hdv' V⟩
  obtain ⟨ch', hch', hrel'⟩ := hKc.2.2.2.1 _ hf'
  refine ⟨ch', hch', ?_, ?_⟩
  · refine unramified_of_sdEval_placeElement_eq_zero hb z hz H hH ch' hch' (fun W si hsi => ?_)
    rw [hKc.2.2.2.2.2 _ hf' ch' hrel' W si hsi (towerPlaceRestrictLayer hA H W) rfl,
      ordAt_eq_of_isDivOf hex hD']
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hdv' _)
  · intro g
    have : NeZero (l ^ (c + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
    obtain ⟨y', hy'⟩ := hKc.1 _ hf'
    have hmod := kummerCharacter_val_modEq hz hl H c f u ch1 ch' hrel hrel' y' hy' g
    rw [hval1 g] at hmod
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_zmod_val (Multiplicative.toAdd (ch g))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod

end G
end PadicSections

end
