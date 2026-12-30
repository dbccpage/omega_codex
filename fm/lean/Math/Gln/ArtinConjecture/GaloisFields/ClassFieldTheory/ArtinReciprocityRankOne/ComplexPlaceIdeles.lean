import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.NormAndCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace.Completion
namespace ArtinGaloisProofs.ArtinMapComparison
open ArtinGalois.Fam.F8B_hk2 (IsUnitaryHeckeCharacter₆ Cen uF uC)

section
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

theorem phi_eq (z : (RamanujanSelberg.Ad K)ˣ) : ArtinGaloisProofs.HeckeCharacterExtension₂.Φ z = ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom K z :=
  Prod.ext (Prod.ext (funext fun _ => Units.ext rfl) (funext fun _ => Units.ext rfl)) (Units.ext rfl)

theorem ideleDecomposition_finitePlaceUnit (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) : ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (uF v x) = WeilDeligneTheory.F.atI v x := by
  rw [phi_eq]; exact ArtinGaloisProofs.b1_b91.adeleUnitsToIdeleHom_uF v x

theorem coe_complexPlaceUnit (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ) :
    ((uC w hw z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) =
      1 + ((Pi.single w ((ringEquivComplexOfIsComplex hw).symm ((z : ℂ) - 1)) : InfiniteAdeleRing K), 0) := by
  rw [ArtinGalois.Fam.F8B_hk2.uC, RamanujanSelberg.infinitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
  rfl

theorem ideleDecomposition_complexPlaceUnit [IsTotallyComplex K] (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ) :
    ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (uC w hw z) = ((1, Pi.mulSingle ⟨w, hw⟩ z), 1) := by
  rw [phi_eq]
  refine Prod.ext (Prod.ext (funext fun r => ?_) (funext fun r => Units.ext ?_)) (Units.ext ?_)
  · exact absurd r.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · show (ringEquivComplexOfIsComplex r.2) (RamanujanSelberg.evI r.1 ((uC w hw z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)) = _
    rw [coe_complexPlaceUnit]
    show (ringEquivComplexOfIsComplex r.2) ((1 : (r.1).Completion) +
      Pi.single (M := fun v : InfinitePlace K => v.Completion) w
        ((ringEquivComplexOfIsComplex hw).symm ((z : ℂ) - 1)) r.1) = ((Pi.mulSingle (M := fun _ : AutomorphicRepresentationsGL.CP K => ℂˣ) ⟨w, hw⟩ z r : ℂˣ) : ℂ)
    by_cases h : r = ⟨w, hw⟩
    · subst h
      rw [Pi.single_eq_same, map_add, map_one, RingEquiv.apply_symm_apply, Pi.mulSingle_eq_same]
      ring
    · have h' : r.1 ≠ w := fun e => h (Subtype.ext e)
      rw [Pi.single_eq_of_ne h', add_zero, map_one, Pi.mulSingle_eq_of_ne h]
      rfl
  · show ((uC w hw z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = 1
    rw [coe_complexPlaceUnit]
    exact add_zero 1
end
end ArtinGaloisProofs.ArtinMapComparison
