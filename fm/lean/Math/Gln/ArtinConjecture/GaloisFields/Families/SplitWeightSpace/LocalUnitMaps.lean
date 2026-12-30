import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.ActionOnPlaces02
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DegreeOneLocalUnits
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

section loc
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl K'}

def lI (e : LocalCorrespondence.Ext (lf v) (lf w)) (hv : ∀ y, Valued.v (e.f y) = Valued.v y) :
    v.adicCompletionIntegers K →+* w.adicCompletionIntegers K' :=
  (e.f.comp (v.adicCompletionIntegers K).subtype).codRestrict _ fun y => by
    show Valued.v (e.f (y : v.adicCompletion K)) ≤ 1
    rw [hv]; exact y.2

def localUnitsMap₂ (e : LocalCorrespondence.Ext (lf v) (lf w)) (hv : ∀ y, Valued.v (e.f y) = Valued.v y) :
    (v.adicCompletionIntegers K)ˣ →* (w.adicCompletionIntegers K')ˣ :=
  Units.map (lI e hv).toMonoidHom

variable (e : LocalCorrespondence.Ext (lf v) (lf w)) (hv : ∀ y, Valued.v (e.f y) = Valued.v y)

theorem localUnitMap_coe_coe (a : (v.adicCompletionIntegers K)ˣ) :
    (((localUnitsMap₂ e hv a : (w.adicCompletionIntegers K')ˣ) : w.adicCompletionIntegers K') : w.adicCompletion K') =
      e.f ((a : v.adicCompletionIntegers K) : v.adicCompletion K) := rfl

theorem continuous_lU : Continuous (localUnitsMap₂ e hv) :=
  Continuous.units_map _ ((e.cont.comp continuous_subtype_val).subtype_mk _)

theorem injective_lU : Function.Injective (localUnitsMap₂ e hv) := fun a b h => by
  have := congrArg (fun u : (w.adicCompletionIntegers K')ˣ => ((u : w.adicCompletionIntegers K') : w.adicCompletion K')) h
  simp only [localUnitMap_coe_coe] at this
  exact Units.ext (Subtype.ext (e.f.injective this))

theorem surjective_lU_of_deg_eq_one (hd : e.deg = 1) : Function.Surjective (localUnitsMap₂ e hv) := fun u => by
  have hn : ∀ z, e.f (e.nm z) = z := ArtinGaloisProofs.F8f_blk.embedding_localNorm_of_deg_one e hd
  have hm : ∀ z : w.adicCompletionIntegers K', e.nm (z : w.adicCompletion K') ∈ v.adicCompletionIntegers K :=
    fun z => by
      show Valued.v (e.nm (z : w.adicCompletion K')) ≤ 1
      rw [← hv, hn]; exact z.2
  have h1 : ((u : w.adicCompletionIntegers K') : w.adicCompletion K') *
      ((↑u⁻¹ : w.adicCompletionIntegers K') : w.adicCompletion K') = 1 := by
    rw [← MulMemClass.coe_mul, u.mul_inv]; rfl
  have h2 : ((↑u⁻¹ : w.adicCompletionIntegers K') : w.adicCompletion K') *
      ((u : w.adicCompletionIntegers K') : w.adicCompletion K') = 1 := by
    rw [mul_comm]; exact h1
  refine ⟨⟨⟨_, hm u⟩, ⟨_, hm ↑u⁻¹⟩, ?_, ?_⟩, ?_⟩
  · apply Subtype.ext; apply e.f.injective
    show e.f (e.nm _ * e.nm _) = e.f 1
    rw [map_mul, hn, hn, map_one, h1]
  · apply Subtype.ext; apply e.f.injective
    show e.f (e.nm _ * e.nm _) = e.f 1
    rw [map_mul, hn, hn, map_one, h2]
  · apply Units.ext; apply Subtype.ext
    show e.f (e.nm _) = _
    rw [hn]

end loc

theorem place_below_unique {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') {w : RamanujanSelberg.Pl F'} {v1 v2 : RamanujanSelberg.Pl F}
    (h1 : PlaceLiesAbove w v1) (h2 : PlaceLiesAbove w v2) : v1 = v2 := by
  obtain ⟨P, hP, hw, hv1⟩ := h1
  exact HeightOneSpectrum.ext (hv1.symm.trans (ArtinGaloisProofs.F13_zero.under_eq_of_over h h2 P hP hw))

theorem ex_above {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') (v : RamanujanSelberg.Pl F) :
    ∃ w : RamanujanSelberg.Pl F', PlaceLiesAbove w v := by
  obtain ⟨P, hP, hv⟩ := ArtinGaloisProofs.F13_zero.lies_ex v
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le h v P hP hv
  exact ⟨w, P, hP, hw, hv⟩

end ArtinGaloisProofs.DegreeOneLocalUnits
