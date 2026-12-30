import Gln.ArtinConjecture.GaloisFields.Families.Statements.LevelSets
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.F8B_lev
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)
open ArtinGalois.Fam
open ArtinGalois.Fam.F8B_lev

variable {B : Base} {D : Datum B}

def LocalLevelIdealImage (D : Datum B) (w : RamanujanSelberg.Pl D.K) : Set (lf w).K :=
  (fun x : 𝓞 D.F => baseToCompletion (D := D) w (x : D.F)) '' (D.nn : Set (𝓞 D.F))

theorem congruenceSet_eq (w : RamanujanSelberg.Pl D.K) : Ucg (D := D) w = PrincipalCongruenceSet₃ (x := lf w) D.N (LocalLevelIdealImage D w) := by
  ext k
  simp only [Ucg, PrincipalCongruenceSet₃, LocalLevelIdealImage, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i j => ?_⟩
    obtain ⟨x, hx, h⟩ := h3 i j
    exact ⟨_, ⟨x, hx, rfl⟩, h⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i j => ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := h3 i j
    exact ⟨x, hx, h⟩

def incl (D : Datum B) (x : 𝓞 D.F) : 𝓞 D.K :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom x

theorem valuation_toCompletion_eq (w : RamanujanSelberg.Pl D.K) (x : 𝓞 D.F) :
    Valued.v (baseToCompletion (D := D) w (x : D.F)) = w.valuation D.K (algebraMap (𝓞 D.K) D.K (incl D x)) := by
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  rfl

theorem valuation_toCompletion_le (w : RamanujanSelberg.Pl D.K) (x : 𝓞 D.F) : Valued.v (baseToCompletion (D := D) w (x : D.F)) ≤ 1 := by
  rw [valuation_toCompletion_eq]
  exact w.valuation_le_one _

theorem incl_ne (x : 𝓞 D.F) (hx : x ≠ 0) : algebraMap (𝓞 D.K) D.K (incl D x) ≠ 0 := by
  intro h
  apply hx
  have h1 : ((incl D x : 𝓞 D.K) : D.K) = 0 := h
  have h2 : (IntermediateField.inclusion D.hFK) (x : D.F) = 0 := h1
  have h3 : (x : D.F) = 0 := (IntermediateField.inclusion D.hFK).toRingHom.injective (by simpa using h2)
  exact_mod_cast h3

theorem levSet (w : RamanujanSelberg.Pl D.K) : LevSet (LocalLevelIdealImage D w) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
    refine ⟨_, ⟨x, hx, rfl⟩, fun h => ?_⟩
    have := valuation_toCompletion_eq (D := D) w x
    rw [show baseToCompletion (D := D) w (x : D.F) = 0 from h, map_zero] at this
    exact incl_ne x h0 ((Valuation.zero_iff _).1 this.symm)
  · rintro _ ⟨x, -, rfl⟩
    exact valuation_toCompletion_le w x

theorem ram_finite : {w : RamanujanSelberg.Pl D.K | ∀ x ∈ D.nn, Valued.v (baseToCompletion (D := D) w (x : D.F)) < 1}.Finite := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  refine (HeightOneSpectrum.Support.finite (𝓞 D.K) (algebraMap (𝓞 D.K) D.K (incl D x))⁻¹).subset fun w hw => ?_
  have h := hw x hx
  rw [valuation_toCompletion_eq] at h
  show 1 < w.valuation D.K _
  rw [map_inv₀]
  exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 (incl_ne x h0), h⟩

end ArtinGaloisProofs.F8B_lev
