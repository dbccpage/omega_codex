import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NebentypusCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedLevelAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

section
variable {B : Base} {D : Datum B}

theorem twIsAct_of {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ)
    (hp : ∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt) (ha1 : act 1 = 1) (ham : ∀ u v, act (u * v) = act u * act v)
    (he1 : ε 1 = 1) (hem : ∀ u v, ε (u * v) = ε u * ε v) : TwIsAct Lt A act ε := by
  have key : ∀ u, twAct Lt A act ε u =
      (ε u : A) • LinearMap.baseChange A (((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict (hp u)) := fun u => by
    unfold twAct; rw [dif_pos (hp u)]
  refine ⟨hp, ?_, ?_⟩
  · have hid : ((WeylModulePadicRepresentation W (act 1)).restrictScalars O).restrict (hp 1) = LinearMap.id :=
      LinearMap.ext fun x => Subtype.ext (by simp [ha1])
    rw [key, hid, LinearMap.baseChange_id, he1]
    simp only [Units.val_one, one_smul]
    rfl
  · intro u v
    have hm : ((WeylModulePadicRepresentation W (act (u * v))).restrictScalars O).restrict (hp (u * v)) =
        (((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict (hp u)).comp
          (((WeylModulePadicRepresentation W (act v)).restrictScalars O).restrict (hp v)) :=
      LinearMap.ext fun x => Subtype.ext (by
        show WeylModulePadicRepresentation W (act (u * v)) (x : AmbientWeightTensorSpace W) = WeylModulePadicRepresentation W (act u) (WeylModulePadicRepresentation W (act v) x)
        rw [ham, map_mul]; rfl)
    rw [key, key, key, hm, LinearMap.baseChange_comp, hem, Units.val_mul]
    ext t
    simp [Module.End.mul_apply, mul_smul]
    exact smul_comm _ _ _

theorem isIntegralAboveP_of_levelSubgroup (h6 : LevelSubgroupOpenCompactAllBases) {n cc : ℕ} (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) : IsIntegralAboveP (pPart D u) := by
  have hu' : u ∈ LevelSubgroupConditions D n cc := by
    rw [← (h6 B D n cc hcc).1]; exact hu
  intro w
  obtain ⟨hS, hP, hR, hO⟩ := hu' w.1
  show atW D w.1 u ∈ IntegralGeneralLinear₃ D w.1
  by_cases a : D.LiesAbovePlaceSet₂ D.P w.1
  · exact (hP a).1
  by_cases b : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w.1
  · exact (hR b).1
  by_cases s : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w.1
  · exact ⟨(hS s).1, (hS s).2.1⟩
  apply hO
  rintro ⟨v, hv, hov⟩
  rcases hv with (hv | hv) | hv
  · by_cases hvP : v ∈ D.P
    · exact a ⟨v, hvP, hov⟩
    · exact s ⟨v, ⟨hv, hvP⟩, hov⟩
  · exact a ⟨v, hv, hov⟩
  · exact b ⟨v, hv, hov⟩
end

end ArtinGaloisProofs.TwistedLevelAction

namespace ArtinGalois.Fam
open ArtinGaloisProofs.TwistedLevelAction

theorem levelActionOfNebentypusHom_holds : LevelActionOfNebentypusHom := by
  intro h h3 h6 B D c W0 n 𝔞 h𝔞
  obtain ⟨c0, hc0⟩ := h B D c n 𝔞 h𝔞
  refine ⟨max c0 1, fun cc hcc => ?_⟩
  obtain ⟨h1, hm⟩ := hc0 cc (le_of_max_le_left hcc)
  have hcc1 : 1 ≤ cc := le_of_max_le_right hcc
  apply twIsAct_of
  · intro u x hx
    exact h3 B D c W0 _ (isIntegralAboveP_of_levelSubgroup h6 hcc1 u.2) x hx
  · funext w; simp [pPart]
  · intro u v; funext w; simp [pPart]
  · simpa using h1
  · intro u v; exact hm u.1 u.2 v.1 v.2

end ArtinGalois.Fam
