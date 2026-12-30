import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.Statement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.CoefficientStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.MeasureStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Statement
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing

namespace Fixed

theorem holds_of_univ (hO : Spec.Omega) (hL : Spec.Lift) (hLoc : Spec.Local) (hT : Spec.TwistRep) {p : ℕ} [Fact p.Prime]
    (B : Base p) (star : Bool) (E : ImagQuad p) (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W]
    (x : W →+* Ultra ℂ_[p]) (K : LimitField p) (π : ℕ → Form) (S : Set (Place p)) (hKE : K ≤ E.E) (hS : IsLevel K S)
    (hU : ∀ ω : K.toSubgroup →ₜ* ℤ_[p]ˣ, (∀ g, ω g ^ 2 = 1) → UnrOut S ω →
      ∃ Θ : Iwasawa W (Cl K.toSubgroup S), B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) Θ ∧
        Associated Θ (xiTw W E K S ((Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom))) :
    Holds B star E W x K π S := by
  intro R _ _ _ _ χ hχ hsq
  obtain ⟨hex, huniq⟩ := hO B.odd (W := W) χ hχ hsq
  refine ⟨hex, fun ω hω2 hωχ => ?_⟩
  have hUω : UnrOut S ω := (huniq ω ω hω2 hωχ hω2 hωχ).1
  obtain ⟨Θ, hm, hass⟩ := hU ω hω2 hUω
  refine ⟨Θ, hm, hL χ ω hχ hω2 hUω hωχ, fun f hf => ?_⟩
  have := zpFinite hS
  have hone : ∀ c, f (of W c) - 1 ∈ maximalIdeal R := by
    intro c
    obtain ⟨g, rfl⟩ := toCl_surjective K.toSubgroup S c
    have h1 : ((ω g : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hω2 g, Units.val_one]
    have h2 : (algebraMap W R (algebraMap ℤ_[p] W (ω g))) ^ 2 = 1 := by rw [← map_pow, ← map_pow, h1, map_one, map_one]
    have key : f (of W (toCl _ S g)) - 1 =
        ((χ g : R) - algebraMap W R (algebraMap ℤ_[p] W (ω g))) * algebraMap W R (algebraMap ℤ_[p] W (ω g)) := by
      rw [← hf g]; linear_combination (1 - f (of W (toCl _ S g))) * h2
    rw [key]; exact Ideal.mul_mem_right _ _ (hωχ g)
  have : IsLocalHom f.toRingHom := hLoc hS f hone
  have e := (hT (W := W) ω hS hω2 hUω).selmerDetGenerator_localHom (IsBalanced.xi hKE hS) f.toRingHom
  have hmap : ((MatRep.ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W (Iwasawa W (Cl K.toSubgroup S))).toMonoidHom).comp
      ((Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom))).map f.toRingHom = MatRep.ofChar χ := by
    ext g i j
    simp only [MatRep.map_apply, MatRep.twist_apply, Matrix.map_apply, MatRep.ofChar_apply, Matrix.smul_apply, coe_universalChar]
    rw [← hf g]
    simp [mul_comm]
  rw [hmap] at e
  exact (hass.map f).trans e.symm

theorem holds (hO : Spec.Omega) (hL : Spec.Lift) (hLoc : Spec.Local) (hT : Spec.TwistRep) (hExt : Ext)
    (hMU : MeasUnique) (hME : MeasExists) (hDes : Descent) : FixedZ := by
  intro p _ B z hC star E hF W _ _ _ _ _ _ y hy hWr hint x K hfix hKE hmu π hπ hav S hS hfixS
  obtain ⟨W', _, _, _, _, _, x', j, hc, hjinj, hjloc, hjx, hjz⟩ := hExt y hy hWr hint
  refine holds_of_univ hO hL hLoc hT B star E W x K π S hKE hS fun ω hω2 hU => ?_
  obtain ⟨Θ', hm', hass'⟩ := hC star E hF W' x' hc.inj hc.lt hc.consts K hKE hmu π hπ hav S hS ω hω2 hU
  have htriv : Triv B K π := ⟨fun g hg => (hF.field g).1 (hKE hg), hπ, hav⟩
  obtain ⟨θ, hθ⟩ := hME (star := star) y hWr z htriv hfix hS hfixS hU
  refine ⟨θ, hθ, ?_⟩
  have := zpFinite hS
  have hmθ : B.IsMeas star π S x' (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) (mapCoeff _ j θ) := by
    intro U c
    rw [coeff_proj_mapCoeff, hjx]
    exact hθ U c
  have heq : Θ' = mapCoeff _ j θ := hMU z htriv hc.inj hS hU Θ' _ hm' hmθ
  have hρ := hT (W := W) ω hS hω2 hU
  have e := hρ.selmerDetGenerator_localHom (IsBalanced.xi hKE hS) (mapCoeff (Cl K.toSubgroup S) j)
  have hmap : ((MatRep.ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W (Iwasawa W (Cl K.toSubgroup S))).toMonoidHom).comp
      ((Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom))).map (mapCoeff (Cl K.toSubgroup S) j) =
      (MatRep.ofChar (universalChar W' K.toSubgroup S)).twist ((Units.map (algebraMap W' (Iwasawa W' (Cl K.toSubgroup S))).toMonoidHom).comp
      ((Units.map (algebraMap ℤ_[p] W').toMonoidHom).comp ω.toMonoidHom)) := by
    ext g i k
    simp only [MatRep.map_apply, MatRep.twist_apply, MatRep.ofChar_apply, coe_universalChar, Matrix.map_apply, Matrix.smul_apply]
    simp [mapCoeff_algebraMap, mapCoeff_of, hjz]
  rw [hmap] at e
  apply hDes j hjinj hjloc hS
  rw [← heq]
  exact hass'.trans e

end Fixed
end ArtinAllFieldsProofs.C
