import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.Statement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Statement
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C.Spec
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing

theorem holds (hO : Omega) (hL : Lift) (hLoc : Local) (hT : TwistRep) : ArtinAllFieldsProofs.C.Spec := by
  intro p _ B hC star E hF W _ _ _ _ x hx K hKE hmu π hπ hav S hS R _ _ _ _ χ hχ hsq
  obtain ⟨hex, huniq⟩ := hO B.odd (W := W) χ hχ hsq
  refine ⟨hex, fun ω hω2 hωχ => ?_⟩
  have hU : UnrOut S ω := (huniq ω ω hω2 hωχ hω2 hωχ).1
  obtain ⟨Θ, hm, hass⟩ := hC star E hF W x hx.inj hx.lt hx.consts K hKE hmu π hπ hav S hS ω hω2 hU
  refine ⟨Θ, hm, hL χ ω hχ hω2 hU hωχ, fun f hf => ?_⟩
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
  have e := (hT (W := W) ω hS hω2 hU).selmerDetGenerator_localHom (IsBalanced.xi hKE hS) f.toRingHom
  have hmap : ((MatRep.ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W (Iwasawa W (Cl K.toSubgroup S))).toMonoidHom).comp
      ((Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom))).map f.toRingHom = MatRep.ofChar χ := by
    ext g i j
    simp only [MatRep.map_apply, MatRep.twist_apply, Matrix.map_apply, MatRep.ofChar_apply, Matrix.smul_apply, coe_universalChar]
    rw [← hf g]
    simp [mul_comm]
  rw [hmap] at e
  exact (hass.map f).trans e.symm

end ArtinAllFieldsProofs.C.Spec
