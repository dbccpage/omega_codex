import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.GenericInjectivity

noncomputable section

open Classical

namespace PadicSections.G.RestrictionUnderPush

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def actionRestriction (𝒯 : T2 K k) (Z : IntermediateField k 𝒯.T) (g : 𝒯.Pg) (hm : ∀ z ∈ Z, 𝒯.ρ g z ∈ Z)
    (hk : ∀ c : k, 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c) : Z →ₐ[k] Z where
  toFun z := ⟨𝒯.ρ g z.1, hm _ z.2⟩
  map_one' := Subtype.ext (map_one (𝒯.ρ g))
  map_mul' x y := Subtype.ext (map_mul (𝒯.ρ g) x.1 y.1)
  map_zero' := Subtype.ext (map_zero (𝒯.ρ g))
  map_add' x y := Subtype.ext (map_add (𝒯.ρ g) x.1 y.1)
  commutes' c := Subtype.ext (hk c)

def twistedActionRestriction (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T) (g : 𝒯.Pg)
    (hm : ∀ z ∈ Z, 𝒯.ρ g z ∈ Z)
    (hk : ∀ c : k, 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c) : subfieldInTwist 𝒯 p Z →ₐ[k] subfieldInTwist 𝒯 p Z where
  toFun z := ⟨𝒯.ρ g z.1, hm _ z.2⟩
  map_one' := Subtype.ext (map_one (𝒯.ρ g))
  map_mul' x y := Subtype.ext (map_mul (𝒯.ρ g) x.1 y.1)
  map_zero' := Subtype.ext (map_zero (𝒯.ρ g))
  map_add' x y := Subtype.ext (map_add (𝒯.ρ g) x.1 y.1)
  commutes' c := Subtype.ext (hk (frobenius k p c))

theorem twistedActionRestriction_val (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T)
    (g : 𝒯.Pg) (hm : ∀ z ∈ Z, 𝒯.ρ g z ∈ Z)
    (hk : ∀ c : k, 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c) (z : subfieldInTwist 𝒯 p Z) :
    ((twistedActionRestriction 𝒯 p Z g hm hk z).1 : 𝒯.T) = 𝒯.ρ g (z.1 : 𝒯.T) := rfl

theorem aZ_comp_resO_eq_resZ_comp_aZ (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T)
    (g : 𝒯.Pg) (hm : ∀ z ∈ Z, 𝒯.ρ g z ∈ Z)
    (hk : ∀ c : k, 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c) :
    (aZ 𝒯 p Z).comp (actionRestriction 𝒯 Z g hm hk) = (twistedActionRestriction 𝒯 p Z g hm hk).comp (aZ 𝒯 p Z) := by
  ext z
  change (𝒯.ρ g z.1) ^ p = 𝒯.ρ g ((z.1 : 𝒯.T) ^ p)
  rw [map_pow]

theorem twistedActionRestriction_bijective (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] (Z : IntermediateField k 𝒯.T)
    (g : 𝒯.Pg) (hm : ∀ z ∈ Z, 𝒯.ρ g z ∈ Z) (hm' : ∀ z ∈ Z, 𝒯.ρ g⁻¹ z ∈ Z)
    (hk : ∀ c : k, 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c) :
    Function.Bijective (twistedActionRestriction 𝒯 p Z g hm hk) := by
  refine ⟨(twistedActionRestriction 𝒯 p Z g hm hk).toRingHom.injective, fun w => ⟨⟨𝒯.ρ g⁻¹ w.1, hm' _ w.2⟩, ?_⟩⟩
  apply Subtype.ext
  have h := map_mul 𝒯.ρ g g⁻¹
  rw [mul_inv_cancel, map_one] at h
  exact (congrArg (fun e : RingAut 𝒯.T => e (w.1 : 𝒯.T)) h).symm

theorem und_push_eq_push_und (hMp0 : FunctionFieldMapProperties) (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel) (J : C.F →ₐ[Ω] C₁.F)
    (hJ : CommutesWithGaloisLifts k C C₁ J) (γ : C.F ≃ₐ[Ω] C.F) (γ₁ : C₁.F ≃ₐ[Ω] C₁.F) (hc : ∀ f, γ₁ (J f) = J (γ f))
    (W : C₁.CurvePlace₂) : und J (B.HPlace.push (ka γ₁) W) = B.HPlace.push (ka γ) (und J W) := by
  obtain ⟨-, hund, -⟩ := hMp0 p k k Ω hp hU C C₁ hC hC₁ J hJ
  apply Subtype.ext
  rw [hund]
  change (W.1.comap γ₁.symm.toRingEquiv.toRingHom).comap (J : C.F →+* C₁.F) =
    (und J W).1.comap γ.symm.toRingEquiv.toRingHom
  rw [hund, ValuationSubring.comap_comap, ValuationSubring.comap_comap]
  congr 1
  ext f
  change γ₁.symm (J f) = J (γ.symm f)
  rw [AlgEquiv.symm_apply_eq, hc, AlgEquiv.apply_symm_apply]

end PadicSections.G.RestrictionUnderPush
