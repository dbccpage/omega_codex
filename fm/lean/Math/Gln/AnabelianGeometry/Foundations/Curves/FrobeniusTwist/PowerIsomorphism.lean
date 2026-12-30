import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PropertiesFromParts

noncomputable section

open Classical

namespace PadicSections.G.TwistPowerIsomorphism

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UnderlyingPlaceValue PadicSections.G.PowerInjectiveTwist

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p i : ℕ} {C C₁ : Cv k Ω}
  {J : C.F →ₐ[Ω] C₁.F}

theorem J_inj (J : C.F →ₐ[Ω] C₁.F) : Function.Injective J := (J : C.F →+* C₁.F).injective

theorem root_ex (hT : IsFrobeniusTwistMap k p i C C₁ J) (y : C₁.F) : ∃ x, J x = y ^ p ^ i :=
  (AlgHom.mem_range J).1 ((hT.2 _).2 ⟨y, rfl⟩)

def rt (hT : IsFrobeniusTwistMap k p i C C₁ J) (y : C₁.F) : C.F := Classical.choose (root_ex hT y)

theorem map_powerPreimage_eq_pow (hT : IsFrobeniusTwistMap k p i C C₁ J) (y : C₁.F) : J (rt hT y) = y ^ p ^ i :=
  Classical.choose_spec (root_ex hT y)

variable [Fact p.Prime] [CharP C₁.F p]

def rtH (hT : IsFrobeniusTwistMap k p i C C₁ J) : C₁.F →+* C.F where
  toFun := rt hT
  map_one' := J_inj J (by rw [map_powerPreimage_eq_pow, one_pow, map_one])
  map_mul' x y := J_inj J (by rw [map_mul, map_powerPreimage_eq_pow, map_powerPreimage_eq_pow, map_powerPreimage_eq_pow, mul_pow])
  map_zero' := J_inj J (by
    rw [map_powerPreimage_eq_pow, map_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
  map_add' x y := J_inj J (by rw [map_add, map_powerPreimage_eq_pow, map_powerPreimage_eq_pow, map_powerPreimage_eq_pow, add_pow_char_pow])

def Φ (hT : IsFrobeniusTwistMap k p i C C₁ J) : C₁.F ≃+* C.F :=
  RingEquiv.ofBijective (rtH hT) ⟨fun x y h => ppow_inj p i (by
    rw [← map_powerPreimage_eq_pow hT x, ← map_powerPreimage_eq_pow hT y]; exact congrArg J h), fun x => by
    obtain ⟨y, hy⟩ := (hT.2 (J x)).1 ((AlgHom.mem_range J).2 ⟨x, rfl⟩)
    exact ⟨y, J_inj J (by show J (rt hT y) = J x; rw [map_powerPreimage_eq_pow, hy])⟩⟩

theorem Φ_spec (hT : IsFrobeniusTwistMap k p i C C₁ J) (y : C₁.F) : J (Φ hT y) = y ^ p ^ i := map_powerPreimage_eq_pow hT y

theorem Φ_J (hT : IsFrobeniusTwistMap k p i C C₁ J) (x : C.F) : Φ hT (J x) = x ^ p ^ i :=
  J_inj J (by rw [Φ_spec, map_pow])

theorem Φ_symm_pow (hT : IsFrobeniusTwistMap k p i C C₁ J) (x : C.F) : (Φ hT).symm (x ^ p ^ i) = J x := by
  rw [RingEquiv.symm_apply_eq, Φ_J]

theorem Φ_alg (hT : IsFrobeniusTwistMap k p i C C₁ J) (a : Ω) :
    Φ hT (algebraMap Ω C₁.F a) = algebraMap Ω C.F (a ^ p ^ i) :=
  J_inj J (by rw [Φ_spec, AlgHom.commutes, map_pow])

theorem Φ_lift (hT : IsFrobeniusTwistMap k p i C C₁ J) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ c ∈ k0 k k Ω, σ c = c)
    (y : C₁.F) : Φ hT ((C₁.lift σ).σ y) = (C.lift σ).σ (Φ hT y) :=
  J_inj J (by rw [Φ_spec, hT.1 σ hσ, Φ_spec, map_pow])

theorem mem_functionsOver_iff_powerIso_mem (hX : CurveMapOnPlacesParts.Fix) (hp : p.Prime) (hUm : IsUniversalDomain p k k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel)
    (hT : IsFrobeniusTwistMap k p i C C₁ J) (y : C₁.F) :
    y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) ↔ Φ hT y ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
  constructor
  · intro hy
    refine hX p k k Ω hp hUm C hC _ (fun σ hσ => ?_)
    rw [← Φ_lift hT σ hσ, lift_fix hC₁ σ hσ y hy]
  · intro hy
    refine hX p k k Ω hp hUm C₁ hC₁ y (fun σ hσ => (Φ hT).injective ?_)
    rw [Φ_lift hT σ hσ, lift_fix hC σ hσ _ hy]

end PadicSections.G.TwistPowerIsomorphism
