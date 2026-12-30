import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.RestrictionSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Topology

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {M : ℕ+} {ζ R : Ω}

open Classical in
def kcG (M : ℕ+) (ζ R w : Ω) : ZMod M := if h : ∃ i : ZMod M, w = ζ ^ i.val * R then h.choose else 0

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
def kummerCharacterOfRoot₂ (M : ℕ+) (ζ R : Ω) (γ : Ω ≃ₐ[RatFunc K] Ω) : ZMod M := kcG M ζ R (γ R)

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem kummerCharacterOfRoot_spec (hζ : IsPrimitiveRoot ζ (M : ℕ)) (hR : R ≠ 0)
    (hf : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, γ (R ^ (M : ℕ)) = R ^ (M : ℕ)) (γ : Ω ≃ₐ[RatFunc K] Ω) :
    γ R = ζ ^ (kummerCharacterOfRoot₂ M ζ R γ).val * R := by
  have hex : ∃ i : ZMod M, γ R = ζ ^ i.val * R := by
    have h1 : (γ R / R) ^ (M : ℕ) = 1 := by rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero _ hR)]
    obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
    refine ⟨(i : ZMod M), ?_⟩
    rw [ZMod.val_cast_of_lt hi, e, div_mul_cancel₀ _ hR]
  unfold kummerCharacterOfRoot₂ kcG
  rw [dif_pos hex]
  exact hex.choose_spec

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem kummerCharacterOfRoot_eq_of_apply_eq (hζ : IsPrimitiveRoot ζ (M : ℕ)) (hR : R ≠ 0)
    (hf : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, γ (R ^ (M : ℕ)) = R ^ (M : ℕ)) {γ : Ω ≃ₐ[RatFunc K] Ω} {j : ℕ}
    (h : γ R = ζ ^ j * R) : kummerCharacterOfRoot₂ M ζ R γ = (j : ZMod M) := by
  have h1 := (kummerCharacterOfRoot_spec hζ hR hf γ).symm.trans h
  have h2 : ζ ^ (kummerCharacterOfRoot₂ M ζ R γ).val = ζ ^ j := mul_right_cancel₀ hR h1
  have e : ζ ^ j = ζ ^ (j % (M : ℕ)) := by
    conv_lhs => rw [← Nat.mod_add_div j M]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have h3 := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ M.pos) (h2.trans e)
  rw [← ZMod.natCast_zmod_val (kummerCharacterOfRoot₂ M ζ R γ), h3, ZMod.natCast_mod]

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem kummerCharacterOfRoot_mul (hζ : IsPrimitiveRoot ζ (M : ℕ)) (hR : R ≠ 0)
    (hf : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, γ (R ^ (M : ℕ)) = R ^ (M : ℕ)) {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : γ ζ = ζ)
    (δ : Ω ≃ₐ[RatFunc K] Ω) : kummerCharacterOfRoot₂ M ζ R (γ * δ) = kummerCharacterOfRoot₂ M ζ R γ + kummerCharacterOfRoot₂ M ζ R δ := by
  have h : (γ * δ) R = ζ ^ ((kummerCharacterOfRoot₂ M ζ R γ).val + (kummerCharacterOfRoot₂ M ζ R δ).val) * R := by
    rw [AlgEquiv.mul_apply, kummerCharacterOfRoot_spec hζ hR hf δ, map_mul, map_pow, hγ, kummerCharacterOfRoot_spec hζ hR hf γ, pow_add]; ring
  rw [kummerCharacterOfRoot_eq_of_apply_eq hζ hR hf h, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem isLocallyConstant_kummerCharacterOfRoot : IsLocallyConstant (kummerCharacterOfRoot₂ (K := K) (Ω := Ω) M ζ R) :=
  (ge_ev_lc R).comp (kcG M ζ R)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
