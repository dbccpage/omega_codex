import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.ContinuousCharacters

noncomputable section

namespace PadicSections
namespace G

theorem hilbert90_exists_root_kummerCharacter_eq {L A : Type} [Field L] [Field A] [Algebra L A] (hA : IsAlgClosed A)
    (halg : Algebra.IsAlgebraic L A) {n : ℕ} (hn : 0 < n) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod n)) (hχ : Continuous χ) :
    ∃ y : A, y ≠ 0 ∧ (∃ f : L, algebraMap L A f = y ^ n) ∧
      ∀ σ : A ≃ₐ[L] A, σ y = algebraMap L A ζ ^ (Multiplicative.toAdd (χ σ)).val * y := by
  have : NeZero n := ⟨hn.ne'⟩
  have : IsAlgClosure L A := ⟨hA, halg⟩
  have : Normal L A := IsAlgClosure.normal L A
  obtain ⟨M, hMf, hMg, hM⟩ := exists_finite_galois_trivializing_continuous_character hA halg χ hχ
  have hag : ∀ σ τ : A ≃ₐ[L] A, (∀ x ∈ M, σ x = τ x) → χ σ = χ τ := by
    intro σ τ h
    have h1 : χ (τ⁻¹ * σ) = 1 := hM _ (fun x hx => by
      change τ.symm (σ x) = x
      rw [h x hx]; exact τ.symm_apply_apply x)
    rw [map_mul, map_inv] at h1
    exact (inv_mul_eq_one.mp h1).symm
  have hval : ∀ a b : ZMod n, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) n]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hz0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hlift : ∀ (g : M ≃ₐ[L] M) (x : M), (g.liftNormal A) (algebraMap M A x) = algebraMap M A (g x) :=
    fun g x => AlgEquiv.liftNormal_commutes g A x
  let ex : (M ≃ₐ[L] M) → ℕ := fun g => (Multiplicative.toAdd (χ (g.liftNormal A))).val
  let F : (M ≃ₐ[L] M) → Mˣ := fun g =>
    Units.mk0 (algebraMap L M (ζ ^ ex g)) (by
      rw [Ne, map_eq_zero_iff _ (algebraMap L M).injective]; exact pow_ne_zero _ hz0)
  have hexmul : ∀ g h : M ≃ₐ[L] M, ζ ^ ex (g * h) = ζ ^ ex g * ζ ^ ex h := by
    intro g h
    have e1 : χ ((g * h).liftNormal A) = χ (g.liftNormal A * h.liftNormal A) := by
      apply hag
      intro x hx
      have hx' : x = algebraMap M A ⟨x, hx⟩ := rfl
      rw [hx', AlgEquiv.mul_apply, hlift, hlift, hlift, AlgEquiv.mul_apply]
    simp only [ex, e1, map_mul, toAdd_mul, hval]
  have hF : groupCohomology.IsMulCocycle₁ F := by
    intro g h
    apply Units.ext
    have hs : ∀ u : Mˣ, ((g • u : Mˣ) : M) = g (u : M) := fun u => rfl
    rw [Units.val_mul, hs]
    simp only [F, Units.val_mk0, AlgEquiv.commutes, hexmul, map_mul]
    ring
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units F hF
  have hβg : ∀ g : M ≃ₐ[L] M, g (β : M) = algebraMap L M (ζ ^ ex g) * (β : M) := by
    intro g
    have h1 := hβ g
    rw [div_eq_iff_eq_mul] at h1
    have h2 := congrArg Units.val h1
    simpa [F, Units.coe_smul, AlgEquiv.smul_def] using h2
  refine ⟨algebraMap M A β, ?_, ?_, ?_⟩
  · rw [Ne, map_eq_zero_iff _ (algebraMap M A).injective]; exact β.ne_zero
  · have hfix : ∀ g : M ≃ₐ[L] M, g ((β : M) ^ n) = (β : M) ^ n := by
      intro g
      rw [map_pow, hβg, mul_pow, ← map_pow, ← pow_mul, mul_comm (ex g) n, pow_mul,
        hζ.pow_eq_one, one_pow, map_one, one_mul]
    have hb : (β : M) ^ n ∈ (⊥ : IntermediateField L M) := (IsGalois.mem_bot_iff_fixed _).2 hfix
    obtain ⟨f, hf⟩ := IntermediateField.mem_bot.1 hb
    refine ⟨f, ?_⟩
    rw [IsScalarTower.algebraMap_apply L M A, hf, map_pow]
  · intro σ
    set g := σ.restrictNormal M
    have e1 : χ (g.liftNormal A) = χ σ := by
      apply hag
      intro x hx
      have hx' : x = algebraMap M A ⟨x, hx⟩ := rfl
      rw [hx', hlift, AlgEquiv.restrictNormal_commutes]
    rw [← AlgEquiv.restrictNormal_commutes σ M, hβg, map_mul, ← IsScalarTower.algebraMap_apply,
      map_pow]
    simp only [ex, e1, g]

end G
end PadicSections

end
