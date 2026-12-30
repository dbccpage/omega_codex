import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.Statements

namespace PadicSections
namespace G

section Vocab
variable (p : ℕ) {E A : Type} [Field E] [Field A] [Algebra E A]

def IsUnramifiedCharModPrimePow (r c : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A)
    (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) : Prop :=
  (∃ N' : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N' ∧ ∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ∈ N' → ψ h = 1) ∧
    ∀ h : GeometricSpanWith p N x, ∀ W : ValuationSubring A, W ≠ ⊤ → IsInertiaElement (h : GaloisClosureAutGroup E A) W → ψ h = 1

end Vocab

def UnramifiedCharLifting : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A →
      ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N →
        ∀ χ : GeometricSpanWith p N x →* Multiplicative (ZMod r), IsUnramifiedCharModPrime p r N x χ →
          ∀ c : ℕ, ∀ hc : 1 ≤ c, ∃ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)),
            IsUnramifiedCharModPrimePow p r c N x ψ ∧ ∀ h : GeometricSpanWith p N x,
              ZMod.castHom (dvd_pow_self r (Nat.one_le_iff_ne_zero.mp hc)) (ZMod r)
                (Multiplicative.toAdd (ψ h)) = Multiplicative.toAdd (χ h)

def UnramifiedCharValueBound : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ x y : GaloisClosureAutGroup E A,
      x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x →
        ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a →
          ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N → ∃ e : ℕ, ∀ c : ℕ,
            ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ →
              ψ ⟨x, geometricSpanWith_mem p N x⟩ ^ (r ^ e) = 1

theorem castHom_eq_zero_of_pow_smul_eq_zero (r e : ℕ) (hr : 0 < r) (t : ZMod (r ^ (e + 1)))
    (ht : (r ^ e : ℕ) • t = 0) :
    ZMod.castHom (dvd_pow_self r (Nat.succ_ne_zero e)) (ZMod r) t = 0 := by
  have : NeZero (r ^ (e + 1)) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hr)⟩
  rw [← ZMod.natCast_zmod_val t] at ht ⊢
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at ht
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  obtain ⟨k, hk⟩ := ht
  refine ⟨k, ?_⟩
  have h2 : r ^ e * t.val = r ^ e * (r * k) := by rw [hk, pow_succ, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hr e) h2

theorem powerRelationKilledByUnramified_of_lifting_of_bound (hL : UnramifiedCharLifting) (hB : UnramifiedCharValueBound) : PowerRelationKilledByUnramified := by
  intro p ka E A _ _ _ _ _ hS r hr hrp x y hx h1 hpr a ha hroot hrel N hN χ hχ
  obtain ⟨e, he⟩ := hB p ka E A hS r hr hrp x y hx h1 hpr a ha hroot hrel N hN
  obtain ⟨ψ, hψ, hred⟩ := hL p ka E A hS r hr.out hrp x hx N hN χ hχ (e + 1) (by omega)
  have hk := he (e + 1) ψ hψ
  have ht : (r ^ e : ℕ) • Multiplicative.toAdd (ψ ⟨x, geometricSpanWith_mem p N x⟩) = 0 := by
    rw [← toAdd_pow, hk, toAdd_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_one, ← hred]
  exact castHom_eq_zero_of_pow_smul_eq_zero r e hr.out.pos _ ht

end G
end PadicSections
