import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.KummerFormStatements

namespace PadicSections
namespace G

def CharKernelSeparatingElement : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A →
      ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N →
        ∀ χ : GeometricSpanWith p N x →* Multiplicative (ZMod r),
          (∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ∈ N → χ h = 1) →
          ∀ h0 : GeometricSpanWith p N x, χ h0 ≠ 1 →
            ∃ b : A, (∀ k : GeometricSpanWith p N x, χ k = 1 → (k : GaloisClosureAutGroup E A) b = b) ∧
              (h0 : GaloisClosureAutGroup E A) b ≠ b

section Help
variable {p : ℕ} {E A : Type} [Field E] [Field A] [Algebra E A]

theorem geometricSpanWith_le_geometricAutSubgroup (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) (hx : x ∈ GeometricAutSubgroup p E A) :
    GeometricSpanWith p N x ≤ GeometricAutSubgroup p E A :=
  (Subgroup.closure_le _).2 (Set.insert_subset hx (fun _ hg => (Subgroup.mem_inf.1 hg).2))

theorem primitiveRoot_pow_eq_of_natCast_eq {r : ℕ} {ζ : A} (hζ : IsPrimitiveRoot ζ r) {a b : ℕ}
    (h : (a : ZMod r) = b) : ζ ^ a = ζ ^ b := by
  have e := (ZMod.natCast_eq_natCast_iff' a b r).1 h
  rw [← Nat.div_add_mod a r, ← Nat.div_add_mod b r, pow_add, pow_add, pow_mul, pow_mul,
    hζ.pow_eq_one, one_pow, one_pow, e]

theorem isFrobeniusPeriodicConstant_of_isPrimitiveRoot (hp : p.Prime) (r : ℕ) (hr : r.Prime) (hrp : r ≠ p) {ζ : A}
    (hζ : IsPrimitiveRoot ζ r) : IsFrobeniusPeriodicConstant p A ζ := by
  have : Fact r.Prime := ⟨hr⟩
  refine ⟨r - 1, by have := hr.two_le; omega, ?_⟩
  have hp0 : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 hd)
  have h1 : ((p ^ (r - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
    rw [Nat.cast_pow, ZMod.pow_card_sub_one_eq_one hp0, Nat.cast_one]
  have := primitiveRoot_pow_eq_of_natCast_eq hζ h1
  rwa [pow_one] at this

end Help

end G
end PadicSections
