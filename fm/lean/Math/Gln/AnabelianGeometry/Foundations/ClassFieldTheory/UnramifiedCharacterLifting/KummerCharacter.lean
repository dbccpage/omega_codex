import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.RootsOfUnity

namespace PadicSections
namespace G

variable {p : ℕ} {E A : Type} [Field E] [Field A] [Algebra E A]

theorem geometricSpanWith_le_geometricAutSubgroup₂ (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) (hx : x ∈ GeometricAutSubgroup p E A) :
    GeometricSpanWith p N x ≤ GeometricAutSubgroup p E A := by
  apply Subgroup.closure_le _ |>.mpr
  intro y hy
  rcases hy with rfl | hy
  · exact hx
  · exact (Subgroup.mem_inf.mp hy).2

variable {N : Subgroup (GaloisClosureAutGroup E A)} {x : GaloisClosureAutGroup E A} {n : ℕ} {ζ α : A}

theorem exists_primitiveRoot_pow_eq_kummer_ratio (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hα : α ≠ 0)
    (hfix : IsFixedByGeometricSpan p N x (α ^ n)) (h : GeometricSpanWith p N x) :
    ∃ i : ℕ, i < n ∧ ζ ^ i = (h : GaloisClosureAutGroup E A) α * α⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  apply hζ.eq_pow_of_pow_eq_one
  rw [mul_pow, ← map_pow, hfix h, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hα)]

noncomputable def KummerRootExponent (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hα : α ≠ 0)
    (hfix : IsFixedByGeometricSpan p N x (α ^ n)) (h : GeometricSpanWith p N x) : ℕ :=
  Classical.choose (exists_primitiveRoot_pow_eq_kummer_ratio hn hζ hα hfix h)

theorem kummerRootExponent_lt (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hα : α ≠ 0)
    (hfix : IsFixedByGeometricSpan p N x (α ^ n)) (h : GeometricSpanWith p N x) : KummerRootExponent hn hζ hα hfix h < n :=
  (Classical.choose_spec (exists_primitiveRoot_pow_eq_kummer_ratio hn hζ hα hfix h)).1

theorem kummerRootExponent_spec (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hα : α ≠ 0)
    (hfix : IsFixedByGeometricSpan p N x (α ^ n)) (h : GeometricSpanWith p N x) :
    (h : GaloisClosureAutGroup E A) α = ζ ^ (KummerRootExponent hn hζ hα hfix h) * α := by
  have e := (Classical.choose_spec (exists_primitiveRoot_pow_eq_kummer_ratio hn hζ hα hfix h)).2
  unfold KummerRootExponent
  rw [e, mul_assoc, inv_mul_cancel₀ hα, mul_one]

theorem primitiveRoot_pow_eq_pow_mod (hζ : IsPrimitiveRoot ζ n) (a : ℕ) : ζ ^ a = ζ ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem primitiveRoot_pow_eq_pow_iff_natCast_eq (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [ZMod.natCast_eq_natCast_iff', primitiveRoot_pow_eq_pow_mod hζ a, primitiveRoot_pow_eq_pow_mod hζ b]
  constructor
  · intro h
    exact hζ.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  · intro h
    rw [h]

noncomputable def KummerRootCharacter (hc : ∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ζ = ζ)
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hα : α ≠ 0)
    (hfix : IsFixedByGeometricSpan p N x (α ^ n)) : GeometricSpanWith p N x →* Multiplicative (ZMod n) where
  toFun h := Multiplicative.ofAdd ((KummerRootExponent hn hζ hα hfix h : ℕ) : ZMod n)
  map_one' := by
    have e1 := kummerRootExponent_spec hn hζ hα hfix 1
    have : ζ ^ (KummerRootExponent hn hζ hα hfix 1) = ζ ^ 0 := by
      rw [pow_zero]
      have e2 : ((1 : GeometricSpanWith p N x) : GaloisClosureAutGroup E A) α = α := rfl
      rw [e2] at e1
      have := mul_right_cancel₀ hα (e1.symm.trans (one_mul α).symm)
      exact this
    rw [primitiveRoot_pow_eq_pow_iff_natCast_eq hn hζ] at this
    rw [this]
    simp
  map_mul' h1 h2 := by
    have s1 := kummerRootExponent_spec hn hζ hα hfix h1
    have s2 := kummerRootExponent_spec hn hζ hα hfix h2
    have s12 := kummerRootExponent_spec hn hζ hα hfix (h1 * h2)
    have : ζ ^ (KummerRootExponent hn hζ hα hfix (h1 * h2)) =
        ζ ^ (KummerRootExponent hn hζ hα hfix h1 + KummerRootExponent hn hζ hα hfix h2) := by
      apply mul_right_cancel₀ hα
      rw [← s12]
      show (h1 : GaloisClosureAutGroup E A) ((h2 : GaloisClosureAutGroup E A) α) = _
      rw [s2, map_mul, map_pow, hc h1, s1, pow_add]
      ring
    rw [primitiveRoot_pow_eq_pow_iff_natCast_eq hn hζ, Nat.cast_add] at this
    rw [this]
    rfl

theorem isKummerCharOfRoot_kummerRootCharacter (hc : ∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ζ = ζ)
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hα : α ≠ 0)
    (hfix : IsFixedByGeometricSpan p N x (α ^ n)) :
    IsKummerCharOfRoot p N x n ζ α (KummerRootCharacter hc hn hζ hα hfix) := by
  intro h
  have : NeZero n := ⟨by omega⟩
  show _ = ζ ^ (((KummerRootExponent hn hζ hα hfix h : ℕ) : ZMod n)).val * α
  rw [ZMod.val_natCast_of_lt (kummerRootExponent_lt hn hζ hα hfix h)]
  exact kummerRootExponent_spec hn hζ hα hfix h

end G
end PadicSections
