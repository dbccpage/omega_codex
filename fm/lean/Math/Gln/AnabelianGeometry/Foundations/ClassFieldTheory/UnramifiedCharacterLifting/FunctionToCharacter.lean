import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.CharacterToFunction

namespace PadicSections
namespace G

variable {E : Type} [Field E] {L : Subfield (HE.Cl E)} {H : Subgroup (HE.GK E)}
  {n : ℕ} {ζ : HE.Cl E} {φ : HE.GK E → HE.Cl E}

theorem exists_primitiveRoot_pow_eq_unramifiedChar (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hHL : ∀ g, g ∈ H ↔ g ∈ GeometricGroupOfSubfield L)
    (hφ : IsUnramifiedGeometricCharacter n L φ) (h : H) : ∃ i : ℕ, i < n ∧ ζ ^ i = φ h := by
  have : NeZero n := ⟨by omega⟩
  exact hζ.eq_pow_of_pow_eq_one (hφ.2.1 h ((hHL h).mp h.2))

noncomputable def UnramifiedFunExponent (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hHL : ∀ g, g ∈ H ↔ g ∈ GeometricGroupOfSubfield L) (hφ : IsUnramifiedGeometricCharacter n L φ) (h : H) : ℕ :=
  Classical.choose (exists_primitiveRoot_pow_eq_unramifiedChar hn hζ hHL hφ h)

theorem unramifiedFunExponent_spec (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hHL : ∀ g, g ∈ H ↔ g ∈ GeometricGroupOfSubfield L) (hφ : IsUnramifiedGeometricCharacter n L φ) (h : H) :
    UnramifiedFunExponent hn hζ hHL hφ h < n ∧ ζ ^ (UnramifiedFunExponent hn hζ hHL hφ h) = φ h :=
  Classical.choose_spec (exists_primitiveRoot_pow_eq_unramifiedChar hn hζ hHL hφ h)

noncomputable def CharacterOfRootOfUnityFun (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hHL : ∀ g, g ∈ H ↔ g ∈ GeometricGroupOfSubfield L) (hφ : IsUnramifiedGeometricCharacter n L φ) : H →* Multiplicative (ZMod n) where
  toFun h := Multiplicative.ofAdd ((UnramifiedFunExponent hn hζ hHL hφ h : ℕ) : ZMod n)
  map_one' := by
    have h1 := (unramifiedFunExponent_spec hn hζ hHL hφ 1).2
    have hm := hφ.1 1 ((hHL 1).mp (one_mem H)) 1 ((hHL 1).mp (one_mem H))
    have hp := hφ.2.1 1 ((hHL 1).mp (one_mem H))
    have h0 : φ 1 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hp
      exact zero_ne_one hp
    have hφ1 : φ 1 = 1 := by
      rw [mul_one] at hm
      have := mul_left_cancel₀ h0 (hm.symm.trans (mul_one (φ 1)).symm)
      exact this
    have : ζ ^ (UnramifiedFunExponent hn hζ hHL hφ 1) = ζ ^ 0 := by
      rw [pow_zero, h1]
      exact hφ1
    rw [primitiveRoot_pow_eq_pow_iff_natCast_eq hn hζ] at this
    rw [this]
    simp
  map_mul' a b := by
    have ha := (unramifiedFunExponent_spec hn hζ hHL hφ a).2
    have hb := (unramifiedFunExponent_spec hn hζ hHL hφ b).2
    have hab := (unramifiedFunExponent_spec hn hζ hHL hφ (a * b)).2
    have hm := hφ.1 a ((hHL a).mp a.2) b ((hHL b).mp b.2)
    have : ζ ^ (UnramifiedFunExponent hn hζ hHL hφ (a * b)) =
        ζ ^ (UnramifiedFunExponent hn hζ hHL hφ a + UnramifiedFunExponent hn hζ hHL hφ b) := by
      rw [hab, pow_add, ha, hb, Subgroup.coe_mul, hm]
    rw [primitiveRoot_pow_eq_pow_iff_natCast_eq hn hζ, Nat.cast_add] at this
    rw [this]
    rfl

theorem characterOfRootOfUnityFun_spec (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hHL : ∀ g, g ∈ H ↔ g ∈ GeometricGroupOfSubfield L) (hφ : IsUnramifiedGeometricCharacter n L φ) (h : H) :
    φ h = ζ ^ (Multiplicative.toAdd (CharacterOfRootOfUnityFun hn hζ hHL hφ h)).val := by
  have : NeZero n := ⟨by omega⟩
  show φ h = ζ ^ (((UnramifiedFunExponent hn hζ hHL hφ h : ℕ) : ZMod n)).val
  rw [ZMod.val_natCast_of_lt (unramifiedFunExponent_spec hn hζ hHL hφ h).1, (unramifiedFunExponent_spec hn hζ hHL hφ h).2]

theorem characterOfRootOfUnityFun_one (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hHL : ∀ g, g ∈ H ↔ g ∈ GeometricGroupOfSubfield L) (hφ : IsUnramifiedGeometricCharacter n L φ) (h : H) (e : φ h = 1) :
    CharacterOfRootOfUnityFun hn hζ hHL hφ h = 1 := by
  have : NeZero n := ⟨by omega⟩
  have s := characterOfRootOfUnityFun_spec hn hζ hHL hφ h
  rw [e] at s
  have h2 : ζ ^ (Multiplicative.toAdd (CharacterOfRootOfUnityFun hn hζ hHL hφ h)).val = ζ ^ 0 := by
    rw [← s, pow_zero]
  rw [primitiveRoot_pow_eq_pow_iff_natCast_eq hn hζ, ZMod.natCast_zmod_val, Nat.cast_zero] at h2
  apply Multiplicative.toAdd.injective
  rw [h2, toAdd_one]

end G
end PadicSections
