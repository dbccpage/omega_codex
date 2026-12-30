import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.InvariantFieldStatement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open HE Classical

section X
variable {p : ℕ} {E : Type} [Field E]

def RootOfUnityValuedChar (N : Subgroup (GaloisClosureAutGroup E (HE.Cl E))) (x : GaloisClosureAutGroup E (HE.Cl E)) {r c : ℕ}
    (ζ : HE.Cl E) (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) : HE.GK E → HE.Cl E :=
  fun g => if h : g ∈ GeometricSpanWith p N x then ζ ^ (Multiplicative.toAdd (ψ ⟨g, h⟩)).val else 1

variable {N : Subgroup (GaloisClosureAutGroup E (HE.Cl E))} {x : GaloisClosureAutGroup E (HE.Cl E)} {r c : ℕ}

theorem rootOfUnityValuedChar_mem (ζ : HE.Cl E) (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)))
    {g : HE.GK E} (hg : g ∈ GeometricSpanWith p N x) :
    RootOfUnityValuedChar N x ζ ψ g = ζ ^ (Multiplicative.toAdd (ψ ⟨g, hg⟩)).val := by
  simp [RootOfUnityValuedChar, hg]

theorem rootOfUnityValuedChar_not (ζ : HE.Cl E) (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)))
    {g : HE.GK E} (hg : g ∉ GeometricSpanWith p N x) : RootOfUnityValuedChar N x ζ ψ g = 1 := by
  simp [RootOfUnityValuedChar, hg]

theorem pow_mod_eq_pow_of_pow_eq_one {F : Type} [Monoid F] (ζ : F) {n : ℕ} (hz : ζ ^ n = 1) (m : ℕ) :
    ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

theorem pow_val_add_of_pow_eq_one₃ {F : Type} [Monoid F] (ζ : F) {n : ℕ} [NeZero n] (hz : ζ ^ n = 1)
    (a b : ZMod n) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one ζ hz, pow_add]

theorem pow_val_nsmul_of_pow_eq_one {F : Type} [Monoid F] (ζ : F) {n : ℕ} [NeZero n] (hz : ζ ^ n = 1)
    (k : ℕ) (a : ZMod n) : ζ ^ (k • a).val = (ζ ^ a.val) ^ k := by
  rw [nsmul_eq_mul, ZMod.val_mul, pow_mod_eq_pow_of_pow_eq_one ζ hz, ZMod.val_natCast, ← pow_mul,
    Nat.mul_comm, ← pow_mod_eq_pow_of_pow_eq_one ζ hz (a.val * (k % n)), Nat.mul_mod, Nat.mod_mod,
    ← Nat.mul_mod, pow_mod_eq_pow_of_pow_eq_one ζ hz]

theorem rootOfUnityValuedChar_mul (ζ : HE.Cl E) (hz : ζ ^ (r ^ c) = 1) (hr : 0 < r)
    (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)))
    {g h : HE.GK E} (hg : g ∈ GeometricSpanWith p N x) (hh : h ∈ GeometricSpanWith p N x) :
    RootOfUnityValuedChar N x ζ ψ (g * h) = RootOfUnityValuedChar N x ζ ψ g * RootOfUnityValuedChar N x ζ ψ h := by
  have : NeZero (r ^ c) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hr)⟩
  rw [rootOfUnityValuedChar_mem ζ ψ (Subgroup.mul_mem _ hg hh), rootOfUnityValuedChar_mem ζ ψ hg,
    rootOfUnityValuedChar_mem ζ ψ hh, ← pow_val_add_of_pow_eq_one₃ ζ hz, ← toAdd_mul, ← map_mul]
  rfl

theorem rootOfUnityValuedChar_pow (ζ : HE.Cl E) (hz : ζ ^ (r ^ c) = 1)
    (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) (g : HE.GK E) :
    RootOfUnityValuedChar N x ζ ψ g ^ (r ^ c) = 1 := by
  by_cases hg : g ∈ GeometricSpanWith p N x
  · rw [rootOfUnityValuedChar_mem ζ ψ hg, ← pow_mul, mul_comm, pow_mul, hz, one_pow]
  · rw [rootOfUnityValuedChar_not ζ ψ hg, one_pow]

theorem isOpen_of_isOpenNormalGalois {N' : Subgroup (GaloisClosureAutGroup E (HE.Cl E))} (hN' : IsOpenNormalGalois N') :
    IsOpen (N' : Set (HE.GK E)) := by
  obtain ⟨_, s, hs⟩ := hN'
  let F : IntermediateField E (HE.Cl E) := IntermediateField.adjoin E (s : Set (HE.Cl E))
  have hF : FiniteDimensional E F :=
    IntermediateField.finiteDimensional_adjoin (fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := E) y).isIntegral)
  have hop := IntermediateField.fixingSubgroup_isOpen F
  apply Subgroup.isOpen_mono _ hop
  intro g hg
  apply hs
  intro a ha
  exact (IntermediateField.mem_fixingSubgroup_iff F g).mp hg a
    (IntermediateField.subset_adjoin E _ ha)

theorem isInertiaElement_of_inertAt {g : HE.GK E} {w : ValuationSubring (HE.Cl E)} (h : InertAt g w) :
    IsInertiaElement g w :=
  ⟨fixesValuationSubring_iff.mpr h.1, h.2⟩

theorem eq_of_rootOfUnityValuedChar_eq {ζ : HE.Cl E} (hζ : IsPrimitiveRoot ζ (r ^ c)) (hr : 0 < r)
    (ψ₁ ψ₂ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)))
    (h : ∀ g ∈ GeometricSpanWith p N x, RootOfUnityValuedChar N x ζ ψ₁ g = RootOfUnityValuedChar N x ζ ψ₂ g) : ψ₁ = ψ₂ := by
  have : NeZero (r ^ c) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hr)⟩
  ext g
  have hg := h g g.2
  rw [rootOfUnityValuedChar_mem ζ ψ₁ g.2, rootOfUnityValuedChar_mem ζ ψ₂ g.2] at hg
  have hv := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hg
  have := ZMod.val_injective _ hv
  simpa using congrArg Multiplicative.ofAdd this

end X

end G
end PadicSections

end
