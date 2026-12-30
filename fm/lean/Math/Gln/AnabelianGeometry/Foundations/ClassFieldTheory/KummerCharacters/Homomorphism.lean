import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.Cocycle

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K]

def kummerRatio (n : ℕ) (h : Kˣ) (g : HE.GK K) : HE.Cl K :=
  g (chosenNthRoot n (algebraMap K (HE.Cl K) (h : K))) / chosenNthRoot n (algebraMap K (HE.Cl K) (h : K))

theorem kummerRatio_ne {n : ℕ} (hn : 0 < n) (h : Kˣ) (g : HE.GK K) : kummerRatio n h g ≠ 0 := by
  have := chosenNthRoot_ne hn (h : K) h.ne_zero
  unfold kummerRatio
  exact div_ne_zero (by simpa using this) this

theorem kummerRatio_pow {n : ℕ} (hn : 0 < n) (h : Kˣ) (g : HE.GK K) : kummerRatio n h g ^ n = 1 := by
  unfold kummerRatio
  rw [div_pow, galois_nthRoot_pow_eq hn h g, div_self (pow_ne_zero _ (chosenNthRoot_ne hn (h : K) h.ne_zero))]

theorem kummerRatio_mul_right {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (h : Kˣ)
    (g1 g2 : HE.GK K) : kummerRatio n h (g1 * g2) = kummerRatio n h g1 * kummerRatio n h g2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hy := chosenNthRoot_ne hn (h : K) h.ne_zero
  have hr := galois_div_self_eq_of_pow_eq_pow hζ hy (galois_nthRoot_pow_eq hn h g2).symm g1
  unfold kummerRatio
  rw [AlgEquiv.mul_apply, ← hr]
  generalize chosenNthRoot n (algebraMap K (HE.Cl K) (h : K)) = y at *
  have hg2 : g2 y ≠ 0 := by simpa using hy
  exact (div_mul_div_cancel₀ hg2).symm

theorem kummerRatio_mul_left {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ)
    (g : HE.GK K) : kummerRatio n (a * b) g = kummerRatio n a g * kummerRatio n b g := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set ya := chosenNthRoot n (algebraMap K (HE.Cl K) (a : K))
  set yb := chosenNthRoot n (algebraMap K (HE.Cl K) (b : K))
  set yab := chosenNthRoot n (algebraMap K (HE.Cl K) ((a * b : Kˣ) : K))
  have ha : ya ≠ 0 := chosenNthRoot_ne hn (a : K) a.ne_zero
  have hb : yb ≠ 0 := chosenNthRoot_ne hn (b : K) b.ne_zero
  have hpow : (ya * yb) ^ n = yab ^ n := by
    rw [mul_pow, chosenNthRoot_pow hn, chosenNthRoot_pow hn, chosenNthRoot_pow hn, Units.val_mul, map_mul]
  have hr := galois_div_self_eq_of_pow_eq_pow hζ (mul_ne_zero ha hb) hpow g
  unfold kummerRatio
  rw [hr, map_mul]
  rw [mul_div_mul_comm]

def kummerCharacterRootsOfUnity (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (h : Kˣ) :
    HE.GK K →* rootsOfUnity n (HE.Cl K) where
  toFun g := ⟨Units.mk0 (kummerRatio n h g) (kummerRatio_ne (Nat.pos_of_ne_zero (NeZero.ne n)) h g), by
    rw [mem_rootsOfUnity]
    ext
    simp [kummerRatio_pow (Nat.pos_of_ne_zero (NeZero.ne n)) h g]⟩
  map_one' := by
    apply Subtype.ext; ext
    have : kummerRatio n h 1 = 1 := by
      unfold kummerRatio
      rw [AlgEquiv.one_apply, div_self (chosenNthRoot_ne (Nat.pos_of_ne_zero (NeZero.ne n)) (h : K) h.ne_zero)]
    simp [this]
  map_mul' g1 g2 := by
    apply Subtype.ext; ext
    simp [kummerRatio_mul_right hζ h g1 g2]

theorem kummerCharacterRootsOfUnity_apply (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (h : Kˣ)
    (g : HE.GK K) : (((kummerCharacterRootsOfUnity n hζ h g : rootsOfUnity n (HE.Cl K)) : (HE.Cl K)ˣ) : HE.Cl K) =
      kummerRatio n h g := rfl

def kummerMapHom (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Kˣ →* (HE.GK K →* rootsOfUnity n (HE.Cl K)) where
  toFun h := kummerCharacterRootsOfUnity n hζ h
  map_one' := by
    ext g
    rw [kummerCharacterRootsOfUnity_apply]
    have h1 := kummerRatio_mul_left hζ 1 1 g
    rw [mul_one] at h1
    have hne := kummerRatio_ne (Nat.pos_of_ne_zero (NeZero.ne n)) 1 g
    have : kummerRatio n 1 g = 1 := by
      have := mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)
      exact this
    simp [this]
  map_mul' a b := by
    ext g
    rw [kummerCharacterRootsOfUnity_apply]
    simp [kummerRatio_mul_left hζ a b g, kummerCharacterRootsOfUnity_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
