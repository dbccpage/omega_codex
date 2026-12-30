import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Automorphisms
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.NoRationalRoot

noncomputable section

namespace PadicSections
namespace G
open Polynomial

def binomialFamilyPoly {K : Type} [Field K] (N : ℕ) (t : K) : K[X] := X ^ (2 * N) + C t * X ^ N

theorem natDegree_binomial_eq_two_mul {K : Type} [Field K] (t : K) (N : ℕ) (hN : 1 ≤ N) :
    (X ^ (2 * N) + C t * X ^ N : K[X]).natDegree = 2 * N := by
  rw [natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le t N) (by omega)

theorem odd_prime_not_dvd_two_mul_sq_sub_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 * (p ^ 2 - 1) := by
  intro h
  have h1 : p ∣ 2 * p ^ 2 := Dvd.dvd.mul_left (dvd_pow_self p two_ne_zero) 2
  have h3 := Nat.dvd_sub h1 h
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have e : 2 * p ^ 2 - 2 * (p ^ 2 - 1) = 2 := by omega
  rw [e] at h3
  have := Nat.le_of_dvd two_pos h3
  have := hp.two_le
  omega

theorem map_X_pow_two_mul_add_C_mul_X_pow {K : Type} [Field K] (g : K →+* K) (t : K) (ht : g t = t) (N : ℕ) :
    (X ^ (2 * N) + C t * X ^ N : K[X]).map g = X ^ (2 * N) + C t * X ^ N := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, ht]

theorem comp_rootOfUnity_X_pow_two_mul_add_C_mul_X_pow {K : Type} [Field K] (t ζ : K) (N : ℕ) (h : ζ ^ N = 1) :
    (X ^ (2 * N) + C t * X ^ N : K[X]).comp (C ζ * X) = X ^ (2 * N) + C t * X ^ N := by
  have h2 : ζ ^ (2 * N) = 1 := by rw [mul_comm, pow_mul, h, one_pow]
  rw [add_comp, mul_comp, C_comp, X_pow_comp, X_pow_comp, mul_pow, mul_pow, ← C_pow, ← C_pow, h, h2,
    C_1, one_mul, one_mul]

theorem irreducible_artinSchreier_binomialFamilyPoly (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K] [CharP K p]
    (N : ℕ) (hN : N = p ^ 2 - 1) (t : K) : Irreducible (artinSchreierRatFuncPoly K p (binomialFamilyPoly N t)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hN1 : 1 ≤ N := by
    have := Nat.one_lt_pow two_ne_zero hp.one_lt; omega
  apply irreducible_X_pow_char_sub_X_sub_C p
  intro c
  apply pow_sub_self_ne_polynomial_of_not_dvd p hp.two_le (binomialFamilyPoly N t)
  · unfold binomialFamilyPoly; rw [natDegree_binomial_eq_two_mul _ _ hN1]; omega
  · unfold binomialFamilyPoly; rw [natDegree_binomial_eq_two_mul _ _ hN1, hN]; exact odd_prime_not_dvd_two_mul_sq_sub_one p hp hp2

theorem artinSchreierCoeffEnd_congr {K : Type} [Field K] {p : ℕ} {f : K[X]} (g h : K →+* K) (e : g = h)
    (hg : f.map g = f) (hh : f.map h = f) : artinSchreierCoeffEnd (p := p) g hg = artinSchreierCoeffEnd h hh := by
  subst e; rfl

theorem artinSchreierScaleShiftEnd_congr {K : Type} [Field K] {p : ℕ} {f : K[X]} [Fact p.Prime] [CharP K p]
    [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (ζ ζ' : K) (e : ζ = ζ') (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0)
    (hf : f.comp (C ζ * X) = f) (hf' : f.comp (C ζ' * X) = f) (n n' : ℕ) (en : n = n') :
    artinSchreierScaleShiftEnd ζ hζ hf n = artinSchreierScaleShiftEnd ζ' hζ' hf' n' := by
  subst e; subst en; rfl

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] {K : Type} [Field K] [CharP K p]
  [Algebra F K] (t : K) [Fact (Irreducible (artinSchreierRatFuncPoly K p (binomialFamilyPoly (Fintype.card F - 1) t)))]

omit [Fact p.Prime] [CharP K p] in
theorem algebraMap_unit_ne_zero (u : Fˣ) : algebraMap F K (u : F) ≠ 0 := (_root_.map_ne_zero _).2 u.ne_zero

omit [Fact p.Prime] [CharP K p] in
theorem binomialFamilyPoly_comp_unit_mul_X (u : Fˣ) :
    (binomialFamilyPoly (Fintype.card F - 1) t).comp (C (algebraMap F K (u : F)) * X) =
      binomialFamilyPoly (Fintype.card F - 1) t :=
  comp_rootOfUnity_X_pow_two_mul_add_C_mul_X_pow _ _ _ (by rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ u.ne_zero, map_one])

def scaleShiftRingHom (h : ShiftScaleGroup p F) :
    AdjoinRoot (artinSchreierRatFuncPoly K p (binomialFamilyPoly (Fintype.card F - 1) t)) →+*
      AdjoinRoot (artinSchreierRatFuncPoly K p (binomialFamilyPoly (Fintype.card F - 1) t)) :=
  artinSchreierScaleShiftEnd (p := p) (algebraMap F K (h.2 : F)) (algebraMap_unit_ne_zero F h.2) (binomialFamilyPoly_comp_unit_mul_X F t h.2)
    (Multiplicative.toAdd h.1).val

theorem scaleShiftRingHom_mul (h₁ h₂ : ShiftScaleGroup p F) :
    scaleShiftRingHom p F t (h₁ * h₂) = (scaleShiftRingHom p F t h₁).comp (scaleShiftRingHom p F t h₂) := by
  have e : algebraMap F K ((h₁ * h₂).2 : F) = algebraMap F K (h₁.2 : F) * algebraMap F K (h₂.2 : F) := by
    rw [← map_mul]; rfl
  have : CharP (AdjoinRoot (artinSchreierRatFuncPoly K p (binomialFamilyPoly (Fintype.card F - 1) t))) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  unfold scaleShiftRingHom
  rw [artinSchreierScaleShiftEnd_congr _ _ e _ (mul_ne_zero (algebraMap_unit_ne_zero F h₁.2) (algebraMap_unit_ne_zero F h₂.2)) _
    (by rw [← e]; exact binomialFamilyPoly_comp_unit_mul_X F t (h₁ * h₂).2) _ _ rfl]
  refine artinSchreierScaleShiftEnd_mul _ _ _ _ _ _ _ _ _ _ _ ?_
  rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.natCast_val]
  exact ZMod.cast_add (dvd_refl p) _ _

theorem scaleShiftRingHom_one : scaleShiftRingHom p F t 1 = RingHom.id _ := by
  have e : algebraMap F K ((1 : ShiftScaleGroup p F).2 : F) = 1 := by
    rw [← map_one (algebraMap F K)]; rfl
  have en : (Multiplicative.toAdd (1 : ShiftScaleGroup p F).1).val = 0 := ZMod.val_zero
  unfold scaleShiftRingHom
  rw [artinSchreierScaleShiftEnd_congr _ 1 e _ one_ne_zero _ (by rw [← e]; exact binomialFamilyPoly_comp_unit_mul_X F t (1 : ShiftScaleGroup p F).2) _ 0 en]
  exact artinSchreierScaleShiftEnd_one _ _

def scaleShiftAction : ShiftScaleGroup p F →*
    (AdjoinRoot (artinSchreierRatFuncPoly K p (binomialFamilyPoly (Fintype.card F - 1) t)) ≃ₐ[K]
      AdjoinRoot (artinSchreierRatFuncPoly K p (binomialFamilyPoly (Fintype.card F - 1) t))) where
  toFun h := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (scaleShiftRingHom p F t h)
      (scaleShiftRingHom p F t h⁻¹)
      (by rw [← scaleShiftRingHom_mul, mul_inv_cancel, scaleShiftRingHom_one])
      (by rw [← scaleShiftRingHom_mul, inv_mul_cancel, scaleShiftRingHom_one]))
    (fun c => by exact artinSchreierScaleShiftEnd_C (p := p) _ (algebraMap_unit_ne_zero F h.2) (binomialFamilyPoly_comp_unit_mul_X F t h.2) _ c)
  map_one' := AlgEquiv.ext fun x => by
    show scaleShiftRingHom p F t 1 x = x
    rw [scaleShiftRingHom_one]; rfl
  map_mul' h₁ h₂ := AlgEquiv.ext fun x => by
    show scaleShiftRingHom p F t (h₁ * h₂) x = scaleShiftRingHom p F t h₁ (scaleShiftRingHom p F t h₂ x)
    rw [scaleShiftRingHom_mul]; rfl

end

end G
end PadicSections
