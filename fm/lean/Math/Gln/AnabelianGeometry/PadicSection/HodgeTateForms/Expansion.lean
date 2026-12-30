import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Constants
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Derivative

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {z : ValuationSubring X.Ω} {t u f g : X.Ω}

def taylorCoeff (z : ValuationSubring X.Ω) (t f : X.Ω) (i : ℕ) : X.constants :=
  value z ((derivation t)^[i] f) / i.factorial

def expansion (z : ValuationSubring X.Ω) (t f : X.Ω) : PowerSeries ℂ_[p] :=
  .mk fun i => toComplex X (taylorCoeff z t f i)

theorem coeff_expansion (i : ℕ) : coeff i (expansion z t f) = toComplex X (taylorCoeff z t f i) :=
  PowerSeries.coeff_mk _ _

theorem constantCoeff_expansion : (expansion z t f).constantCoeff = toComplex X (value z f) := by
  simp [expansion, taylorCoeff]

theorem expansion_derivation :
    expansion z t (derivation t f) = PowerSeries.derivative (R := ℂ_[p]) (expansion z t f) := by
  ext i
  simp only [PowerSeries.coeff_derivative, coeff_expansion, taylorCoeff, map_div₀, map_natCast,
    Function.iterate_succ_apply]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero i)]

theorem expansion_apply (hz : IsPlace X.k z) {σ : X.Galois} (hσ : σ • z = z) (t f : X.Ω) :
    expansion z (σ t) (σ f) = (expansion z t f).map (complexAction X σ : ℂ_[p] →+* ℂ_[p]) := by
  ext i
  have h : Function.Semiconj σ (derivation t) (derivation (σ t)) := apply_derivation σ t
  simp only [PowerSeries.coeff_map, coeff_expansion, taylorCoeff, ← h.iterate_right i f,
    value_apply hz hσ, map_div₀, map_natCast, RingHom.coe_coe, complexAction_toComplex]

theorem exists_taylorCoeff_mem (hz : IsPlace X.k z) (t : X.Ω) (Z : X.Cover) [FiniteDimensional X.F Z] :
    ∃ K : IntermediateField X.k X.constants, FiniteDimensional X.k K ∧
      ∀ f ∈ Z, ∀ i, taylorCoeff z t f i ∈ K := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := X.F) t)
  obtain ⟨K, hK, h⟩ := exists_value_mem hz (Z ⊔ .adjoin X.F {t})
  refine ⟨K, hK, fun f hf i => div_mem (h _ ?_) (natCast_mem K _)⟩
  induction i with
  | zero => exact le_sup_left (a := Z) hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact derivation_mem (le_sup_right (a := Z) (IntermediateField.mem_adjoin_simple_self _ t)) ih

private theorem coeff_succ_eq {P Q : PowerSeries ℂ_[p]} {i : ℕ}
    (h : coeff i (PowerSeries.derivative (R := ℂ_[p]) P) =
      coeff i (PowerSeries.derivative (R := ℂ_[p]) Q)) : coeff (i + 1) P = coeff (i + 1) Q := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h
  exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero i) h

namespace IsParameter
variable (ht : IsParameter z t)
include ht

theorem expansion_zero : expansion z t 0 = 0 := by
  ext i
  simp [coeff_expansion, taylorCoeff, value_eq ht.isPlace (f := 0) (a := 0) (by simp)]

theorem expansion_constant (a : X.constants) : expansion z t a = .C (toComplex X a) := by
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [← expansion_derivation, derivation_coe_constants, ht.expansion_zero, PowerSeries.derivative_C]
  · rw [constantCoeff_expansion, value_eq ht.isPlace (a := a) (by simp), PowerSeries.constantCoeff_C]

theorem expansion_one : expansion z t 1 = 1 := by simpa using ht.expansion_constant 1

theorem expansion_natCast (n : ℕ) : expansion z t n = n := by simpa using ht.expansion_constant n

theorem expansion_self : expansion z t t = .X := by
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [← expansion_derivation, derivation_self ht.transcendental, ht.expansion_one,
      PowerSeries.derivative_X]
  · rw [constantCoeff_expansion, value_eq ht.isPlace (a := 0) (by simpa using ht.mem_nonunits),
      map_zero, PowerSeries.constantCoeff_X]

theorem expansion_add (hf : f ∈ germs z) (hg : g ∈ germs z) :
    expansion z t (f + g) = expansion z t f + expansion z t g := by
  ext i
  induction i generalizing f g with
  | zero => simp [constantCoeff_expansion, value_add ht.isPlace hf.2 hg.2]
  | succ i ih =>
    refine coeff_succ_eq ?_
    simp only [map_add, ← expansion_derivation,
      ih (ht.derivation_mem_germs hf) (ht.derivation_mem_germs hg)]

theorem expansion_mul (hf : f ∈ germs z) (hg : g ∈ germs z) :
    expansion z t (f * g) = expansion z t f * expansion z t g := by
  ext i
  induction i generalizing f g with
  | zero => simp [constantCoeff_expansion, value_mul ht.isPlace hf.2 hg.2]
  | succ i ih =>
    have hf' := ht.derivation_mem_germs hf
    have hg' := ht.derivation_mem_germs hg
    refine coeff_succ_eq ?_
    simp only [Derivation.leibniz, smul_eq_mul, ← expansion_derivation,
      ht.expansion_add (mul_mem hf hg') (mul_mem hg hf'), map_add, ih hf hg', ih hg hf']

@[simps] def expansionHom : germs z →+* PowerSeries ℂ_[p] where
  toFun f := expansion z t f
  map_zero' := ht.expansion_zero
  map_one' := ht.expansion_one
  map_add' f g := ht.expansion_add f.2 g.2
  map_mul' f g := ht.expansion_mul f.2 g.2

theorem expansion_sub (hf : f ∈ germs z) (hg : g ∈ germs z) :
    expansion z t (f - g) = expansion z t f - expansion z t g := by
  rw [eq_sub_iff_add_eq, ← ht.expansion_add (sub_mem hf hg) hg, sub_add_cancel]

theorem expansion_pow (hf : f ∈ germs z) (n : ℕ) : expansion z t (f ^ n) = expansion z t f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ht.expansion_one]
  | succ n ih => rw [pow_succ, pow_succ, ht.expansion_mul (pow_mem hf n) hf, ih]

private theorem expansion_sum {a : ℕ → X.Ω} (ha : ∀ i, a i ∈ germs z) (s : Finset ℕ) :
    expansion z t (∑ i ∈ s, a i) = ∑ i ∈ s, expansion z t (a i) := by
  simpa only [expansionHom_apply, AddSubmonoidClass.coe_finsetSum] using
    map_sum ht.expansionHom (fun i => ⟨a i, ha i⟩) s

theorem exists_remainder (hf : f ∈ germs z) (n : ℕ) :
    ∃ g ∈ germs z, f = ∑ i ∈ Finset.range n, taylorCoeff z t f i * t ^ i + t ^ n * g := by
  induction n generalizing f with
  | zero => exact ⟨f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, f', hf', e⟩ := ht.exists_eq_add_mul hf
    obtain ⟨g, hg, e'⟩ := ih hf'
    have h : expansion z t f = .C (toComplex X a) + .X * expansion z t f' := by
      rw [e, ht.expansion_add (constant_mem_germs ht.isPlace a) (mul_mem ht.mem_germs hf'),
        ht.expansion_mul ht.mem_germs hf', ht.expansion_self, ht.expansion_constant]
    have h₀ : taylorCoeff z t f 0 = a := (toComplex X).injective (by simp [← coeff_expansion, h])
    have h₁ (i : ℕ) : taylorCoeff z t f (i + 1) = taylorCoeff z t f' i :=
      (toComplex X).injective (by simp [← coeff_expansion, h])
    refine ⟨g, hg, ?_⟩
    simp only [Finset.sum_range_succ', h₀, h₁, pow_succ, ← mul_assoc, ← Finset.sum_mul]
    linear_combination e + t * e'

theorem expansion_eq_zero (hf : f ∈ germs z) : expansion z t f = 0 ↔ f = 0 := by
  refine ⟨fun h => by_contra fun h₀ => ?_, fun h => h ▸ ht.expansion_zero⟩
  obtain ⟨n, hn⟩ := ht.exists_valuation_pow_lt h₀
  obtain ⟨g, hg, e⟩ := ht.exists_remainder hf n
  have hc (i : ℕ) : taylorCoeff z t f i = 0 :=
    (toComplex X).injective (by rw [← coeff_expansion, h, map_zero, map_zero])
  exact hn.not_ge ((z.valuation_le_iff _ _).2 ⟨⟨g, hg.2⟩, by simpa [hc, mul_comm] using e.symm⟩)

theorem coeff_expansion_eq_sum (hu : IsParameter z u) (hf : f ∈ germs z) (n : ℕ) :
    coeff n (expansion z u f) =
      ∑ i ∈ Finset.range (n + 1), coeff i (expansion z t f) * coeff n (expansion z u t ^ i) := by
  obtain ⟨g, hg, e⟩ := ht.exists_remainder hf (n + 1)
  have hc := constant_mem_germs ht.isPlace
  have hp := pow_mem ht.mem_germs
  have hm (i : ℕ) := mul_mem (hc (taylorCoeff z t f i)) (hp i)
  have hX : .X ∣ expansion z u t := by
    rw [PowerSeries.X_dvd_iff, constantCoeff_expansion,
      value_eq ht.isPlace (a := 0) (by simpa using ht.mem_nonunits), map_zero]
  rw [congrArg (expansion z u) e, hu.expansion_add (sum_mem fun i _ => hm i) (mul_mem (hp _) hg),
    hu.expansion_sum hm, hu.expansion_mul (hp _) hg, hu.expansion_pow ht.mem_germs, map_add, map_sum,
    PowerSeries.X_pow_dvd_iff.1 ((pow_dvd_pow_of_dvd hX (n + 1)).mul_right _) n n.lt_succ_self,
    add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu.expansion_mul (hc _) (hp i), hu.expansion_constant, hu.expansion_pow ht.mem_germs,
    PowerSeries.coeff_C_mul, coeff_expansion]

theorem expansion_div_constant {r : X.constants} (hr : r ≠ 0) (hf : f ∈ germs z) :
    expansion z (t / r) f = (expansion z t f).rescale (toComplex X r) := by
  have hu := ht.div_constant hr
  have h := hu.expansion_mul (constant_mem_germs ht.isPlace r) hu.mem_germs
  rw [mul_div_cancel₀ _ (by simpa), hu.expansion_constant, hu.expansion_self] at h
  ext n
  simp only [ht.coeff_expansion_eq_sum hu hf, h, mul_pow, ← map_pow PowerSeries.C,
    PowerSeries.coeff_C_mul_X_pow]
  simp [mul_comm]

end IsParameter

end MainClauses.AnabelianReciprocity.PadicSection.Forms
