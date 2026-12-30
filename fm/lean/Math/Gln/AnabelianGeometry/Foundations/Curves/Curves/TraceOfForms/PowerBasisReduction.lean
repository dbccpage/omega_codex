import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.RegularAtZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.Separability

namespace PadicSections
namespace V

open B Polynomial

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsLocalPowerBasis (x θ : F) : Prop :=
  ∀ g : F, (∀ V : HPlace k F, V.1.valuation x < 1 → V.1.valuation g ≤ 1) →
    ∃ a : ℕ → IntermediateField.adjoin k ({x} : Set F), (∀ j, IsRegularFunctionAtZero (k := k) x (a j : F)) ∧
      g = ∑ j ∈ Finset.range (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F),
        (a j : F) * θ ^ j

theorem reduction_of_isLocalPowerBasis {x θ : F} (hxtr : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
    (hθadj : IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set F)) {θ} = ⊤)
    (hrep : IsLocalPowerBasis (k := k) x θ) (cf : ℕ → k) (ρ : F)
    (hρ : ∀ V : HPlace k F, V.1.valuation x < 1 → V.1.valuation ρ ≤ 1)
    (h : ∑ j ∈ Finset.range (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F),
        algebraMap k F (cf j) * θ ^ j = x * ρ) :
    ∀ j < Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F, cf j = 0 := by
  set K := IntermediateField.adjoin k ({x} : Set F)
  obtain ⟨a, ha, hρa⟩ := hrep ρ hρ
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
  have hind := coeff_eq_of_sum_mul_pow_eq hθadj (fun j => algebraMap k K (cf j)) (fun j => xK * a j) (by
    calc _ = ∑ j ∈ Finset.range (Module.finrank K F), algebraMap k F (cf j) * θ ^ j :=
          Finset.sum_congr rfl fun j _ => by rw [← IsScalarTower.algebraMap_apply]
      _ = x * ρ := h
      _ = ∑ j ∈ Finset.range (Module.finrank K F), x * (a j : F) * θ ^ j := by
          rw [hρa, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl)
  intro j hj
  have e := congrArg (fun z : K => RegularValueAtZero (k := k) x (z : F)) (hind j hj)
  have e1 : ((algebraMap k K (cf j) : K) : F) = algebraMap k F (cf j) := rfl
  have e2 : ((xK * a j : K) : F) = x * (a j : F) := rfl
  rw [e1, e2, regularValueAtZero_const hxtr, regularAtZero_value_x_mul hxtr (ha j)] at e
  exact e

theorem aeval_mem_place₇ {V : HPlace k F} {θ : F} (hθ : θ ∈ V.1) (Q : k[X]) : aeval θ Q ∈ V.1 := by
  induction Q using Polynomial.induction_on with
  | C c => simpa using V.2.1 c
  | add f g hf hg => rw [map_add]; exact V.1.add_mem _ _ hf hg
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact V.1.mul_mem _ _ (V.2.1 c) (V.1.pow_mem hθ _)

theorem ne_of_isLocalPowerBasis {x θ : F} (hxtr : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
    (hθadj : IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set F)) {θ} = ⊤)
    (hrep : IsLocalPowerBasis (k := k) x θ) : ∃ V : HPlace k F, V.1.valuation x < 1 := by
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have hx0 : x ≠ 0 := fun h0 => hxtr (h0 ▸ isAlgebraic_zero)
  have hn : 0 < Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F := Module.finrank_pos
  have := reduction_of_isLocalPowerBasis hxtr hθadj hrep (fun j => if j = 0 then 1 else 0) x⁻¹
    (fun V hV => absurd hV (not_lt.2 (hne V))) (by
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_range.2 hn) h)]
      simp [hx0]) 0 hn
  simp at this

theorem dvd_of_isLocalPowerBasis {x θ : F} (hxtr : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
    (hθadj : IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set F)) {θ} = ⊤)
    (hrep : IsLocalPowerBasis (k := k) x θ)
    (hθreg : ∀ V : HPlace k F, V.1.valuation x < 1 → θ ∈ V.1)
    (fb G : k[X]) (hfb : fb.Monic)
    (hdeg : fb.natDegree = Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F)
    (S1 : F) (hS1 : ∀ V : HPlace k F, V.1.valuation x < 1 → S1 ∈ V.1) (hfbθ : aeval θ fb = x * S1)
    (hG : ∀ V : HPlace k F, V.1.valuation x < 1 → aeval θ G * x⁻¹ ∈ V.1) : fb ∣ G := by
  set n := Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F
  have hx0 : x ≠ 0 := fun h0 => hxtr (h0 ▸ isAlgebraic_zero)
  have hn : 0 < n := Module.finrank_pos
  have hfb1 : fb ≠ 1 := by intro h1; rw [h1, natDegree_one] at hdeg; omega
  set R := G %ₘ fb
  have hRdeg : R.natDegree < n := by rw [← hdeg]; exact natDegree_modByMonic_lt G hfb hfb1
  have hsplit := modByMonic_add_div G fb
  set Q := G /ₘ fb
  have hRθ : aeval θ R = x * (aeval θ G * x⁻¹ - S1 * aeval θ Q) := by
    have := congrArg (aeval θ) hsplit
    rw [map_add, map_mul, hfbθ] at this
    rw [mul_sub, ← this]; field_simp; ring
  have hsum : aeval θ R = ∑ j ∈ Finset.range n, algebraMap k F (R.coeff j) * θ ^ j := by
    rw [aeval_eq_sum_range' hRdeg]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
  have hc := reduction_of_isLocalPowerBasis hxtr hθadj hrep (fun j => R.coeff j) _ (fun V hV => by
      rw [V.1.valuation_le_one_iff]
      exact V.1.sub_mem (hG V hV) (V.1.mul_mem _ _ (hS1 V hV) (aeval_mem_place₇ (hθreg V hV) Q)))
    (by rw [← hsum, hRθ])
  have hR0 : R = 0 := by
    ext j
    rw [coeff_zero]
    by_cases hj : j < n
    · exact hc j hj
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact (modByMonic_eq_zero_iff_dvd hfb).1 hR0

end

end V
end PadicSections
