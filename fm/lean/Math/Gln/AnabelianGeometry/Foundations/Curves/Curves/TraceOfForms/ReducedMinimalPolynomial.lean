import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.PowerBasisReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.MinimalPolynomial

namespace PadicSections
namespace V

open B Polynomial

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem monic_and_natDegree_X_pow_sub_sum (n : ℕ) (e : ℕ → k) :
    (X ^ n - ∑ j ∈ Finset.range n, C (e j) * X ^ j).Monic ∧
      (X ^ n - ∑ j ∈ Finset.range n, C (e j) * X ^ j).natDegree = n := by
  have hsum : (∑ j ∈ Finset.range n, C (e j) * X ^ j).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj)
  refine ⟨monic_X_pow_sub hsum, natDegree_eq_of_degree_eq_some ?_⟩
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem aeval_reducedMinpoly_eq {x θ : F} (hxtr : Transcendental k x) (n : ℕ) (a : ℕ → F)
    (hrel : θ ^ n = ∑ j ∈ Finset.range n, a j * θ ^ j) :
    aeval θ (X ^ n - ∑ j ∈ Finset.range n, C (RegularValueAtZero (k := k) x (a j)) * X ^ j) =
      x * ∑ j ∈ Finset.range n,
        ((a j - algebraMap k F (RegularValueAtZero (k := k) x (a j))) / x) * θ ^ j := by
  have hx0 : x ≠ 0 := fun h0 => hxtr (h0 ▸ isAlgebraic_zero)
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [hrel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem derivation_eq_of_regularValueAtZero {x : F} (hxtr : Transcendental k x) (D : Derivation k F F) (hD : D x = 1)
    (a : F) :
    D a = (a - algebraMap k F (RegularValueAtZero (k := k) x a)) / x +
      x * D ((a - algebraMap k F (RegularValueAtZero (k := k) x a)) / x) := by
  have hx0 : x ≠ 0 := fun h0 => hxtr (h0 ▸ isAlgebraic_zero)
  set ψ := (a - algebraMap k F (RegularValueAtZero (k := k) x a)) / x
  have ha : a = algebraMap k F (RegularValueAtZero (k := k) x a) + x * ψ := by
    simp only [ψ]; field_simp; ring
  conv_lhs => rw [ha]
  rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz, hD, smul_eq_mul,
    smul_eq_mul]
  ring

theorem aeval_reducedMinpoly_eq_mul_sum {x θ h g : F} (hxtr : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F]
    (hθadj : IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set F)) {θ} = ⊤)
    (hrep : IsLocalPowerBasis (k := k) x θ)
    (hθreg : ∀ V : HPlace k F, V.1.valuation x < 1 → θ ∈ V.1)
    (D : Derivation k F F) (hD : D x = 1) (hg : g * D θ = h)
    (hxg : ∀ V : HPlace k F, V.1.valuation x < 1 → x * g ∈ V.1)
    (p q : k[X]) (hq : q.eval 0 ≠ 0)
    (hpq : aeval x q * (x * TraceToAdjoin (k := k) x h) = aeval x p) :
    ∃ (fb β : k[X]) (S1 : F), fb.Monic ∧
      fb.natDegree = Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F ∧
      β.degree < (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F : WithBot ℕ) ∧
      β.coeff (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F - 1) =
        p.eval 0 / q.eval 0 ∧
      (∀ V : HPlace k F, V.1.valuation x < 1 → S1 ∈ V.1) ∧ aeval θ fb = x * S1 ∧
      ∀ V : HPlace k F, V.1.valuation x < 1 → (g * aeval θ fb - aeval θ β) * x⁻¹ ∈ V.1 := by
  set K := IntermediateField.adjoin k ({x} : Set F)
  set n := Module.finrank K F
  have hx0 : x ≠ 0 := fun h0 => hxtr (h0 ▸ isAlgebraic_zero)
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨a, ha, hθn⟩ := hrep (θ ^ n) fun V hV =>
    (V.1.valuation_le_one_iff _).2 (V.1.pow_mem (hθreg V hV) n)
  have hmin := minpoly_eq_X_pow_sub_sum_of_adjoin hθadj a hθn
  have hfp0 : aeval θ (derivative (minpoly K θ)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K θ).aeval_derivative_ne_zero (minpoly.aeval K θ)
  have hDrel : aeval θ (derivative (minpoly K θ)) * D θ =
      ∑ j ∈ Finset.range n, D (a j : F) * θ ^ j := by
    rw [hmin, aeval_derivative_X_pow_sub_sum]
    exact derivation_of_power_relation D n θ (fun j => (a j : F)) hθn
  set ψ : ℕ → F := fun j => ((a j : F) - algebraMap k F (RegularValueAtZero (k := k) x (a j : F))) / x
    with hψ_def
  have hψ : ∀ j, IsRegularFunctionAtZero (k := k) x (ψ j) := fun j => isRegularFunctionAtZero_sub_value_eq_mul hxtr (ha j)
  set S1 := ∑ j ∈ Finset.range n, ψ j * θ ^ j with hS1_def
  set S2 := ∑ j ∈ Finset.range n, D (ψ j) * θ ^ j with hS2_def
  have hS1 : ∀ V : HPlace k F, V.1.valuation x < 1 → S1 ∈ V.1 := fun V hV =>
    V.1.sum_mem fun j _ => V.1.mul_mem _ _ (regular_at_place_of_isRegularFunctionAtZero hV (hψ j)) (V.1.pow_mem (hθreg V hV) j)
  have hS2 : ∀ V : HPlace k F, V.1.valuation x < 1 → S2 ∈ V.1 := fun V hV =>
    V.1.sum_mem fun j _ => V.1.mul_mem _ _ (regular_at_place_of_isRegularFunctionAtZero hV (derivation_regular_at_zero D hD (hψ j)))
      (V.1.pow_mem (hθreg V hV) j)
  have hDsum : ∑ j ∈ Finset.range n, D (a j : F) * θ ^ j = S1 + x * S2 := by
    rw [hS1_def, hS2_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivation_eq_of_regularValueAtZero hxtr D hD (a j : F)]
    ring
  obtain ⟨hfbm, hfbd⟩ := monic_and_natDegree_X_pow_sub_sum n (fun j => RegularValueAtZero (k := k) x (a j : F))
  have hfbθ : aeval θ (X ^ n - ∑ j ∈ Finset.range n,
      C (RegularValueAtZero (k := k) x (a j : F)) * X ^ j) = x * S1 :=
    aeval_reducedMinpoly_eq (k := k) hxtr n (fun j => (a j : F)) hθn
  set fp := aeval θ (derivative (minpoly K θ))
  set b := x * h * fp with hb_def
  have hb : b = (x * g) * (S1 + x * S2) := by
    rw [hb_def, ← hg, ← hDsum, ← hDrel]; ring
  obtain ⟨β', hβ'L, hbβ⟩ := hrep b fun V hV => (V.1.valuation_le_one_iff _).2 (by
    rw [hb]
    exact V.1.mul_mem _ _ (hxg V hV) (V.1.add_mem _ _ (hS1 V hV)
      (V.1.mul_mem _ _ ((V.1.valuation_le_one_iff x).1 hV.le) (hS2 V hV))))
  have heuler := euler_trace_div_derivative_eq_coeff hθadj β'
  have hbfp : (∑ j ∈ Finset.range n, algebraMap K F (β' j) * θ ^ j) / fp = x * h := by
    have : (∑ j ∈ Finset.range n, algebraMap K F (β' j) * θ ^ j) = b := hbβ.symm
    rw [this, hb_def]; field_simp
  rw [hbfp] at heuler
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
  have htr : x * TraceToAdjoin (k := k) x h = (β' (n - 1) : F) := by
    unfold TraceToAdjoin
    have : x * h = xK • h := rfl
    rw [this, map_smul] at heuler
    rw [← heuler]; rfl
  have hev : RegularValueAtZero (k := k) x (β' (n - 1) : F) = p.eval 0 / q.eval 0 :=
    regularValueAtZero_eq hxtr hq (by rw [← htr]; exact hpq)
  set e : ℕ → k := fun j => RegularValueAtZero (k := k) x (β' j : F) with he_def
  refine ⟨_, ∑ j ∈ Finset.range n, C (e j) * X ^ j, S1, hfbm, hfbd, ?_, ?_, hS1, hfbθ, ?_⟩
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj)
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]
    exact hev
  · intro V hV
    have e1 : g * (x * S1) =
        (∑ j ∈ Finset.range n, (β' j : F) * θ ^ j) - x * ((x * g) * S2) := by
      have : (∑ j ∈ Finset.range n, (β' j : F) * θ ^ j) = b := hbβ.symm
      rw [this, hb]; ring
    have e2 : aeval θ (∑ j ∈ Finset.range n, C (e j) * X ^ j) =
        ∑ j ∈ Finset.range n, algebraMap k F (e j) * θ ^ j := by
      simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
    have key : (g * (x * S1) - aeval θ (∑ j ∈ Finset.range n, C (e j) * X ^ j)) * x⁻¹ =
        ∑ j ∈ Finset.range n, (((β' j : F) - algebraMap k F (e j)) / x) * θ ^ j -
          (x * g) * S2 := by
      rw [e1, e2, sub_sub, add_comm, ← sub_sub, ← Finset.sum_sub_distrib, sub_mul,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      · field_simp
    rw [hfbθ, key]
    refine V.1.sub_mem (V.1.sum_mem fun j _ => V.1.mul_mem _ _ ?_ (V.1.pow_mem (hθreg V hV) j))
      (V.1.mul_mem _ _ (hxg V hV) (hS2 V hV))
    exact regular_at_place_of_isRegularFunctionAtZero hV (isRegularFunctionAtZero_sub_value_eq_mul hxtr (hβ'L j))

end

end V
end PadicSections
