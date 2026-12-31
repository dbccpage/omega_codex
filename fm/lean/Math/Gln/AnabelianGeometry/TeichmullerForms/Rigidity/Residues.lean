import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Expansions
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.TateResidues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open WithZero Module

section laurent
variable {𝕜 : Type*} [Field 𝕜] {a b : LaurentSeries 𝕜}

theorem laurent_residue_eq_zero (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
    (a * LaurentSeries.derivative 𝕜 b).coeff (-1) = 0 := by
  by_cases h : a * LaurentSeries.derivative 𝕜 b = 0
  · rw [h, HahnSeries.coeff_zero]
  refine laurent_order_nonneg_iff.1 ?_ _ (by simp)
  rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact add_nonneg ha (laurent_order_derivative_nonneg hb)

theorem laurent_residue_inv [CharZero 𝕜] (a : LaurentSeries 𝕜) :
    (a⁻¹ * LaurentSeries.derivative 𝕜 a).coeff (-1) = a.order := by
  by_cases ha : a.order = 0
  · rw [laurent_residue_eq_zero (by simp [laurent_order_inv, ha]) ha.ge, ha, Int.cast_zero]
  have h0 : a ≠ 0 := by rintro rfl; simp at ha
  have : -1 = a⁻¹.order + (LaurentSeries.derivative 𝕜 a).order := by
    rw [laurent_order_inv, laurent_order_derivative ha]
    ring
  rw [this, HahnSeries.coeff_mul_order_add_order,
    HahnSeries.leadingCoeff_eq (x := LaurentSeries.derivative 𝕜 a), laurent_order_derivative ha,
    laurent_coeff_derivative, sub_add_cancel, ← HahnSeries.leadingCoeff_eq, mul_left_comm,
    ← HahnSeries.leadingCoeff_mul]
  simp [h0]

end laurent

variable {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsFunctionField k F]
  {x f t : F}

namespace Place
variable (v : Place k F)

def residue : F →ₗ[k] F →ₗ[k] k := Tate.residueOn {v}

theorem residue_eq_zero_of_mem (hx : x ∈ v.ring) (hf : f ∈ v.ring) : v.residue x f = 0 :=
  Tate.residueOn_eq_zero (by simpa) (by simpa)

@[simp] theorem residue_one (x : F) : v.residue x 1 = 0 := Tate.residueOn_one _ x

theorem residue_mul (x y f : F) : v.residue (x * y) f = v.residue y (f * x) + v.residue x (f * y) :=
  Tate.residueOn_mul _ x y f

theorem residue_div (ht : v.ord t = 1) (hf : f ∈ v.ring) : v.residue t (f / t) = v.eval f := by
  have := v.residue_eq_zero_of_mem (x := t) (v.ord_nonneg_iff.1 (by omega)) <| mem_stalk_zero.1 <|
    mul_mem_stalk (m := -1) (mem_stalk_iff_lt.2 ((v.eval_eq_iff hf).1 rfl))
      (mem_stalk_of_le (f := t⁻¹) (n := 1) (by simp [ht]))
  rw [sub_mul, map_sub, sub_eq_zero, ← Algebra.smul_def, map_smul] at this
  rw [div_eq_mul_inv, this, residue, Tate.residueOn_inv ht, smul_eq_mul, mul_one]

end Place

theorem sum_residue_eq_residueOn (s : Finset (Place k F)) (x f : F) :
    ∑ v ∈ s, v.residue x f = Tate.residueOn (s : Set (Place k F)) x f := by
  induction s using Finset.cons_induction with
  | empty => exact (Tate.residueOn_eq_zero (by simp) (by simp)).symm
  | cons v s hv ih =>
    rw [Finset.sum_cons, ih, Finset.coe_cons, Set.insert_eq, Tate.residueOn_union (by simpa),
      Place.residue]

private theorem exists_sum_residue_eq_zero (x f : F) : ∃ s : Finset (Place k F),
    (∀ v ∉ s, v.residue x f = 0) ∧ ∑ v ∈ s, v.residue x f = 0 := by
  classical
  let s := (principalDivisor k x).support ∪ (principalDivisor k f).support
  have h (v) (hv : v ∉ s) : x ∈ v.ring ∧ f ∈ v.ring := by simp_all [s, ← v.ord_nonneg_iff]
  refine ⟨s, fun v hv => v.residue_eq_zero_of_mem (h v hv).1 (h v hv).2, ?_⟩
  rw [← Tate.residueOn_univ x f, ← Set.union_compl_self (s : Set (Place k F)),
    Tate.residueOn_union disjoint_compl_right, sum_residue_eq_residueOn, left_eq_add]
  exact Tate.residueOn_eq_zero (fun v hv => (h v hv).1) fun v hv => (h v hv).2

variable (k) in
theorem finite_residue_ne_zero (x f : F) : {v : Place k F | v.residue x f ≠ 0}.Finite :=
  let ⟨s, hs, _⟩ := exists_sum_residue_eq_zero (k := k) x f
  s.finite_toSet.subset (Function.support_subset_iff'.2 hs)

variable (k) in
theorem finsum_residue (x f : F) : ∑ᶠ v : Place k F, v.residue x f = 0 :=
  let ⟨_, hs, h⟩ := exists_sum_residue_eq_zero (k := k) x f
  (finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 hs)).trans h

theorem sum_residue {s : Finset (Place k F)} (hs : ∀ v ∉ s, v.residue x f = 0) :
    ∑ v ∈ s, v.residue x f = 0 :=
  (finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 hs)).symm.trans
    (finsum_residue k x f)

namespace Place
variable [CharZero k] (v : Place k F)

theorem residue_eq (hx : Transcendental k x) (y f : F) :
    v.residue y f = v.residue x (f * derivative k x y) := by
  let : Module F (Dual k F) :=
    { smul a φ := φ ∘ₗ .mulRight k a
      one_smul φ := LinearMap.ext fun f => congrArg φ (mul_one f)
      mul_smul a b φ := LinearMap.ext fun f => congrArg φ (mul_assoc f a b).symm
      smul_zero _ := rfl
      smul_add _ _ _ := rfl
      add_smul a b φ := LinearMap.ext fun f => map_add (φ ∘ₗ .mulLeft k f) a b
      zero_smul φ := LinearMap.ext fun f => map_zero (φ ∘ₗ .mulLeft k f) }
  have : IsScalarTower k F (Dual k F) :=
    ⟨fun c a φ => LinearMap.ext fun f => map_smul (φ ∘ₗ .mulLeft k f) c a⟩
  exact LinearMap.congr_fun
    (derivation_apply (.mk' v.residue fun a b => LinearMap.ext (v.residue_mul a b)) hx y) f

theorem residue_derivative (hx : Transcendental k x) (f : F) : v.residue x (derivative k x f) = 0 := by
  simpa using (v.residue_eq hx f 1).symm

theorem residue_eq_zero (hf : v.valuation f ≤ exp (canonicalDivisor k x v)) : v.residue x f = 0 := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  rw [v.residue_eq (x := t) (v.transcendental_of_ord_ne_zero (by omega))]
  refine v.residue_eq_zero_of_mem (v.ord_nonneg_iff.1 (by omega)) (mem_stalk_zero.1 ?_)
  simpa [canonicalDivisor_apply x ht] using
    mul_mem_stalk hf (mem_stalk_of_le (f := derivative k t x) le_rfl)

theorem residue_ne_zero (hx : Transcendental k x)
    (hf : v.valuation f = exp (canonicalDivisor k x v + 1)) : v.residue x f ≠ 0 := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have h0 : t ≠ 0 := v.ne_zero_of_ord_ne_zero (by omega)
  have h₁ : Transcendental k t := v.transcendental_of_ord_ne_zero (by omega)
  have h₂ : v.valuation (f * derivative k t x * t) = 1 := by
    rw [map_mul, map_mul, hf, v.valuation_eq_exp h0, canonicalDivisor_apply x ht, ht,
      v.valuation_eq_exp ((derivative_ne_zero_iff h₁).2 hx), ← exp_add, ← exp_add, exp_eq_one]
    ring
  have h₃ := v.valuation_le_one_iff.1 h₂.le
  rw [v.residue_eq h₁, ← mul_div_cancel_right₀ (f * _) h0, v.residue_div ht h₃, Ne,
    v.eval_eq_iff h₃, map_zero, sub_zero]
  exact h₂.not_lt

theorem exists_eq_add_derivative (ht : v.ord t = 1) (f : F) :
    ∃ r ∈ v.ring, ∃ (c : k) (h : F), f = r + c • t⁻¹ + derivative k t h := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-v.ord f)
  replace hn : f ∈ v.stalk (n + 1) := mem_stalk_of_le (by omega)
  have key {u : F} {n : ℕ} (hu : -v.ord u = n + 1) : v.valuation u = exp (n + 1 : ℤ) :=
    hu ▸ v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero (by omega))
  induction n generalizing f with
  | zero =>
    obtain ⟨c, hc⟩ := exists_sub_smul_mem_stalk (key (u := t⁻¹) (by simp [ht])) hn
    exact ⟨_, mem_stalk_zero.1 hc, c, 0, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ : ∃ u, v.ord u = -(n + 1) := ⟨t⁻¹ ^ (n + 1), by simp [ht]⟩
    have := v.ord_derivative ht (f := u) (by omega)
    obtain ⟨b, hb⟩ := exists_sub_smul_mem_stalk (key (u := derivative k t u) (by omega)) hn
    obtain ⟨r, hr, c, h, hh⟩ := ih _ hb
    exact ⟨r, hr, c, h + b • u, by simp [← add_assoc, ← hh]⟩

theorem coeff_eq_mul_residue {𝕜 : Type*} [Field 𝕜] {ι : k →+* 𝕜} (φ : F →+* LaurentSeries 𝕜)
    (hφ : ∀ c, φ (algebraMap k F c) = HahnSeries.C (ι c)) {e : ℕ}
    (he : ∀ f, (φ f).order = e * v.ord f) (x f : F) :
    (φ f * LaurentSeries.derivative 𝕜 (φ x)).coeff (-1) = e * ι (v.residue x f) := by
  have := charZero_of_injective_ringHom ι.injective
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have h₁ : Transcendental k t := v.transcendental_of_ord_ne_zero (by omega)
  have h₂ : t ∈ v.ring := v.ord_nonneg_iff.1 (by omega)
  have h₃ {f} (hf : f ∈ v.ring) : 0 ≤ (φ f).order :=
    he f ▸ mul_nonneg e.cast_nonneg (v.ord_nonneg_iff.2 hf)
  obtain ⟨r, hr, c, h, hh⟩ := v.exists_eq_add_derivative ht (f * derivative k t x)
  have : v.residue x f = c := by
    rw [v.residue_eq h₁, hh, map_add, map_add, v.residue_derivative h₁,
      v.residue_eq_zero_of_mem h₂ hr, map_smul, residue, Tate.residueOn_inv ht]
    simp
  rw [this, laurent_derivative_map φ hφ h₁, ← mul_assoc, ← map_mul, hh]
  simp only [map_add, add_mul, HahnSeries.coeff_add]
  rw [← laurent_derivative_map φ hφ h₁, laurent_residue_eq_zero (h₃ hr) (h₃ h₂), Algebra.smul_def,
    map_mul, hφ, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, map_inv₀,
    laurent_residue_inv, he, ht, laurent_coeff_derivative]
  simp [mul_comm]

theorem residue_eq_coeff (φ : F →+* LaurentSeries k) (hφ : ∀ c, φ (algebraMap k F c) = HahnSeries.C c)
    (hv : ∀ f, (φ f).order = v.ord f) (x f : F) :
    v.residue x f = (φ f * LaurentSeries.derivative k (φ x)).coeff (-1) := by
  simpa using (v.coeff_eq_mul_residue (ι := .id k) (e := 1) φ hφ (by simpa) x f).symm

theorem residue_inv (f : F) : v.residue f f⁻¹ = v.ord f := by
  obtain ⟨φ, hφ, -, hv⟩ := v.exists_expansion v.exists_ord_eq_one.choose_spec
  rw [v.residue_eq_coeff φ hφ hv, map_inv₀, laurent_residue_inv, hv]

theorem residue_map {E : Type*} [Field E] [Algebra k E] [IsFunctionField k E] (ψ : F →ₐ[k] E)
    (w : Place k E) (x f : F) :
    w.residue (ψ x) (ψ f) = w.ramificationIndex ψ * (w.comap ψ).residue x f := by
  obtain ⟨φ, hφ, -, hw⟩ := w.exists_expansion w.exists_ord_eq_one.choose_spec
  rw [w.residue_eq_coeff φ hφ hw]
  exact (w.comap ψ).coeff_eq_mul_residue (ι := .id k) (φ.comp (ψ : F →+* E)) (by simp [hφ])
    (fun f => (hw _).trans (w.ord_map ψ f)) x f

end Place
end MainClauses.AnabelianReciprocity.Forms.Rigidity
