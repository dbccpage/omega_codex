import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}


theorem ext_apply (f : BaseFunction Φ) (τ : Φ.T) : ext Φ f τ = f τ :=
  Subtype.val_injective.extend_apply f 0 τ

open Classical in
theorem extendZero_eq_dite (f : BaseFunction Φ) (z : Fin n → ℂ) :
    ext Φ f z = if hz : z ∈ Φ.T then f ⟨z, hz⟩ else 0 := by
  split_ifs with hz
  · exact ext_apply f ⟨z, hz⟩
  · unfold ext
    exact Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hz a.2)

theorem constFunction_apply_point (c : ℂ) (τ : Φ.T) : cst Φ c τ = c := rfl

theorem extendZero_mul₂ (f f' : BaseFunction Φ) : ext Φ (f * f') = fun z => ext Φ f z * ext Φ f' z := by
  funext z; simp only [extendZero_eq_dite]; split_ifs <;> simp

theorem extendZero_add (f f' : BaseFunction Φ) : ext Φ (f + f') = fun z => ext Φ f z + ext Φ f' z := by
  funext z; simp only [extendZero_eq_dite]; split_ifs <;> simp

theorem extendZero_neg (f : BaseFunction Φ) : ext Φ (-f) = fun z => -ext Φ f z := by
  funext z; simp only [extendZero_eq_dite]; split_ifs <;> simp

theorem extendZero_zero : ext Φ (0 : BaseFunction Φ) = fun _ => 0 := by
  funext z; simp only [extendZero_eq_dite]; split_ifs <;> simp

theorem extendZero_const_mul (c : ℂ) (f : BaseFunction Φ) : ext Φ (cst Φ c * f) = fun z => c * ext Φ f z := by
  funext z; simp only [extendZero_eq_dite]; split_ifs <;> simp [constFunction_apply_point]

theorem extendZero_eventuallyEq_of_eq {f : BaseFunction Φ} {F : Fn n} (hU : IsOpen Φ.T) (hf : ∀ τ : Φ.T, f τ = F τ)
    {z : Fin n → ℂ} (hz : z ∈ Φ.T) : ext Φ f =ᶠ[nhds z] F := by
  filter_upwards [hU.mem_nhds hz] with w hw
  exact (ext_apply f ⟨w, hw⟩).trans (hf ⟨w, hw⟩)

theorem isAnalytic_of_eq_analyticOnNhd {f : BaseFunction Φ} {F : Fn n} (hU : IsOpen Φ.T) (hF : AnalyticOnNhd ℂ F Φ.T)
    (hf : ∀ τ : Φ.T, f τ = F τ) : IsAnalyticOnBase Φ f := by
  intro z hz
  exact (hF z hz).congr (extendZero_eventuallyEq_of_eq hU hf hz).symm

theorem extendZero_section_eventuallyEq (h : Φ.Fam l) {f : BaseFunction Φ} {F : Fn n} (hf : ∀ τ : Φ.T, f τ = F τ)
    {z : Fin n → ℂ} (hz : z ∈ Φ.T) :
    (fun ξ => ext Φ f (Φ.sec z ξ)) =ᶠ[nhds 0] fun ξ => F (Φ.sec z ξ) := by
  obtain ⟨ha, h0, -⟩ := h.chart.2 z hz
  have hc : Filter.Tendsto (Φ.sec z) (nhds 0) (nhds z) := by
    have := ha.continuousAt.tendsto
    rwa [h0] at this
  filter_upwards [hc.eventually (extendZero_eventuallyEq_of_eq h.dom.1 hf hz)] with ξ hξ using hξ

theorem analyticAt_extendZero_section (h : Φ.Fam l) {f : BaseFunction Φ} (hf : IsAnalyticOnBase Φ f) {z : Fin n → ℂ} (hz : z ∈ Φ.T) :
    AnalyticAt ℂ (fun ξ => ext Φ f (Φ.sec z ξ)) 0 :=
  (hf z hz).comp_of_eq (h.chart.2 z hz).1 (h.chart.2 z hz).2.1

theorem chartSeries_eq_taylorSeries (z : Fin n → ℂ) (F : Fn n) : Φ.ser z F = tc fun ξ => F (Φ.sec z ξ) := rfl

theorem coordDeriv_eq_factorial_mul_coeff (β : Fin n →₀ ℕ) (f : BaseFunction Φ) (τ : Φ.T) :
    dy Φ β f τ = (∏ i, (β i).factorial : ℕ) * MvPowerSeries.coeff β (Φ.ser τ (ext Φ f)) := rfl

theorem coeff_taylorSeries_zero (e : Fin n →₀ ℕ) : MvPowerSeries.coeff e (tc fun _ : Fin n → ℂ => (0 : ℂ)) = 0 := by
  have := coeff_taylorSeries_const_mul (0 : ℂ) (fun _ : Fin n → ℂ => (0 : ℂ)) e
  simpa using this

theorem partialDeriv_const_fun (k : Fin n) (a : ℂ) : partialDerivAt k (fun _ : Fin n → ℂ => a) = fun _ => 0 := by
  funext z
  simp only [partialDeriv_eq_fderiv_single, fderiv_const_apply, ContinuousLinearMap.zero_apply]

theorem partialDeriv_const_add_coord (c : ℂ) (i k : Fin n) :
    partialDerivAt k (fun ξ : Fin n → ℂ => c + ξ i) = fun _ => if i = k then 1 else 0 := by
  funext z
  rw [partialDeriv_eq_fderiv_single, fderiv_const_add, (hasFDerivAt_apply (𝕜 := ℂ) i z).fderiv]
  simp [Pi.single_apply]

theorem taylorSeries_eq_of_coeff_partialDeriv {F : Fn n} (hF : AnalyticAt ℂ F 0) (P : MvPowerSeries (Fin n) ℂ)
    (h0 : F 0 = MvPowerSeries.coeff 0 P)
    (hk : ∀ k e, MvPowerSeries.coeff e (tc (partialDerivAt k F)) =
      ((e k : ℂ) + 1) * MvPowerSeries.coeff (e + Finsupp.single k 1) P) : tc F = P := by
  ext d
  by_cases hd : d = 0
  · subst hd; rw [taylorCoeff_zero₄, h0]
  · obtain ⟨k, hk'⟩ : ∃ k, d k ≠ 0 := by
      by_contra hc; push_neg at hc; exact hd (Finsupp.ext hc)
    obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single k 1 :=
      ⟨d - Finsupp.single k 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk'))).symm⟩
    have h1 := coeff_taylorSeries_partialDeriv hF k e
    rw [hk] at h1
    have hne : ((e k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e k)
    exact (mul_left_cancel₀ hne h1).symm

theorem taylorSeries_const_eq_C (a : ℂ) : tc (fun _ : Fin n → ℂ => a) = MvPowerSeries.C a := by
  refine taylorSeries_eq_of_coeff_partialDeriv analyticAt_const _ (by simp) fun k e => ?_
  rw [partialDeriv_const_fun, coeff_taylorSeries_zero, MvPowerSeries.coeff_C, if_neg, mul_zero]
  intro hh
  have := congrArg (fun x : Fin n →₀ ℕ => x k) hh
  simp at this

theorem finsupp_eq_zero_of_degree_eq_zero {e : Fin n →₀ ℕ} (he : e.degree = 0) : e = 0 := by
  rw [Finsupp.degree_eq_sum, Finset.sum_eq_zero_iff] at he
  exact Finsupp.ext fun j => he j (Finset.mem_univ j)

theorem taylorSeries_const_add_coord (c : ℂ) (i : Fin n) :
    tc (fun ξ : Fin n → ℂ => c + ξ i) = MvPowerSeries.C c + MvPowerSeries.X i := by
  have han : AnalyticAt ℂ (fun ξ : Fin n → ℂ => c + ξ i) 0 := by
    have h1 := (analyticAt_const : AnalyticAt ℂ (fun _ : Fin n → ℂ => c) 0).add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt 0)
    exact h1
  refine taylorSeries_eq_of_coeff_partialDeriv han _ (by simp) fun k e => ?_
  rw [partialDeriv_const_add_coord, taylorSeries_const_eq_C, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C,
    MvPowerSeries.coeff_X]
  by_cases he : e = 0
  · subst he
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik, Finsupp.single_left_inj one_ne_zero]
  · have h1 : e + Finsupp.single k 1 ≠ 0 := fun hh => by
      simpa using congrArg (fun x : Fin n →₀ ℕ => x k) hh
    have h2 : e + Finsupp.single k 1 ≠ Finsupp.single i 1 := fun hh => by
      have hd := congrArg Finsupp.degree hh
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hd
      exact he (finsupp_eq_zero_of_degree_eq_zero (by omega))
    rw [if_neg he, if_neg h1, if_neg h2]
    simp

theorem prod_factorial_single_one (ν : Fin n) : ∏ i, ((Finsupp.single ν 1 : Fin n →₀ ℕ) i).factorial = 1 :=
  Finset.prod_eq_one fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> rfl

theorem prod_factorial_single_one_complex (ν : Fin n) :
    ∏ i, (((Finsupp.single ν 1 : Fin n →₀ ℕ) i).factorial : ℂ) = 1 := by
  rw [← Nat.cast_prod, prod_factorial_single_one, Nat.cast_one]

theorem isAnalytic_fun_mul {f f' : BaseFunction Φ} (hf : IsAnalyticOnBase Φ f) (hf' : IsAnalyticOnBase Φ f') : IsAnalyticOnBase Φ (f * f') := by
  show AnalyticOnNhd ℂ (ext Φ (f * f')) Φ.T
  rw [extendZero_mul₂]
  exact fun z hz => (hf z hz).mul (hf' z hz)

theorem isAnalytic_fun_add {f f' : BaseFunction Φ} (hf : IsAnalyticOnBase Φ f) (hf' : IsAnalyticOnBase Φ f') : IsAnalyticOnBase Φ (f + f') := by
  show AnalyticOnNhd ℂ (ext Φ (f + f')) Φ.T
  rw [extendZero_add]
  exact fun z hz => (hf z hz).add (hf' z hz)

theorem isAnalytic_fun_neg {f : BaseFunction Φ} (hf : IsAnalyticOnBase Φ f) : IsAnalyticOnBase Φ (-f) := by
  show AnalyticOnNhd ℂ (ext Φ (-f)) Φ.T
  rw [extendZero_neg]
  exact fun z hz => (hf z hz).neg

theorem isAnalytic_fun_zero : IsAnalyticOnBase Φ 0 := by
  show AnalyticOnNhd ℂ (ext Φ 0) Φ.T
  rw [extendZero_zero]
  exact fun _ _ => analyticAt_const

theorem chartSeries_extendZero_one (h : Φ.Fam l) (τ : Φ.T) : Φ.ser τ (ext Φ 1) = 1 := by
  have hev : (fun ξ => ext Φ (1 : BaseFunction Φ) (Φ.sec τ ξ)) =ᶠ[nhds 0] fun _ => (1 : ℂ) :=
    extendZero_section_eventuallyEq h (F := fun _ => 1) (fun _ => rfl) τ.2
  rw [chartSeries_eq_taylorSeries, taylorSeries_congr₂ hev, taylorSeries_const_eq_C, map_one]

theorem chartSeries_extendZero_zero (τ : Φ.T) : Φ.ser τ (ext Φ 0) = 0 := by
  rw [extendZero_zero, chartSeries_eq_taylorSeries, taylorSeries_const_eq_C, map_zero]

theorem chartSeries_extendZero_mul (h : Φ.Fam l) (τ : Φ.T) {f f' : BaseFunction Φ} (hf : IsAnalyticOnBase Φ f) (hf' : IsAnalyticOnBase Φ f') :
    Φ.ser τ (ext Φ (f * f')) = Φ.ser τ (ext Φ f) * Φ.ser τ (ext Φ f') := by
  rw [extendZero_mul₂]
  simp only [chartSeries_eq_taylorSeries]
  exact taylorSeries_mul₄ (analyticAt_extendZero_section h hf τ.2) (analyticAt_extendZero_section h hf' τ.2)

theorem chartSeries_extendZero_add (h : Φ.Fam l) (τ : Φ.T) {f f' : BaseFunction Φ} (hf : IsAnalyticOnBase Φ f) (hf' : IsAnalyticOnBase Φ f') :
    Φ.ser τ (ext Φ (f + f')) = Φ.ser τ (ext Φ f) + Φ.ser τ (ext Φ f') := by
  rw [extendZero_add]
  simp only [chartSeries_eq_taylorSeries]
  ext d
  rw [map_add]
  exact coeff_taylorSeries_add (analyticAt_extendZero_section h hf τ.2) (analyticAt_extendZero_section h hf' τ.2) d

theorem isAnalytic_restrict {F : Fn n} (h : Φ.Fam l) (hF : AnalyticOnNhd ℂ F Φ.T) : IsAnalyticOnBase Φ fun τ => F τ :=
  isAnalytic_of_eq_analyticOnNhd h.dom.1 hF fun _ => rfl
theorem ser_res (h : Φ.Fam l) (F : Fn n) {τ} (hτ : τ ∈ Φ.T) : Φ.ser τ (ext Φ fun τ => F τ) = Φ.ser τ F := by
  rw [chartSeries_eq_taylorSeries, chartSeries_eq_taylorSeries]
  exact taylorSeries_congr₂ (extendZero_section_eventuallyEq h (F := F) (fun _ => rfl) hτ)
def AnalyticFunctionRing (h : Φ.Fam l) : Subring (BaseFunction Φ) where
  carrier := {f | IsAnalyticOnBase Φ f}
  mul_mem' := by intro a b ha hb; exact isAnalytic_fun_mul ha hb
  one_mem' := isAnalytic_of_eq_analyticOnNhd h.dom.1 (F := fun _ => 1) (fun _ _ => analyticAt_const) (fun _ => rfl)
  add_mem' := by intro a b ha hb; exact isAnalytic_fun_add ha hb
  zero_mem' := isAnalytic_fun_zero
  neg_mem' := by intro a ha; exact isAnalytic_fun_neg ha
theorem const_mem_analyticSubring (h : Φ.Fam l) (c : ℂ) : cst Φ c ∈ AnalyticFunctionRing h :=
  isAnalytic_of_eq_analyticOnNhd h.dom.1 (F := fun _ => c) (fun _ _ => analyticAt_const) (fun _ => rfl)
theorem coordinate_mem_analyticFunctionRing (h : Φ.Fam l) (i) : yy Φ i ∈ AnalyticFunctionRing h := by
  show IsAnalyticOnBase Φ (yy Φ i)
  refine isAnalytic_of_eq_analyticOnNhd h.dom.1 (F := fun z => Φ.y z i) (fun z hz => ?_) (fun _ => rfl)
  have := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt (Φ.y z)).comp
    (h.chart.1 z hz)
  exact this
theorem inv_mem_analyticFunctionRing (h : Φ.Fam l) {f} (hf : f ∈ AnalyticFunctionRing h) (h0 : ∀ τ, f τ ≠ 0) : f⁻¹ ∈ AnalyticFunctionRing h := by
  have hf' : IsAnalyticOnBase Φ f := hf
  show IsAnalyticOnBase Φ f⁻¹
  refine isAnalytic_of_eq_analyticOnNhd h.dom.1 (F := fun z => (ext Φ f z)⁻¹) (fun z hz => ?_) (fun τ => ?_)
  · have hz' : ext Φ f z ≠ 0 := by
      rw [show ext Φ f z = f ⟨z, hz⟩ from ext_apply f ⟨z, hz⟩]; exact h0 _
    exact (hf' z hz).inv hz'
  · simp [ext_apply]
theorem isDomain_of_le_analyticSubring (h : Φ.Fam l) {S : Subring (BaseFunction Φ)} (hS : S ≤ AnalyticFunctionRing h) : IsDomain S := by
  obtain ⟨z, hz⟩ := h.dom.2.1.nonempty
  haveI : Nontrivial S := ⟨⟨0, 1, fun h01 => by
    have := congrFun (congrArg Subtype.val h01) ⟨z, hz⟩
    simp at this⟩⟩
  haveI : NoZeroDivisors S := ⟨fun {a b} hab => by
    by_contra hc
    push_neg at hc
    obtain ⟨ha, hb⟩ := hc
    have ha' : IsAnalyticOnBase Φ a.1 := hS a.2
    have hb' : IsAnalyticOnBase Φ b.1 := hS b.2
    have hab' : ∀ τ : Φ.T, a.1 τ * b.1 τ = 0 := fun τ => by
      have := congrFun (congrArg Subtype.val hab) τ
      simpa using this
    obtain ⟨τ₀, hτ₀⟩ : ∃ τ, a.1 τ ≠ 0 := by
      by_contra hc; push_neg at hc; exact ha (Subtype.ext (funext hc))
    have hcont : ContinuousAt (ext Φ a.1) τ₀ := (ha' τ₀ τ₀.2).continuousAt
    have hev : ext Φ b.1 =ᶠ[nhds (τ₀ : Fin n → ℂ)] 0 := by
      have h1 : ∀ᶠ w in nhds (τ₀ : Fin n → ℂ), ext Φ a.1 w ≠ 0 :=
        hcont.eventually_ne (by rw [ext_apply]; exact hτ₀)
      filter_upwards [h1, h.dom.1.mem_nhds τ₀.2] with w hw1 hw2
      show ext Φ b.1 w = 0
      have e1 : ext Φ a.1 w = a.1 ⟨w, hw2⟩ := ext_apply a.1 ⟨w, hw2⟩
      have e2 : ext Φ b.1 w = b.1 ⟨w, hw2⟩ := ext_apply b.1 ⟨w, hw2⟩
      rw [e1] at hw1
      rw [e2]
      exact (mul_eq_zero.mp (hab' ⟨w, hw2⟩)).resolve_left hw1
    have hzero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hb'
      h.dom.2.1.isPreconnected τ₀.2 hev
    exact hb (Subtype.ext (funext fun τ => by
      have := hzero τ.2
      rw [ext_apply] at this
      exact this))⟩
  exact NoZeroDivisors.to_isDomain S
def serHom (h : Φ.Fam l) (τ : Φ.T) : AnalyticFunctionRing h →+* MvPowerSeries (Fin n) ℂ where
  toFun f := Φ.ser τ (ext Φ f.1)
  map_one' := chartSeries_extendZero_one h τ
  map_mul' := fun f f' => chartSeries_extendZero_mul h τ f.2 f'.2
  map_zero' := chartSeries_extendZero_zero τ
  map_add' := fun f f' => chartSeries_extendZero_add h τ f.2 f'.2
theorem ser_cst (h : Φ.Fam l) (c : ℂ) (τ : Φ.T) : Φ.ser τ (ext Φ (cst Φ c)) = MvPowerSeries.C c := by
  have hev : (fun ξ => ext Φ (cst Φ c) (Φ.sec τ ξ)) =ᶠ[nhds 0] fun _ => c :=
    extendZero_section_eventuallyEq h (F := fun _ => c) (fun _ => rfl) τ.2
  rw [chartSeries_eq_taylorSeries, taylorSeries_congr₂ hev, taylorSeries_const_eq_C]
theorem chartSeries_coordinate (h : Φ.Fam l) (i) (τ : Φ.T) : Φ.ser τ (ext Φ (yy Φ i)) = MvPowerSeries.C (Φ.y τ i) + MvPowerSeries.X i := by
  have hev : (fun ξ => ext Φ (yy Φ i) (Φ.sec τ ξ)) =ᶠ[nhds 0] fun ξ => Φ.y τ i + ξ i := by
    filter_upwards [extendZero_section_eventuallyEq h (F := fun w => Φ.y w i) (fun _ => rfl) τ.2,
      (h.chart.2 τ τ.2).2.2] with ξ h1 h2
    exact h1.trans (congrFun h2 i)
  rw [chartSeries_eq_taylorSeries, taylorSeries_congr₂ hev, taylorSeries_const_add_coord]
theorem coordDeriv_index_zero (h : Φ.Fam l) (f : BaseFunction Φ) : dy Φ 0 f = f := by
  funext τ
  simp [coordDeriv_eq_factorial_mul_coeff, chartSeries_eq_taylorSeries, taylorCoeff_zero₄, (h.chart.2 τ τ.2).2.1, ext_apply]
theorem coordDeriv_single_apply (ν : Fin n) (f : BaseFunction Φ) (τ : Φ.T) :
    dy Φ (Finsupp.single ν 1) f τ = partialDerivAt ν (fun ξ => ext Φ f (Φ.sec τ ξ)) 0 := by
  rw [coordDeriv_eq_factorial_mul_coeff, chartSeries_eq_taylorSeries, coeff_taylorSeries_apply, prod_factorial_single_one, prod_factorial_single_one_complex, Finsupp.toMultiset_single,
    one_nsmul, Multiset.toList_singleton]
  simp
theorem coordDeriv_single_restrict (h : Φ.Fam l) (ν : Fin n) (F : Fn n) (τ : Φ.T) :
    dy Φ (Finsupp.single ν 1) (fun τ => F τ) τ = partialDerivAt ν (fun ξ => F (Φ.sec τ ξ)) 0 := by
  rw [coordDeriv_single_apply]
  exact (partialDeriv_eventuallyEq (extendZero_section_eventuallyEq h (F := F) (fun _ => rfl) τ.2) ν).eq_of_nhds
theorem coordDeriv_add (h : Φ.Fam l) (β) {f f'} (hf : f ∈ AnalyticFunctionRing h) (hf' : f' ∈ AnalyticFunctionRing h) : dy Φ β (f + f') = dy Φ β f + dy Φ β f' := by
  funext τ
  rw [Pi.add_apply, coordDeriv_eq_factorial_mul_coeff, coordDeriv_eq_factorial_mul_coeff, coordDeriv_eq_factorial_mul_coeff, chartSeries_extendZero_add h τ hf hf', map_add, mul_add]
theorem coordDeriv_const_mul (h : Φ.Fam l) (β) (c : ℂ) (f : BaseFunction Φ) : dy Φ β (cst Φ c * f) = cst Φ c * dy Φ β f := by
  funext τ
  rw [Pi.mul_apply, coordDeriv_eq_factorial_mul_coeff, coordDeriv_eq_factorial_mul_coeff, extendZero_const_mul, chartSeries_eq_taylorSeries, chartSeries_eq_taylorSeries, coeff_taylorSeries_const_mul,
    constFunction_apply_point]
  ring
theorem coordDeriv_const_of_ne_zero (h : Φ.Fam l) {β} (hβ : β ≠ 0) (c : ℂ) : dy Φ β (cst Φ c) = 0 := by
  funext τ
  rw [coordDeriv_eq_factorial_mul_coeff, ser_cst h c τ, MvPowerSeries.coeff_C, if_neg hβ, mul_zero, Pi.zero_apply]
theorem coordDeriv_single_coordinate (h : Φ.Fam l) (ν i) : dy Φ (Finsupp.single ν 1) (yy Φ i) = if ν = i then 1 else 0 := by
  funext τ
  rw [coordDeriv_eq_factorial_mul_coeff, chartSeries_coordinate h i τ, prod_factorial_single_one]
  by_cases hνi : ν = i
  · subst hνi; simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_C]
  · simp [hνi, Finsupp.single_left_inj one_ne_zero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C]
theorem coordDeriv_mul_leibniz (h : Φ.Fam l) (β : Fin n →₀ ℕ) {f f'} (hf : f ∈ AnalyticFunctionRing h) (hf' : f' ∈ AnalyticFunctionRing h) : dy Φ β (f * f') =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β, (∏ i, (β i).choose (x.1 i)) • (dy Φ x.1 f * dy Φ x.2 f') := by
  funext τ
  rw [coordDeriv_eq_factorial_mul_coeff, chartSeries_extendZero_mul h τ hf hf', MvPowerSeries.coeff_mul, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [Pi.smul_apply, Pi.mul_apply, coordDeriv_eq_factorial_mul_coeff, coordDeriv_eq_factorial_mul_coeff, nsmul_eq_mul]
  have hfac : (∏ i, (β i).factorial) =
      (∏ i, (β i).choose (x.1 i)) * (∏ i, (x.1 i).factorial) * ∏ i, (x.2 i).factorial := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hx, Finsupp.add_apply]
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (x.1 i) (x.2 i))
    rw [Nat.add_sub_cancel_left] at this
    exact this.symm
  rw [hfac]
  push_cast
  ring
theorem coordDeriv_single_mul (h : Φ.Fam l) (ν) {f f'} (hf : f ∈ AnalyticFunctionRing h) (hf' : f' ∈ AnalyticFunctionRing h) : dy Φ (Finsupp.single ν 1) (f * f') =
    dy Φ (Finsupp.single ν 1) f * f' + f * dy Φ (Finsupp.single ν 1) f' := by
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [coordDeriv_single_apply, coordDeriv_single_apply, coordDeriv_single_apply, extendZero_mul₂]
  refine (partialDeriv_mul_eventuallyEq (analyticAt_extendZero_section h hf τ.2) (analyticAt_extendZero_section h hf' τ.2) ν).eq_of_nhds.trans ?_
  simp only [(h.chart.2 τ τ.2).2.1, ext_apply]

end MumfordTateTateForms.LG
