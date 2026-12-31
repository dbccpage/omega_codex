import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Filter Topology

theorem padicComplexInt_mem_iff {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (Γ₀ := NNReal) (x := x)).symm

section
variable {p : ℕ} [Fact p.Prime]

def monomialValue₂ {σ : Type} (t : σ → ℂ_[p]) (I : σ →₀ ℕ) : ℂ_[p] := I.prod fun i m => t i ^ m

def polydiscEval₂ {σ : Type} (f : PS p σ) (t : σ → ℂ_[p]) : ℂ_[p] := ∑' I, f I * monomialValue₂ t I

theorem finsupp_degree_eq_sum_support {σ : Type} (I : σ →₀ ℕ) : I.degree = ∑ i ∈ I.support, I i := rfl

theorem monomialValue_zero {σ : Type} (t : σ → ℂ_[p]) : monomialValue₂ t 0 = 1 := Finsupp.prod_zero_index

theorem monomialValue_add {σ : Type} (t : σ → ℂ_[p]) (I J : σ →₀ ℕ) : monomialValue₂ t (I + J) = monomialValue₂ t I * monomialValue₂ t J :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem norm_monomialValue_le {σ : Type} {t : σ → ℂ_[p]} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ i, ‖t i‖ ≤ r) (I : σ →₀ ℕ) :
    ‖monomialValue₂ t I‖ ≤ r ^ I.degree := by
  unfold monomialValue₂ Finsupp.prod
  rw [norm_prod, finsupp_degree_eq_sum_support, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ht i) _)

theorem norm_prod_sub_prod_le₂ {ι : Type} (S : Finset ι) (x y : ι → ℂ_[p]) (u : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ S, ‖x i‖ ≤ u i ∧ ‖y i‖ ≤ u i ∧ ‖x i - y i‖ ≤ c * u i) :
    ‖∏ i ∈ S, x i - ∏ i ∈ S, y i‖ ≤ c * ∏ i ∈ S, u i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hc]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 : ∀ i ∈ S, ‖x i‖ ≤ u i ∧ ‖y i‖ ≤ u i ∧ ‖x i - y i‖ ≤ c * u i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ih' := ih h2
    have hY : ‖∏ i ∈ S, y i‖ ≤ ∏ i ∈ S, u i := by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => (h2 i hi).2.1
    have e : x a * ∏ i ∈ S, x i - y a * ∏ i ∈ S, y i =
        x a * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x a - y a) * ∏ i ∈ S, y i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x a‖ * ‖∏ i ∈ S, x i - ∏ i ∈ S, y i‖ ≤ u a * (c * ∏ i ∈ S, u i) :=
            mul_le_mul h1.1 ih' (norm_nonneg _) ((norm_nonneg _).trans h1.1)
        _ = c * (u a * ∏ i ∈ S, u i) := by ring
    · rw [norm_mul]
      calc ‖x a - y a‖ * ‖∏ i ∈ S, y i‖ ≤ (c * u a) * ∏ i ∈ S, u i :=
            mul_le_mul h1.2.2 hY (norm_nonneg _) (mul_nonneg hc ((norm_nonneg _).trans h1.1))
        _ = c * (u a * ∏ i ∈ S, u i) := by ring

theorem norm_pow_sub_pow_le_mul_pow {x y : ℂ_[p]} {r c : ℝ} (hc : 0 ≤ c) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxy : ‖x - y‖ ≤ c * r)
    (m : ℕ) : ‖x ^ m - y ^ m‖ ≤ c * r ^ m := by
  have := norm_prod_sub_prod_le₂ (Finset.range m) (fun _ => x) (fun _ => y) (fun _ => r) hc (fun _ _ => ⟨hx, hy, hxy⟩)
  simpa [Finset.prod_const, Finset.card_range] using this

theorem norm_monomialValue_sub_le {σ : Type} {s t : σ → ℂ_[p]} {r c : ℝ} (hc : 0 ≤ c) (hs : ∀ i, ‖s i‖ ≤ r)
    (ht : ∀ i, ‖t i‖ ≤ r) (hst : ∀ i, ‖s i - t i‖ ≤ c * r) (I : σ →₀ ℕ) :
    ‖monomialValue₂ s I - monomialValue₂ t I‖ ≤ c * r ^ I.degree := by
  unfold monomialValue₂ Finsupp.prod
  rw [finsupp_degree_eq_sum_support, ← Finset.prod_pow_eq_pow_sum]
  exact norm_prod_sub_prod_le₂ I.support (fun i => s i ^ I i) (fun i => t i ^ I i) (fun i => r ^ I i) hc
    (fun i _ => ⟨by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs i) _,
      by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ht i) _, norm_pow_sub_pow_le_mul_pow hc (hs i) (ht i) (hst i) _⟩)

theorem summable_of_norm_le_geometric_height {ι : Type} (u : ι → ℂ_[p]) (h : ι → ℕ) (hf : ∀ N, {i | h i < N}.Finite) {M q : ℝ}
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq : q < 1) (hu : ∀ i, ‖u i‖ ≤ M * q ^ h i) : Summable u := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hl : Tendsto (fun n : ℕ => M * q ^ n) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul M
  rw [mul_zero] at hl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hδ))
  rw [Filter.eventually_cofinite]
  refine (hf N).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hi ⊢
  by_contra hN'
  exact absurd (hu i) (not_le.2 (lt_of_lt_of_le (hN _ (not_lt.1 hN')) hi))

theorem exists_radius_lt_one_of_finite {ι : Type} [Finite ι] (v : ι → ℝ) (hv : ∀ i, v i < 1) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ i, v i < r := by
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ i, v i < r :=
    Filter.eventually_all.2 fun i => Filter.mem_of_superset (Ioo_mem_nhdsLT (hv i)) fun r hr => hr.1
  have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr => hr.1
  have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, a, b, c⟩ := (h2.and (h3.and h1)).exists
  exact ⟨r, a, b, c⟩

theorem exists_norm_term_le_geometric {σ : Type} {f : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) {t : σ → ℂ_[p]} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b < 1) (ht : ∀ i, ‖t i‖ ≤ a) : ∃ M, 0 ≤ M ∧ ∀ I, ‖f I * monomialValue₂ t I‖ ≤ M * (a / b) ^ I.degree := by
  have hb0 : 0 < b := ha.trans_lt hab
  obtain ⟨M, hM⟩ := hf b hb hb0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hM 0).trans (by simp))
  refine ⟨M, hM0, fun I => ?_⟩
  rw [norm_mul, div_eq_mul_inv, mul_pow, mul_comm (a ^ _), ← mul_assoc]
  exact mul_le_mul (hM I) (norm_monomialValue_le ha ht I) (norm_nonneg _)
    (mul_nonneg hM0 (pow_nonneg (inv_nonneg.2 hb0.le) _))

theorem summable_coeff_mul_monomialValue {σ : Type} [Finite σ] {f : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) :
    Summable fun I => f I * monomialValue₂ t I := by
  obtain ⟨r, hr0, hr1, htr⟩ := exists_radius_lt_one_of_finite (fun i => ‖t i‖) ht
  obtain ⟨M, hM, hb⟩ := exists_norm_term_le_geometric hf hr0.le (by linarith : r < (r + 1) / 2) (by linarith) fun i => (htr i).le
  exact summable_of_norm_le_geometric_height _ (fun I => I.degree) Finsupp.finite_of_degree_lt hM (div_nonneg hr0.le (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith)) hb

theorem hasSum_polydiscEval {σ : Type} [Finite σ] {f : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) :
    HasSum (fun I => f I * monomialValue₂ t I) (polydiscEval₂ f t) := (summable_coeff_mul_monomialValue hf ht).hasSum

theorem gw_add₂ {σ : Type} {f g : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) (hg : ConvergesOnOpenPolydisc₄ g) : ConvergesOnOpenPolydisc₄ (f + g) := by
  intro r hr hr0
  obtain ⟨M, hM⟩ := hf r hr hr0
  obtain ⟨M', hM'⟩ := hg r hr hr0
  refine ⟨max M M', fun I => ?_⟩
  calc ‖(f + g) I‖ = ‖f I + g I‖ := rfl
    _ ≤ max ‖f I‖ ‖g I‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max M M' * r⁻¹ ^ I.degree :=
      max_le ((hM I).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        ((hM' I).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem gw_mul₂ {σ : Type} {f g : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) (hg : ConvergesOnOpenPolydisc₄ g) : ConvergesOnOpenPolydisc₄ (f * g) := by
  classical
  intro r hr hr0
  obtain ⟨M, hM⟩ := hf r hr hr0
  obtain ⟨M', hM'⟩ := hg r hr hr0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hM 0).trans (by simp))
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans ((hM' 0).trans (by simp))
  refine ⟨M * M', fun I => ?_⟩
  have e : (f * g) I = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, f x.1 * g x.2 := MvPowerSeries.coeff_mul I f g
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul, ← hx, map_add, pow_add]
  calc ‖f x.1‖ * ‖g x.2‖ ≤ (M * r⁻¹ ^ x.1.degree) * (M' * r⁻¹ ^ x.2.degree) :=
        mul_le_mul (hM _) (hM' _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem mvPowerSeries_C_apply_ite {σ : Type} (c : ℂ_[p]) (I : σ →₀ ℕ) [DecidableEq σ] :
    (MvPowerSeries.C c : PS p σ) I = if I = 0 then c else 0 := MvPowerSeries.coeff_C I c

theorem gw_C {σ : Type} (c : ℂ_[p]) : ConvergesOnOpenPolydisc₄ (MvPowerSeries.C c : PS p σ) := by
  classical
  intro r hr hr0
  refine ⟨‖c‖, fun I => ?_⟩
  rw [mvPowerSeries_C_apply_ite]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero]; positivity

variable (p) in
def openPolydiscSubalgebra (σ : Type) : Subalgebra ℂ_[p] (PS p σ) where
  carrier := {f | ConvergesOnOpenPolydisc₄ f}
  mul_mem' := gw_mul₂
  add_mem' := gw_add₂
  algebraMap_mem' c := by rw [MvPowerSeries.algebraMap_apply]; exact gw_C _

theorem mem_openPolydiscSubalgebra {σ : Type} (f : PS p σ) : f ∈ openPolydiscSubalgebra p σ ↔ ConvergesOnOpenPolydisc₄ f := Iff.rfl

end
end ProPGrothendieck.SurfaceGroupOuterActions.B
