import Mathlib
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
def Mean {ι : Type} (q : ι → ℝ) (g : ι → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun s : ℝ => (∑' v, g v * ((q v ^ (-s) : ℝ) : ℂ)) / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 m)
def IsSummableNormSystem {ι : Type} (q : ι → ℝ) : Prop := (∀ v, 2 ≤ q v) ∧ ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)
def Bdd {ι : Type} (g : ι → ℂ) : Prop := ∃ C, ∀ᶠ v in cofinite, ‖g v‖ ≤ C
def DirichletMeanRules₂ : Prop := ∀ (ι : Type) (q : ι → ℝ), IsSummableNormSystem q →
  (∀ g g' m, (∀ᶠ v in cofinite, g v = g' v) → Mean q g m → Mean q g' m) ∧
  (∀ g g' m m', Bdd g → Bdd g' → Mean q g m → Mean q g' m' → Mean q (fun v => g v + g' v) (m + m')) ∧
  (∀ g m c, Mean q g m → Mean q (fun v => c * g v) (c * m)) ∧
  (∀ g m, Mean q g m → Mean q (fun v => conj (g v)) (conj m)) ∧
  (∀ g m m', Mean q g m → Mean q g m' → m = m') ∧
  (∀ g m, Bdd g → (∀ᶠ v in cofinite, 0 ≤ (g v).re) → Mean q g m → 0 ≤ m.re) ∧
  (∀ (α : Type) (A : Multiset α) (g : α → ι → ℂ) (m : α → ℂ), (∀ a ∈ A, Bdd (g a) ∧ Mean q (g a) (m a)) →
    Mean q (fun v => (A.map fun a => g a v).sum) (A.map m).sum) ∧
  ∀ (κ : Type) (q' : κ → ℝ) (u : κ → ι) (g : κ → ℂ) (d : ℕ) m, IsSummableNormSystem q' → Bdd g → (∀ w, q' w = q (u w) ∨ q (u w) ^ 2 ≤ q' w) →
    (∀ v, {w | u w = v}.Finite ∧ {w | u w = v}.ncard ≤ d) →
    (Mean q' g m ↔ Mean q (fun v => ∑ᶠ w ∈ {w | u w = v ∧ q' w = q v}, g w) m)
def LogEulerProductOrderEqMean : Prop := ∀ (ι : Type) (q : ι → ℝ) (P : ι → Polynomial ℂ) (S : Finset ι) (n : ℕ) (f : ℂ → ℂ) (c : ℂ) (e : ℤ) (x₀ : ℝ), IsSummableNormSystem q →
  (∀ v ∉ S, (P v).coeff 0 = 1 ∧ (P v).natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖ < 1 → (P v).eval z ≠ 0) →
  DifferentiableOn ℂ f {s | 1 < s.re} → c ≠ 0 → Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ e * f s) (𝓝[>] 1) (𝓝 c) →
  (∀ s : ℂ, x₀ < s.re → HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((q v.1 : ℂ) ^ (-s)))⁻¹) (f s)) →
  Mean q (fun v => -(P v).coeff 1) e ∧
    ∀ s : ℂ, 1 < s.re → f s ≠ 0 ∧ HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((q v.1 : ℂ) ^ (-s)))⁻¹) (f s)
def Bes : Prop := ∀ (ι : Type) (q : ι → ℝ) (g : ι → ℂ) (ψ : ℕ → ι → ℂ) (m : ℕ → ℂ) (D : Finset ℂ), IsSummableNormSystem q → Bdd g →
  Mean q (fun _ => 1) 1 → (∀ i, Bdd (ψ i)) → (∀ i j, Mean q (fun v => ψ i v * conj (ψ j v)) (if i = j then 1 else 0)) →
  (∀ i, m i ∈ D ∧ Mean q (fun v => g v * (1 + ψ i v)) (m i)) → ∃ x ∈ D, Mean q g x
end CyclicBaseChange.A
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace LogarithmicDirichletMean

theorem ell_top : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop := by
  have h0 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Set.mem_Ioi.2 (sub_pos.2 (Set.mem_Ioi.1 hs))
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)

theorem mean_congr {A A' : ℝ → ℂ} {m : ℂ} {B : ℝ} (hB : ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖A s - A' s‖ ≤ B)
    (h : Tendsto (fun s : ℝ => A s / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 m)) :
    Tendsto (fun s : ℝ => A' s / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 m) := by
  have hz : Tendsto (fun s : ℝ => (A s - A' s) / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s : ℝ => |B| * (Real.log (s - 1)⁻¹)⁻¹)
    · filter_upwards [hB, ell_top.eventually_gt_atTop 0] with s h1 h2
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self B)) (inv_nonneg.2 h2.le)
    · simpa using (tendsto_inv_atTop_zero.comp ell_top).const_mul |B|
  have := h.sub hz
  rw [sub_zero] at this
  refine this.congr fun s => ?_
  ring

theorem bdd_glob {ι : Type} {g : ι → ℂ} (h : Bdd g) : ∃ C, 0 ≤ C ∧ ∀ v, ‖g v‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  have hF : {v | ¬ ‖g v‖ ≤ C}.Finite := eventually_cofinite.1 hC
  refine ⟨max |C| (∑ v ∈ hF.toFinset, ‖g v‖), (abs_nonneg C).trans (le_max_left _ _), fun v => ?_⟩
  by_cases hv : ‖g v‖ ≤ C
  · exact hv.trans ((le_abs_self C).trans (le_max_left _ _))
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (f := fun v => ‖g v‖) (fun _ _ => norm_nonneg _) (by simpa using hv)

theorem bdd_of_glob {ι : Type} {g : ι → ℂ} {C : ℝ} (h : ∀ v, ‖g v‖ ≤ C) : Bdd g :=
  ⟨C, Eventually.of_forall h⟩

theorem bdd_add {ι : Type} {g g' : ι → ℂ} (h : Bdd g) (h' : Bdd g') : Bdd fun v => g v + g' v := by
  obtain ⟨C, -, hC⟩ := bdd_glob h
  obtain ⟨C', -, hC'⟩ := bdd_glob h'
  exact bdd_of_glob (C := C + C') fun v => (norm_add_le _ _).trans (add_le_add (hC v) (hC' v))

theorem w_nonneg {ι : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) (s : ℝ) (v : ι) : 0 ≤ q v ^ (-s) :=
  Real.rpow_nonneg (by linarith [hq.1 v]) _

theorem w_le {ι : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) {s : ℝ} (hs : 0 ≤ s) (v : ι) : q v ^ (-s) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hq.1 v]) (by linarith)

theorem summable_mul_rpow_neg {ι : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) {g : ι → ℂ} (h : Bdd g) {s : ℝ} (hs : 1 < s) :
    Summable fun v => g v * ((q v ^ (-s) : ℝ) : ℂ) := by
  obtain ⟨C, -, hC⟩ := bdd_glob h
  refine Summable.of_norm_bounded (g := fun v => C * q v ^ (-s)) ((hq.2 s hs).mul_left C) fun v => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_nonneg hq _ _)]
  exact mul_le_mul_of_nonneg_right (hC v) (w_nonneg hq _ _)

theorem mean_cof {ι : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) {g g' : ι → ℂ} {m : ℂ}
    (he : ∀ᶠ v in cofinite, g v = g' v) (h : Mean q g m) : Mean q g' m := by
  have hF : {v | ¬ g v = g' v}.Finite := eventually_cofinite.1 he
  refine mean_congr (B := ∑ v ∈ hF.toFinset, ‖g v - g' v‖) ?_ h
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 1 < s := hs
  have hB : 0 ≤ ∑ v ∈ hF.toFinset, ‖g v - g' v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set u : ι → ℂ := fun v => (g v - g' v) * ((q v ^ (-s) : ℝ) : ℂ) with hu
  have hu0 : ∀ v ∉ hF.toFinset, u v = 0 := by
    intro v hv
    have : g v = g' v := by simpa using hv
    simp [hu, this]
  have hus : Summable u := summable_of_ne_finset_zero hu0
  have hb : ‖∑' v, u v‖ ≤ ∑ v ∈ hF.toFinset, ‖g v - g' v‖ := by
    rw [tsum_eq_sum hu0]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [hu]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_nonneg hq s v)]
    exact mul_le_of_le_one_right (norm_nonneg _) (w_le hq (by linarith) v)
  by_cases h1 : Summable fun v => g v * ((q v ^ (-s) : ℝ) : ℂ)
  · have h2 : Summable fun v => g' v * ((q v ^ (-s) : ℝ) : ℂ) :=
      (h1.sub hus).congr fun v => by simp only [hu]; ring
    rw [← h1.tsum_sub h2]
    have : (fun v => g v * ((q v ^ (-s) : ℝ) : ℂ) - g' v * ((q v ^ (-s) : ℝ) : ℂ)) = u := by
      funext v; simp only [hu]; ring
    rw [this]; exact hb
  · have h2 : ¬ Summable fun v => g' v * ((q v ^ (-s) : ℝ) : ℂ) := fun h2 =>
      h1 ((h2.add hus).congr fun v => by simp only [hu]; ring)
    rw [tsum_eq_zero_of_not_summable h1, tsum_eq_zero_of_not_summable h2]
    simpa using hB

theorem mean_add {ι : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) {g g' : ι → ℂ} {m m' : ℂ} (b : Bdd g) (b' : Bdd g')
    (h : Mean q g m) (h' : Mean q g' m') : Mean q (fun v => g v + g' v) (m + m') := by
  refine (h.add h').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [add_mul]
  rw [(summable_mul_rpow_neg hq b hs).tsum_add (summable_mul_rpow_neg hq b' hs), add_div]

theorem mean_mul {ι : Type} {q : ι → ℝ} {g : ι → ℂ} {m : ℂ} (c : ℂ) (h : Mean q g m) :
    Mean q (fun v => c * g v) (c * m) := by
  refine (h.const_mul c).congr fun s => ?_
  simp only [mul_assoc, tsum_mul_left, mul_div_assoc]

theorem mean_conj {ι : Type} {q : ι → ℝ} {g : ι → ℂ} {m : ℂ} (h : Mean q g m) :
    Mean q (fun v => conj (g v)) (conj m) := by
  refine ((Complex.continuous_conj.tendsto m).comp h).congr fun s => ?_
  simp only [Function.comp, map_div₀, Complex.conj_ofReal, Complex.conj_tsum, map_mul]

theorem mean_uniq {ι : Type} {q : ι → ℝ} {g : ι → ℂ} {m m' : ℂ} (h : Mean q g m) (h' : Mean q g m') :
    m = m' := tendsto_nhds_unique h h'

theorem mean_pos {ι : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) {g : ι → ℂ} {m : ℂ} (b : Bdd g)
    (hp : ∀ᶠ v in cofinite, 0 ≤ (g v).re) (h : Mean q g m) : 0 ≤ m.re := by
  set g' : ι → ℂ := fun v => if 0 ≤ (g v).re then g v else 0 with hg'
  have he : ∀ᶠ v in cofinite, g v = g' v := by
    filter_upwards [hp] with v hv
    simp [hg', hv]
  have h' : Mean q g' m := mean_cof hq he h
  have b' : Bdd g' := by
    obtain ⟨C, hC0, hC⟩ := bdd_glob b
    refine bdd_of_glob (C := C) fun v => ?_
    simp only [hg']
    split_ifs
    · exact hC v
    · simpa using hC0
  have hre : Tendsto (fun s : ℝ => ((∑' v, g' v * ((q v ^ (-s) : ℝ) : ℂ)) / (Real.log (s - 1)⁻¹ : ℝ)).re)
      (𝓝[>] 1) (𝓝 m.re) := (Complex.continuous_re.tendsto m).comp h'
  refine ge_of_tendsto hre ?_
  filter_upwards [self_mem_nhdsWithin, ell_top.eventually_gt_atTop 0] with s hs hl
  rw [Complex.div_ofReal_re]
  refine div_nonneg ?_ hl.le
  rw [Complex.re_tsum (summable_mul_rpow_neg hq b' hs)]
  refine tsum_nonneg fun v => ?_
  rw [Complex.re_mul_ofReal]
  refine mul_nonneg ?_ (w_nonneg hq s v)
  simp only [hg']
  split_ifs with hv
  · exact hv
  · simp

theorem mean_zero {ι : Type} (q : ι → ℝ) : Mean q (fun _ => 0) 0 := by
  simp [Mean]

theorem bounded_and_mean_multiset_sum {ι : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) (α : Type) (A : Multiset α) (g : α → ι → ℂ) (m : α → ℂ)
    (h : ∀ a ∈ A, Bdd (g a) ∧ Mean q (g a) (m a)) :
    Bdd (fun v => (A.map fun a => g a v).sum) ∧ Mean q (fun v => (A.map fun a => g a v).sum) (A.map m).sum := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨bdd_of_glob (C := 0) (by simp), by simpa using mean_zero q⟩
  | cons a A ih =>
    obtain ⟨b, t⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨b0, t0⟩ := h a (Multiset.mem_cons_self a A)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨bdd_add b0 b, mean_add hq b0 b t0 t⟩

end LogarithmicDirichletMean
end CyclicBaseChange.A
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace LogarithmicDirichletMean

theorem summable_comp_of_fiber_ncard_le {ι κ : Type} {a : ι → ℝ} (ha0 : ∀ v, 0 ≤ a v) (ha : Summable a) (u : κ → ι) (d : ℕ)
    (hf : ∀ v, {w | u w = v}.Finite ∧ {w | u w = v}.ncard ≤ d) : Summable fun w => a (u w) := by
  refine summable_of_sum_le (c := d * ∑' v, a v) (fun w => ha0 _) fun F => ?_
  rw [Finset.sum_comp a u]
  have h1 : ∀ v ∈ F.image u, (F.filter fun w => u w = v).card • a v ≤ d * a v := by
    intro v _
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (ha0 v)
    have : ((F.filter fun w => u w = v).card) ≤ {w | u w = v}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (hf v).1
      intro w hw
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    exact_mod_cast this.trans (hf v).2
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum _ fun v _ => ha0 v) (Nat.cast_nonneg d)

theorem rpow_neg_le_rpow_neg_two_of_sq_le {x y s : ℝ} (hx : 2 ≤ x) (hy : x ^ 2 ≤ y) (hs : 1 < s) : y ^ (-s) ≤ x ^ (-(2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h1 : (x ^ 2) ^ (-s) = x ^ (-(2 * s)) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
    norm_num
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have h2 : y ^ (-s) ≤ (x ^ 2) ^ (-s) := by
    rw [Real.rpow_neg hy0.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hy (by linarith))
  refine h2.trans ?_
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem fib_sum {ι κ : Type} {q : ι → ℝ} {q' : κ → ℝ} (u : κ → ι) (g : κ → ℂ) (s : ℝ)
    (hf : ∀ v, {w | u w = v}.Finite) (v : ι) :
    ∑' b : u ⁻¹' {v}, (if q' b = q (u b) then g b else 0) * ((q' b ^ (-s) : ℝ) : ℂ) =
      (∑ᶠ w ∈ {w | u w = v ∧ q' w = q v}, g w) * ((q v ^ (-s) : ℝ) : ℂ) := by
  have hT : {w | u w = v ∧ q' w = q v}.Finite := (hf v).subset fun w hw => hw.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hT, Finset.sum_mul,
    tsum_subtype (u ⁻¹' {v}) (fun b => (if q' b = q (u b) then g b else 0) * ((q' b ^ (-s) : ℝ) : ℂ)),
    tsum_eq_sum (s := hT.toFinset)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨h1, h2⟩ := hT.mem_toFinset.1 hw
    have h3 : w ∈ u ⁻¹' {v} := h1
    rw [Set.indicator_of_mem h3, h1, if_pos h2, h2]
  · intro w hw
    by_cases h3 : w ∈ u ⁻¹' {v}
    · have h1 : u w = v := h3
      have h2 : ¬ q' w = q v := fun h => hw (hT.mem_toFinset.2 ⟨h1, h⟩)
      rw [Set.indicator_of_mem h3, h1, if_neg h2, zero_mul]
    · exact Set.indicator_of_notMem h3 _

theorem push_bd {ι κ : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) {q' : κ → ℝ} (u : κ → ι) (g : κ → ℂ) (d : ℕ)
    (hq' : IsSummableNormSystem q') (b : Bdd g) (hor : ∀ w, q' w = q (u w) ∨ q (u w) ^ 2 ≤ q' w)
    (hf : ∀ v, {w | u w = v}.Finite ∧ {w | u w = v}.ncard ≤ d) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → ‖(∑' w, g w * ((q' w ^ (-s) : ℝ) : ℂ)) -
      ∑' v, (∑ᶠ w ∈ {w | u w = v ∧ q' w = q v}, g w) * ((q v ^ (-s) : ℝ) : ℂ)‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := bdd_glob b
  have ha : Summable fun w => q (u w) ^ (-(2 : ℝ)) :=
    summable_comp_of_fiber_ncard_le (a := fun v => q v ^ (-(2 : ℝ))) (fun v => w_nonneg hq _ v) (hq.2 2 (by norm_num)) u d hf
  refine ⟨C * ∑' w, q (u w) ^ (-(2 : ℝ)), fun s hs => ?_⟩
  set h : κ → ℂ := fun w => if q' w = q (u w) then g w else 0 with hh
  have bh : Bdd h := bdd_of_glob (C := C) fun w => by
    simp only [hh]
    split_ifs
    · exact hC w
    · simpa using hC0
  have s1 := summable_mul_rpow_neg hq' b hs
  have s2 := summable_mul_rpow_neg hq' bh hs
  have e1 : ∑' v, (∑ᶠ w ∈ {w | u w = v ∧ q' w = q v}, g w) * ((q v ^ (-s) : ℝ) : ℂ) =
      ∑' w, h w * ((q' w ^ (-s) : ℝ) : ℂ) := by
    have := (s2.hasSum.tsum_fiberwise u).tsum_eq
    rw [← this]
    exact tsum_congr fun v => (fib_sum (q := q) (q' := q') u g s (fun v => (hf v).1) v).symm
  rw [e1, ← s1.tsum_sub s2]
  refine tsum_of_norm_bounded (ha.hasSum.mul_left C) fun w => ?_
  by_cases hw : q' w = q (u w)
  · simp only [hh, if_pos hw, sub_self, norm_zero]
    exact mul_nonneg hC0 (w_nonneg hq _ _)
  · have h2 := (hor w).resolve_left hw
    simp only [hh, if_neg hw, zero_mul, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (w_nonneg hq' s w)]
    exact mul_le_mul (hC w) (rpow_neg_le_rpow_neg_two_of_sq_le (hq.1 _) h2 hs) (w_nonneg hq' s w) hC0

theorem mean_push {ι κ : Type} {q : ι → ℝ} (hq : IsSummableNormSystem q) {q' : κ → ℝ} (u : κ → ι) (g : κ → ℂ) (d : ℕ) (m : ℂ)
    (hq' : IsSummableNormSystem q') (b : Bdd g) (hor : ∀ w, q' w = q (u w) ∨ q (u w) ^ 2 ≤ q' w)
    (hf : ∀ v, {w | u w = v}.Finite ∧ {w | u w = v}.ncard ≤ d) :
    Mean q' g m ↔ Mean q (fun v => ∑ᶠ w ∈ {w | u w = v ∧ q' w = q v}, g w) m := by
  obtain ⟨B, hB⟩ := push_bd hq u g d hq' b hor hf
  constructor
  · refine mean_congr (B := B) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using hB s hs
  · refine mean_congr (B := B) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [norm_sub_rev]; exact hB s hs

end LogarithmicDirichletMean

end CyclicBaseChange.A
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
namespace LogarithmicDirichletMean

theorem coeffQ (T : Multiset ℂ) : ((T.map fun a => 1 - C a * X).prod).coeff 0 = 1 ∧
    ((T.map fun a => 1 - C a * X).prod).coeff 1 = -T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [mul_coeff_zero, mul_coeff_one, ih.1, ih.2]
    simp [coeff_one]

theorem factor (P : ℂ[X]) (n : ℕ) (h0 : P.coeff 0 = 1) (hn : P.natDegree ≤ n)
    (hr : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) :
    ∃ T : Multiset ℂ, Multiset.card T ≤ n ∧ (∀ a ∈ T, ‖a‖ ≤ 1) ∧
      (∀ z, P.eval z = (T.map fun a => 1 - a * z).prod) ∧ -P.coeff 1 = T.sum := by
  have hP : P ≠ 0 := fun h => by simp [h] at h0
  have hf : P.Splits := IsAlgClosed.splits P
  have hroot : ∀ r ∈ P.roots, 1 ≤ ‖r‖ := fun r hr' => by
    by_contra hlt
    exact hr r (not_le.1 hlt) ((mem_roots hP).1 hr')
  have hne : ∀ r ∈ P.roots, r ≠ 0 := fun r hr' h => by
    have := hroot r hr'
    simp [h] at this
    linarith
  have hP0 : P.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, h0]
  have hsplit : ∀ z : ℂ, (P.roots.map fun r => z - r).prod =
      (P.roots.map fun r => -r).prod * (P.roots.map fun r => 1 - r⁻¹ * z).prod := by
    intro z
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun r hr' => ?_
    have := hne r hr'
    field_simp
    ring
  have hev : ∀ z : ℂ, P.eval z = ((P.roots.map (·⁻¹)).map fun a => 1 - a * z).prod := by
    intro z
    have e0 := hf.eval_eq_prod_roots 0
    have e1 := hf.eval_eq_prod_roots z
    rw [hP0] at e0
    simp only [zero_sub] at e0
    rw [e1, hsplit z, ← mul_assoc, ← e0, one_mul, Multiset.map_map]
    rfl
  refine ⟨P.roots.map (·⁻¹), ?_, ?_, hev, ?_⟩
  · simpa using (card_roots' P).trans hn
  · intro a ha
    obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.1 ha
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hroot r hr')
  · have hQ : P = ((P.roots.map (·⁻¹)).map fun a => 1 - C a * X).prod := by
      refine Polynomial.funext fun z => ?_
      rw [hev z, eval_multiset_prod, Multiset.map_map (eval z)]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp
    have := (coeffQ (P.roots.map (·⁻¹))).2
    rw [← hQ] at this
    rw [this, neg_neg]

def LogInverseEulerFactor (T : Multiset ℂ) (z : ℂ) : ℂ := (T.map fun a => -Complex.log (1 - a * z)).sum

theorem Lg_cons_eq_neg_log_add (a : ℂ) (T : Multiset ℂ) (z : ℂ) : LogInverseEulerFactor (a ::ₘ T) z = -Complex.log (1 - a * z) + LogInverseEulerFactor T z := by
  simp [LogInverseEulerFactor]

theorem norm_mul_le_half {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1 / 2) : ‖a * z‖ ≤ 1 / 2 := by
  rw [norm_mul]
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem one_sub_slit {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1 / 2) : 1 - a * z ∈ Complex.slitPlane := by
  have h : ‖-(a * z)‖ < 1 := by
    rw [norm_neg]; linarith [norm_mul_le_half ha hz]
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one h

theorem exp_logEulerFactor₂ (T : Multiset ℂ) (hT : ∀ a ∈ T, ‖a‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    Complex.exp (LogInverseEulerFactor T z) = ((T.map fun a => 1 - a * z).prod)⁻¹ := by
  induction T using Multiset.induction_on with
  | empty => simp [LogInverseEulerFactor]
  | cons a T ih =>
    have ha := hT a (Multiset.mem_cons_self a T)
    have h1 : 1 - a * z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_slit ha hz)
    rw [Lg_cons_eq_neg_log_add, Complex.exp_add, ih fun x hx => hT x (Multiset.mem_cons_of_mem hx), Complex.exp_neg,
      Complex.exp_log h1, Multiset.map_cons, Multiset.prod_cons, mul_inv]

theorem one_bd {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - a * z) - a * z‖ ≤ ‖z‖ ^ 2 := by
  have hy := norm_mul_le_half ha hz
  have hy' : ‖-(a * z)‖ ≤ 1 / 2 := by rwa [norm_neg]
  have h := Complex.norm_log_one_add_sub_self_le (z := -(a * z)) (by linarith)
  have e : -Complex.log (1 - a * z) - a * z = -(Complex.log (1 + -(a * z)) - -(a * z)) := by
    rw [← sub_eq_add_neg]; ring
  rw [e, norm_neg]
  refine h.trans ?_
  set y := ‖-(a * z)‖ with hyd
  have y0 : 0 ≤ y := norm_nonneg _
  have hi : (1 - y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hyz : y ≤ ‖z‖ := by
    rw [hyd, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  have h2 : y ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ y0 hyz 2
  have h3 : y ^ 2 * (1 - y)⁻¹ ≤ y ^ 2 * 2 := mul_le_mul_of_nonneg_left hi (by positivity)
  linarith

theorem norm_Lg_sub_le (T : Multiset ℂ) (hT : ∀ a ∈ T, ‖a‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖LogInverseEulerFactor T z - T.sum * z‖ ≤ Multiset.card T * ‖z‖ ^ 2 := by
  induction T using Multiset.induction_on with
  | empty => simp [LogInverseEulerFactor]
  | cons a T ih =>
    have ha := hT a (Multiset.mem_cons_self a T)
    have h1 := ih fun x hx => hT x (Multiset.mem_cons_of_mem hx)
    have e : LogInverseEulerFactor (a ::ₘ T) z - (a ::ₘ T).sum * z =
        (-Complex.log (1 - a * z) - a * z) + (LogInverseEulerFactor T z - T.sum * z) := by
      rw [Lg_cons_eq_neg_log_add, Multiset.sum_cons]; ring
    rw [e, Multiset.card_cons]
    push_cast
    have := norm_add_le (-Complex.log (1 - a * z) - a * z) (LogInverseEulerFactor T z - T.sum * z)
    have h2 := one_bd ha hz
    nlinarith

theorem sum_bd (T : Multiset ℂ) (hT : ∀ a ∈ T, ‖a‖ ≤ 1) : ‖T.sum‖ ≤ Multiset.card T := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha := hT a (Multiset.mem_cons_self a T)
    have h1 := ih fun x hx => hT x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    have := norm_add_le a T.sum
    linarith

theorem differentiableOn_logEulerFactor {U : Set ℂ} {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U) (hn : ∀ s ∈ U, ‖W s‖ ≤ 1 / 2)
    (T : Multiset ℂ) (hT : ∀ a ∈ T, ‖a‖ ≤ 1) : DifferentiableOn ℂ (fun s => LogInverseEulerFactor T (W s)) U := by
  induction T using Multiset.induction_on with
  | empty => simp [LogInverseEulerFactor]
  | cons a T ih =>
    have ha := hT a (Multiset.mem_cons_self a T)
    have h1 := ih fun x hx => hT x (Multiset.mem_cons_of_mem hx)
    simp only [Lg_cons_eq_neg_log_add]
    refine DifferentiableOn.add (DifferentiableOn.neg ?_) h1
    exact DifferentiableOn.clog ((differentiableOn_const 1).sub (hW.const_mul a))
      fun s hs => one_sub_slit ha (hn s hs)

end LogarithmicDirichletMean
end CyclicBaseChange.A
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
namespace LogarithmicDirichletMean

variable {J : Type} {q : J → ℝ}

def NormPowNeg (q : J → ℝ) (j : J) (s : ℂ) : ℂ := (q j : ℂ) ^ (-s)

def LogEulerProduct₂ (q : J → ℝ) (T : J → Multiset ℂ) (s : ℂ) : ℂ := ∑' j, LogInverseEulerFactor (T j) (NormPowNeg q j s)

theorem q_pos (hq : IsSummableNormSystem q) (j : J) : 0 < q j := by linarith [hq.1 j]

theorem norm_normPowNeg (hq : IsSummableNormSystem q) (j : J) (s : ℂ) : ‖NormPowNeg q j s‖ = q j ^ (-s.re) := by
  rw [NormPowNeg, Complex.norm_cpow_eq_rpow_re_of_pos (q_pos hq j), Complex.neg_re]

theorem norm_Wq_le_half (hq : IsSummableNormSystem q) (j : J) {s : ℂ} (hs : 1 ≤ s.re) : ‖NormPowNeg q j s‖ ≤ 1 / 2 := by
  rw [norm_normPowNeg hq]
  have h1 : q j ^ (-s.re) ≤ q j ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [hq.1 j]) (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 : (q j)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (hq.1 j)
  linarith

theorem Wq_ofReal (hq : IsSummableNormSystem q) (j : J) (s : ℝ) : NormPowNeg q j (s : ℂ) = ((q j ^ (-s) : ℝ) : ℂ) := by
  rw [NormPowNeg, Complex.ofReal_cpow (q_pos hq j).le]
  push_cast
  rfl

theorem differentiableOn_Wq (hq : IsSummableNormSystem q) (j : J) (U : Set ℂ) : DifferentiableOn ℂ (NormPowNeg q j) U := fun _ _ =>
  (DifferentiableAt.const_cpow differentiableAt_id.neg
    (Or.inl (Complex.ofReal_ne_zero.2 (q_pos hq j).ne'))).differentiableWithinAt

theorem L_bd (hq : IsSummableNormSystem q) {T : J → Multiset ℂ} {n : ℕ} (hc : ∀ j, Multiset.card (T j) ≤ n)
    (hT : ∀ j, ∀ a ∈ T j, ‖a‖ ≤ 1) (j : J) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖LogInverseEulerFactor (T j) (NormPowNeg q j s)‖ ≤ 2 * n * q j ^ (-s.re) := by
  have hz := norm_Wq_le_half hq j hs
  have h1 := norm_Lg_sub_le (T j) (hT j) hz
  have h2 := sum_bd (T j) (hT j)
  have hn : (Multiset.card (T j) : ℝ) ≤ n := by exact_mod_cast hc j
  rw [← norm_normPowNeg hq j s]
  set z := ‖NormPowNeg q j s‖ with hzd
  have z0 : 0 ≤ z := norm_nonneg _
  have h3 : ‖(T j).sum * NormPowNeg q j s‖ ≤ n * z := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h2.trans hn) z0
  have h4 : (Multiset.card (T j) : ℝ) * z ^ 2 ≤ n * z := by
    have : z ^ 2 ≤ z := by nlinarith
    exact mul_le_mul hn this (by positivity) (by positivity)
  have h5 : ‖LogInverseEulerFactor (T j) (NormPowNeg q j s)‖ ≤ ‖LogInverseEulerFactor (T j) (NormPowNeg q j s) - (T j).sum * NormPowNeg q j s‖ + ‖(T j).sum * NormPowNeg q j s‖ := by
    simpa using norm_add_le (LogInverseEulerFactor (T j) (NormPowNeg q j s) - (T j).sum * NormPowNeg q j s) ((T j).sum * NormPowNeg q j s)
  linarith

theorem summable_Lg_Wq (hq : IsSummableNormSystem q) {T : J → Multiset ℂ} {n : ℕ} (hc : ∀ j, Multiset.card (T j) ≤ n)
    (hT : ∀ j, ∀ a ∈ T j, ‖a‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable fun j => LogInverseEulerFactor (T j) (NormPowNeg q j s) :=
  Summable.of_norm_bounded ((hq.2 s.re hs).mul_left (2 * (n : ℝ))) fun j => L_bd hq hc hT j hs.le

theorem G_diff (hq : IsSummableNormSystem q) {T : J → Multiset ℂ} {n : ℕ} (hc : ∀ j, Multiset.card (T j) ≤ n)
    (hT : ∀ j, ∀ a ∈ T j, ‖a‖ ≤ 1) : DifferentiableOn ℂ (LogEulerProduct₂ q T) {s | 1 < s.re} := by
  intro s0 hs0
  have hs0 : 1 < s0.re := hs0
  set σ : ℝ := (1 + s0.re) / 2 with hσ
  have h1 : 1 < σ := by rw [hσ]; linarith
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (LogEulerProduct₂ q T) {s : ℂ | σ < s.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun j => 2 * n * q j ^ (-σ))
      ((hq.2 σ h1).mul_left _) (fun j => ?_) hU fun j w hw => ?_
    · exact differentiableOn_logEulerFactor (differentiableOn_Wq hq j _) (fun s hs => norm_Wq_le_half hq j (by
        have : σ < s.re := hs
        linarith)) (T j) (hT j)
    · have hw : σ < w.re := hw
      refine (L_bd hq hc hT j (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [hq.1 j]) (by linarith)
  have hm : {s : ℂ | σ < s.re} ∈ 𝓝 s0 := hU.mem_nhds (by
    show σ < s0.re
    rw [hσ]; linarith)
  exact ((hd s0 (mem_of_mem_nhds hm)).differentiableAt hm).differentiableWithinAt

theorem sq_le (hq : IsSummableNormSystem q) (j : J) {s : ℝ} (hs : 1 < s) : (q j ^ (-s)) ^ 2 ≤ q j ^ (-(2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (q_pos hq j).le]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith [hq.1 j]) ?_
  push_cast
  linarith

theorem G_near (hq : IsSummableNormSystem q) {T : J → Multiset ℂ} {n : ℕ} (hc : ∀ j, Multiset.card (T j) ≤ n)
    (hT : ∀ j, ∀ a ∈ T j, ‖a‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    ‖LogEulerProduct₂ q T s - ∑' j, (T j).sum * ((q j ^ (-s) : ℝ) : ℂ)‖ ≤ n * ∑' j, q j ^ (-(2 : ℝ)) := by
  have b : Bdd fun j => (T j).sum := bdd_of_glob (C := n) fun j =>
    (sum_bd (T j) (hT j)).trans (by exact_mod_cast hc j)
  have hre : 1 < (s : ℂ).re := by simpa using hs
  have s1 := summable_Lg_Wq hq hc hT hre
  have s2 := summable_mul_rpow_neg hq b hs
  rw [LogEulerProduct₂, ← s1.tsum_sub s2]
  refine tsum_of_norm_bounded ((hq.2 2 (by norm_num)).hasSum.mul_left _) fun j => ?_
  have hz := norm_Wq_le_half hq j (s := s) hre.le
  have h1 := norm_Lg_sub_le (T j) (hT j) hz
  rw [Wq_ofReal hq j s] at h1 ⊢
  refine h1.trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (w_nonneg hq s j)]
  exact mul_le_mul (by exact_mod_cast hc j) (sq_le hq j hs) (by positivity) (Nat.cast_nonneg n)

end LogarithmicDirichletMean
end CyclicBaseChange.A
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
namespace LogarithmicDirichletMean

theorem bdd_of_exp {h : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) (hcont : ContinuousOn h (Set.Ioi 1))
    (hl : Tendsto (fun s => Complex.exp (h s)) (𝓝[>] 1) (𝓝 c)) :
    ∃ B, ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖h s‖ ≤ B := by
  set y : ℝ → ℂ := fun s => Complex.exp (h s) / c with hyd
  have hy : Tendsto y (𝓝[>] 1) (𝓝 1) := by
    have := hl.div_const c
    rwa [div_self hc] at this
  have hslit : {s | y s ∈ Complex.slitPlane} ∈ 𝓝[>] (1 : ℝ) :=
    hy (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hslit
  have hu : 1 < u := hu
  have hc' : ContinuousOn h (Set.Ioo 1 u) := hcont.mono Set.Ioo_subset_Ioi_self
  have hyc : ContinuousOn y (Set.Ioo 1 u) :=
    (Complex.continuous_exp.comp_continuousOn hc').div_const c
  set k : ℝ → ℂ := fun s => h s - Complex.log (y s) with hkd
  have hk : ContinuousOn k (Set.Ioo 1 u) := hc'.sub (hyc.clog fun s hs => hsub hs)
  have hexp : ∀ s ∈ Set.Ioo 1 u, Complex.exp (k s) = c := by
    intro s hs
    have hne : y s ≠ 0 := Complex.slitPlane_ne_zero (hsub hs)
    simp only [hkd]
    rw [Complex.exp_sub, Complex.exp_log hne]
    simp only [hyd]
    have := Complex.exp_ne_zero (h s)
    field_simp
  have hs0 : (1 + u) / 2 ∈ Set.Ioo 1 u := ⟨by linarith, by linarith⟩
  have hconst : ∀ s ∈ Set.Ioo 1 u, k s = k ((1 + u) / 2) := by
    intro s hs
    have hmaps : Set.MapsTo (fun s => k s - k ((1 + u) / 2)) (Set.Ioo 1 u)
        (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) : Set ℂ) := by
      intro t ht
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hexp t ht).trans (hexp _ hs0).symm)
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
      simp [hn]
    have := isPreconnected_Ioo.constant_of_mapsTo ⟨NormedSpace.discreteTopology_zmultiples _⟩
      (hk.sub continuousOn_const) hmaps hs hs0
    simpa [sub_eq_zero] using this
  have hl0 : Tendsto (fun s => Complex.log (y s)) (𝓝[>] 1) (𝓝 0) := by
    have := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hy
    rwa [Complex.log_one] at this
  refine ⟨‖k ((1 + u) / 2)‖ + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu, hl0.norm.eventually_lt_const (u := 1) (by simp)] with s hs h1
  have e : h s = k ((1 + u) / 2) + Complex.log (y s) := by
    rw [← hconst s hs]; simp [hkd]
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

end LogarithmicDirichletMean
open LogarithmicDirichletMean

theorem meanB : DirichletMeanRules₂ := fun _ _ hq =>
  ⟨fun _ _ _ he h => LogarithmicDirichletMean.mean_cof hq he h,
   fun _ _ _ _ b b' h h' => LogarithmicDirichletMean.mean_add hq b b' h h',
   fun _ _ c h => LogarithmicDirichletMean.mean_mul c h,
   fun _ _ h => LogarithmicDirichletMean.mean_conj h,
   fun _ _ _ h h' => LogarithmicDirichletMean.mean_uniq h h',
   fun _ _ b hp h => LogarithmicDirichletMean.mean_pos hq b hp h,
   fun α A g m h => (LogarithmicDirichletMean.bounded_and_mean_multiset_sum hq α A g m h).2,
   fun _ _ u g d m hq' b hor hf => LogarithmicDirichletMean.mean_push hq u g d m hq' b hor hf⟩

theorem logEulerProductOrderEqMean_holds : LogEulerProductOrderEqMean := by
  intro ι q P S n f c e x₀ hq hP hfd hc hlim hprod
  set qJ : {v // v ∉ S} → ℝ := fun j => q j.1 with hqd
  have hqJ : IsSummableNormSystem qJ :=
    ⟨fun j => hq.1 j.1, fun s hs => (hq.2 s hs).comp_injective Subtype.val_injective⟩
  choose T hTc hTn hTe hTs using fun j : {v // v ∉ S} =>
    factor (P j.1) n (hP j.1 j.2).1 (hP j.1 j.2).2.1 (hP j.1 j.2).2.2
  set G := LogEulerProduct₂ qJ T with hGdef
  have hGd : DifferentiableOn ℂ G {s | 1 < s.re} := G_diff hqJ hTc hTn
  have hexp : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
      ((P v.1).eval ((q v.1 : ℂ) ^ (-s)))⁻¹) (Complex.exp (G s)) := by
    intro s hs
    have := (summable_Lg_Wq hqJ hTc hTn hs).hasSum.cexp
    convert this using 1
    · funext j
      simp only [Function.comp]
      rw [exp_logEulerFactor₂ (T j) (hTn j) (norm_Wq_le_half hqJ j hs.le), hTe j]
      rfl
    · rfl
  have hfe : ∀ s : ℂ, 1 < s.re → f s = Complex.exp (G s) := by
    intro s hs
    have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have a1 := hfd.analyticOnNhd hU
    have a2 := hGd.cexp.analyticOnNhd hU
    have hV : IsOpen {s : ℂ | max x₀ 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hz1 : max x₀ 1 < ((max x₀ 1 + 1 : ℝ) : ℂ).re := by simp
    have hz0 : ((max x₀ 1 + 1 : ℝ) : ℂ) ∈ {s : ℂ | 1 < s.re} :=
      lt_of_le_of_lt (le_max_right x₀ 1) hz1
    have hnear : f =ᶠ[𝓝 ((max x₀ 1 + 1 : ℝ) : ℂ)] fun s => Complex.exp (G s) := by
      filter_upwards [hV.mem_nhds hz1] with w hw
      have hw : max x₀ 1 < w.re := hw
      exact (hprod w (lt_of_le_of_lt (le_max_left _ _) hw)).unique
        (hexp w (lt_of_le_of_lt (le_max_right _ _) hw))
    exact a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_halfSpace_re_gt 1).isPreconnected
      hz0 hnear hs
  refine ⟨?_, fun s hs => ⟨by rw [hfe s hs]; exact Complex.exp_ne_zero _,
    by rw [hfe s hs]; exact hexp s hs⟩⟩
  set h : ℝ → ℂ := fun s => G (s : ℂ) + e * ((Real.log (s - 1) : ℝ) : ℂ) with hhd
  have hh : ContinuousOn h (Set.Ioi 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact hGd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun s hs => by simpa using hs
    · refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      exact ContinuousOn.log (continuousOn_id.sub continuousOn_const)
        fun s hs => (sub_pos.2 (Set.mem_Ioi.1 hs)).ne'
  have hexph : ∀ s : ℝ, 1 < s → Complex.exp (h s) = ((s : ℂ) - 1) ^ e * f s := by
    intro s hs
    have h1 : Complex.exp ((Real.log (s - 1) : ℝ) : ℂ) = (s : ℂ) - 1 := by
      rw [← Complex.ofReal_exp, Real.exp_log (sub_pos.2 hs)]
      push_cast
      rfl
    simp only [hhd]
    rw [Complex.exp_add, ← hfe s (by simpa using hs), Complex.exp_int_mul, h1, mul_comm]
  have hl : Tendsto (fun s => Complex.exp (h s)) (𝓝[>] 1) (𝓝 c) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hexph s hs).symm
  obtain ⟨B, hB⟩ := bdd_of_exp hc hh hl
  set g0 : ι → ℂ := fun v => if v ∈ S then 0 else -(P v).coeff 1 with hg0
  refine mean_cof hq (g := g0) ?_ ?_
  · filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    have hv : v ∉ S := by simpa using hv
    simp [hg0, hv]
  · refine mean_congr (A := fun s => e * ((Real.log (s - 1)⁻¹ : ℝ) : ℂ))
      (B := B + n * ∑' j, qJ j ^ (-(2 : ℝ))) ?_ ?_
    · filter_upwards [hB, self_mem_nhdsWithin] with s hs1 hs
      have hs : 1 < s := hs
      have e1 : ∑' v, g0 v * ((q v ^ (-s) : ℝ) : ℂ) = ∑' j, (T j).sum * ((qJ j ^ (-s) : ℝ) : ℂ) := by
        have := tsum_subtype {v | v ∉ S} (fun v => -(P v).coeff 1 * ((q v ^ (-s) : ℝ) : ℂ))
        have e3 : (fun j => (T j).sum * ((qJ j ^ (-s) : ℝ) : ℂ)) =
            fun j : {v // v ∉ S} => -(P j.1).coeff 1 * ((q j.1 ^ (-s) : ℝ) : ℂ) :=
          funext fun j => by rw [hTs j]
        rw [e3]
        refine Eq.trans ?_ this.symm
        refine tsum_congr fun v => ?_
        by_cases hv : v ∈ S
        · simp [hg0, hv]
        · simp [hg0, hv]
      rw [e1]
      have e2 : e * ((Real.log (s - 1)⁻¹ : ℝ) : ℂ) - ∑' j, (T j).sum * ((qJ j ^ (-s) : ℝ) : ℂ) =
          (G (s : ℂ) - ∑' j, (T j).sum * ((qJ j ^ (-s) : ℝ) : ℂ)) - h s := by
        simp only [hhd]
        rw [Real.log_inv]
        push_cast
        ring
      rw [e2]
      have := G_near hqJ hTc hTn hs
      exact (norm_sub_le _ _).trans (by linarith)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [ell_top.eventually_gt_atTop 0] with s hl
      have : ((Real.log (s - 1)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
      exact (mul_div_cancel_right₀ _ this).symm

end CyclicBaseChange.A
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace CyclicBaseChange.A.DirichletMeanBessel

lemma hilb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g : H) (F : Finset ℕ)
    (φ : ℕ → H) (e : ℝ) (he0 : 0 ≤ e) (he : e * F.card ≤ 1 / 2)
    (gram : ∀ i ∈ F, ∀ j ∈ F, ‖(⟪φ i, φ j⟫_ℂ) - (if i = j then 1 else 0)‖ ≤ e) :
    ∑ i ∈ F, ‖⟪φ i, g⟫_ℂ‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 := by
  set c : ℕ → ℂ := fun i => ⟪φ i, g⟫_ℂ with hc
  set S : ℝ := ∑ i ∈ F, ‖c i‖ ^ 2 with hS
  set u : H := ∑ i ∈ F, c i • φ i with hu
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hgu : ⟪g, u⟫_ℂ = (S : ℂ) := by
    rw [hu, inner_sum, hS]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm g (φ i), Complex.mul_conj']
  have hdiag : ∀ i ∈ F, ∑ j ∈ F, conj (c i) * c j * (if i = j then (1 : ℂ) else 0) = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    intro i hi
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq F i, if_pos hi]
    push_cast
    rw [mul_comm, Complex.mul_conj']
  have huu : ⟪u, u⟫_ℂ - (S : ℂ) =
      ∑ i ∈ F, ∑ j ∈ F, conj (c i) * c j * (⟪φ i, φ j⟫_ℂ - (if i = j then 1 else 0)) := by
    have h1 : ⟪u, u⟫_ℂ = ∑ i ∈ F, ∑ j ∈ F, conj (c i) * c j * ⟪φ i, φ j⟫_ℂ := by
      rw [hu, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right]
      ring
    have h2 : (S : ℂ) = ∑ i ∈ F, ∑ j ∈ F, conj (c i) * c j * (if i = j then (1 : ℂ) else 0) := by
      rw [Finset.sum_congr rfl hdiag, hS]
      push_cast
      rfl
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hb : ‖⟪u, u⟫_ℂ - (S : ℂ)‖ ≤ e * (F.card * S) := by
    rw [huu]
    calc _ ≤ ∑ i ∈ F, ∑ j ∈ F, ‖c i‖ * ‖c j‖ * e := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          exact mul_le_mul_of_nonneg_left (gram i hi j hj) (by positivity)
      _ = e * (∑ i ∈ F, ‖c i‖) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ e * (F.card * S) :=
          mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq) he0
  have hun : ‖u‖ ^ 2 ≤ S + e * (F.card * S) := by
    have h1 : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : (⟪u, u⟫_ℂ - (S : ℂ)).re ≤ ‖⟪u, u⟫_ℂ - (S : ℂ)‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    rw [h1]
    linarith
  have hpos : 0 ≤ ‖g - u‖ ^ 2 := by positivity
  rw [norm_sub_sq (𝕜 := ℂ), hgu] at hpos
  have hre : RCLike.re (S : ℂ) = S := Complex.ofReal_re S
  rw [hre] at hpos
  have h3 : e * (F.card * S) ≤ 1 / 2 * S := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hS0
  linarith

lemma bdd_all {ι : Type} {g : ι → ℂ} (h : Bdd g) : ∃ C, ∀ v, ‖g v‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  have hf : {v | ¬ ‖g v‖ ≤ C}.Finite := hC
  refine ⟨|C| + ∑ v ∈ hf.toFinset, ‖g v‖, fun v => ?_⟩
  have h0 : 0 ≤ ∑ v ∈ hf.toFinset, ‖g v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hv : ‖g v‖ ≤ C
  · have := le_abs_self C
    linarith
  · have h1 : ‖g v‖ ≤ ∑ v ∈ hf.toFinset, ‖g v‖ :=
      Finset.single_le_sum (f := fun v => ‖g v‖) (fun _ _ => norm_nonneg _)
        (hf.mem_toFinset.2 hv)
    have := abs_nonneg C
    linarith

lemma exT {ι : Type} (w : ι → ℝ) (hw : ∀ v, 0 ≤ w v) (hs : Summable w) (a : ι → ℂ) (K : ℝ)
    (ha : ∀ v, ‖a v‖ ≤ K) :
    ∃ x : lp (fun _ : ι => ℂ) 2, ∀ v, x v = a v * (Real.sqrt (w v) : ℂ) := by
  have hm : Memℓp (fun v => a v * (Real.sqrt (w v) : ℂ)) 2 := by
    refine memℓp_gen ?_
    have : ∀ v, ‖a v * (Real.sqrt (w v) : ℂ)‖ ^ (2 : ENNReal).toReal ≤ K ^ 2 * w v := by
      intro v
      have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_natCast, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hw v)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (ha v) 2) (hw v)
    exact Summable.of_nonneg_of_le (fun v => by positivity) this (hs.mul_left _)
  exact ⟨⟨_, hm⟩, fun v => rfl⟩

lemma innerT {ι : Type} (w : ι → ℝ) (hw : ∀ v, 0 ≤ w v) (a b : ι → ℂ)
    (x y : lp (fun _ : ι => ℂ) 2) (hx : ∀ v, x v = a v * (Real.sqrt (w v) : ℂ))
    (hy : ∀ v, y v = b v * (Real.sqrt (w v) : ℂ)) :
    ⟪x, y⟫_ℂ = ∑' v, conj (a v) * b v * (w v : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun v => ?_
  have h : ((Real.sqrt (w v) : ℝ) : ℂ) * (Real.sqrt (w v) : ℂ) = (w v : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw v)]
  rw [hx, hy, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← h]
  ring

end CyclicBaseChange.A.DirichletMeanBessel
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace CyclicBaseChange.A.DirichletMeanBessel

lemma fix {ι : Type} (w : ι → ℝ) (hw : ∀ v, 0 ≤ w v) (hs : Summable w) (g : ι → ℂ) (C : ℝ)
    (hg : ∀ v, ‖g v‖ ≤ C) (ψ : ℕ → ι → ℂ) (K : ℕ → ℝ) (hK : ∀ i v, ‖ψ i v‖ ≤ K i)
    (F : Finset ℕ) (e : ℝ) (he0 : 0 ≤ e) (he : e * F.card ≤ 1 / 2)
    (gram : ∀ i ∈ F, ∀ j ∈ F,
      ‖(∑' v, ψ i v * conj (ψ j v) * (w v : ℂ)) - (if i = j then 1 else 0)‖ ≤ e) :
    ∑ i ∈ F, ‖∑' v, ψ i v * g v * (w v : ℂ)‖ ^ 2 ≤ 2 * (C ^ 2 * ∑' v, w v) := by
  obtain ⟨x, hx⟩ := exT w hw hs g C hg
  have hφ : ∀ i, ∃ y : lp (fun _ : ι => ℂ) 2, ∀ v, y v = conj (ψ i v) * (Real.sqrt (w v) : ℂ) :=
    fun i => exT w hw hs _ (K i) fun v => by rw [RCLike.norm_conj]; exact hK i v
  choose φ hφ using hφ
  have h1 : ∀ i j, ⟪φ i, φ j⟫_ℂ = ∑' v, ψ i v * conj (ψ j v) * (w v : ℂ) := by
    intro i j
    rw [innerT w hw _ _ _ _ (hφ i) (hφ j)]
    simp only [Complex.conj_conj]
  have h2 : ∀ i, ⟪φ i, x⟫_ℂ = ∑' v, ψ i v * g v * (w v : ℂ) := by
    intro i
    rw [innerT w hw _ _ _ _ (hφ i) hx]
    simp only [Complex.conj_conj]
  have h3 := hilb x F φ e he0 he (fun i hi j hj => by rw [h1]; exact gram i hi j hj)
  simp only [h2] at h3
  refine h3.trans ?_
  have h4 : ‖x‖ ^ 2 ≤ C ^ 2 * ∑' v, w v := by
    have h5 : ‖x‖ ^ 2 = ∑' v, ‖g v‖ ^ 2 * w v := by
      have h6 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((∑' v, ‖g v‖ ^ 2 * w v : ℝ) : ℂ) := by
        have h7 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
        rw [innerT w hw _ _ _ _ hx hx] at h7
        push_cast at h7 ⊢
        have h8 : ((‖x‖ : ℝ) : ℂ) ^ 2 = _ := h7.symm
        rw [h8]
        refine tsum_congr fun v => ?_
        push_cast
        rw [mul_comm (conj (g v)), Complex.mul_conj']
      exact_mod_cast h6
    rw [h5, ← tsum_mul_left]
    have hsum : Summable fun v => C ^ 2 * w v := hs.mul_left _
    refine Summable.tsum_le_tsum (fun v => ?_) ?_ hsum
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hg v) 2) (hw v)
    · exact Summable.of_nonneg_of_le (fun v => mul_nonneg (by positivity) (hw v))
        (fun v => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hg v) 2) (hw v)) hsum
  linarith

lemma lim_abs {l : Filter ℝ} (G : ℝ → ℂ) (c : ℕ → ℝ → ℂ) (x : ℂ) (I : Set ℕ) (hI : I.Infinite)
    (B : ℝ) (h1 : ∀ i ∈ I, Tendsto (fun s => G s + c i s) l (𝓝 x))
    (hB : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ I → ∀ᶠ s in l, ∑ i ∈ F, ‖c i s‖ ^ 2 ≤ B) :
    Tendsto G l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * |B| / δ ^ 2)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ hδ2] at hN
  obtain ⟨F, hF, hc⟩ := hI.exists_subset_card_eq N
  have ev : ∀ᶠ s in l, ∀ i ∈ F, dist (G s + c i s) x < δ / 4 :=
    (Filter.eventually_all_finset F).2 fun i hi =>
      (Metric.tendsto_nhds.1 (h1 i (hF hi))) _ (by positivity)
  filter_upwards [ev, hB F hF] with s e1 e2
  have hp : ∀ i ∈ F, ‖G s - x‖ ^ 2 ≤ 2 * ‖c i s‖ ^ 2 + δ ^ 2 / 8 := by
    intro i hi
    have h3 : ‖G s - x‖ ≤ ‖c i s‖ + δ / 4 := by
      have h4 : G s - x = (G s + c i s - x) - c i s := by ring
      have h5 := e1 i hi
      rw [dist_eq_norm] at h5
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have h6 : ‖G s - x‖ ^ 2 ≤ (‖c i s‖ + δ / 4) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖c i s‖ - δ / 4)]
  have hsum := Finset.sum_le_sum hp
  rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hc,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hB' := le_abs_self B
  have h7 : (N : ℝ) * ‖G s - x‖ ^ 2 < N * δ ^ 2 := by nlinarith
  have h8 : ‖G s - x‖ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left h7 hN0.le
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le h8

end CyclicBaseChange.A.DirichletMeanBessel
namespace CyclicBaseChange.A
open DirichletMeanBessel

theorem besselInequality_holds : Bes := by
  intro ι q g ψ m D hq hg h1 hψ hgram hm
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, {i | m i = x}.Infinite := by
    by_contra h
    have hf : (⋃ x ∈ D, {i | m i = x}).Finite :=
      D.finite_toSet.biUnion fun x hx => Set.not_infinite.1 fun hi => h ⟨x, hx, hi⟩
    refine Set.infinite_univ (hf.subset fun i _ => ?_)
    simp only [Set.mem_iUnion]
    exact ⟨m i, (hm i).1, rfl⟩
  refine ⟨x, hxD, ?_⟩
  obtain ⟨C, hC⟩ := bdd_all hg
  choose K hK using fun i => bdd_all (hψ i)
  let L : ℝ → ℝ := fun s => Real.log (s - 1)⁻¹
  let w : ℝ → ι → ℝ := fun s v => q v ^ (-s) / L s
  have near : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s ∧ 0 < L s := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
    refine ⟨hs.1, Real.log_pos ?_⟩
    exact (one_lt_inv₀ (by linarith [hs.1])).2 (by linarith [hs.2])
  have hw : ∀ s, 0 < L s → ∀ v, 0 ≤ w s v := fun s hL v =>
    div_nonneg (Real.rpow_nonneg (by linarith [hq.1 v]) _) hL.le
  have hsum : ∀ s, 1 < s → Summable (w s) := fun s hs => (hq.2 s hs).div_const _
  have conv : ∀ (f : ι → ℂ) (s : ℝ), (∑' v, f v * ((q v ^ (-s) : ℝ) : ℂ)) / (Real.log (s - 1)⁻¹ : ℝ)
      = ∑' v, f v * (w s v : ℂ) := by
    intro f s
    rw [← tsum_div_const]
    refine tsum_congr fun v => ?_
    simp only [w, L]
    push_cast
    ring
  have sm : ∀ (f : ι → ℂ) (B : ℝ), (∀ v, ‖f v‖ ≤ B) → ∀ s, 1 < s → 0 < L s →
      Summable fun v => f v * (w s v : ℂ) := by
    intro f B hB s hs hL
    refine Summable.of_norm_bounded (g := fun v => B * w s v) ((hsum s hs).mul_left _) fun v => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw s hL v)]
    exact mul_le_mul_of_nonneg_right (hB v) (hw s hL v)
  refine lim_abs (fun s => (∑' v, g v * ((q v ^ (-s) : ℝ) : ℂ)) / (Real.log (s - 1)⁻¹ : ℝ))
    (fun i s => ∑' v, ψ i v * g v * (w s v : ℂ)) x {i | m i = x} hx (2 * (C ^ 2 * 2)) ?_ ?_
  · intro i hi
    have h2 : Tendsto _ _ _ := (hm i).2
    rw [show m i = x from hi] at h2
    refine h2.congr' ?_
    filter_upwards [near] with s hs
    rw [conv, conv, ← (sm g C hC s hs.1 hs.2).tsum_add
      (sm (fun v => ψ i v * g v) (K i * C) (fun v => ?_) s hs.1 hs.2)]
    · refine tsum_congr fun v => ?_
      ring
    · rw [norm_mul]
      exact mul_le_mul (hK i v) (hC v) (norm_nonneg _) ((norm_nonneg _).trans (hK i v))
  · intro F _
    set e : ℝ := 1 / (2 * ((F.card : ℝ) + 1)) with he
    have he0 : 0 < e := by positivity
    have heF : e * F.card ≤ 1 / 2 := by
      rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have ev : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ i ∈ F, ∀ j ∈ F,
        ‖(∑' v, ψ i v * conj (ψ j v) * (w s v : ℂ)) - (if i = j then 1 else 0)‖ ≤ e := by
      refine (Filter.eventually_all_finset F).2 fun i _ => (Filter.eventually_all_finset F).2 fun j _ => ?_
      have h2 : Tendsto _ _ _ := hgram i j
      filter_upwards [(Metric.tendsto_nhds.1 h2) e he0] with s hs
      rw [conv, dist_eq_norm] at hs
      exact hs.le
    have ev1 : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∑' v, w s v ≤ 2 := by
      have h2 : Tendsto _ _ _ := h1
      filter_upwards [(Metric.tendsto_nhds.1 h2) 1 one_pos] with s hs
      rw [conv, dist_eq_norm] at hs
      have h3 : ∑' v, (1 : ℂ) * (w s v : ℂ) = ((∑' v, w s v : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr fun v => one_mul _
      rw [h3] at hs
      have h4 := (Complex.abs_re_le_norm _).trans hs.le
      rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at h4
      linarith [(abs_le.1 h4).2]
    filter_upwards [near, ev, ev1] with s hs g1 g2
    refine (fix (w s) (hw s hs.2) (hsum s hs.1) g C hC ψ K hK F e he0.le heF g1).trans ?_
    have : C ^ 2 * ∑' v, w s v ≤ C ^ 2 * 2 := mul_le_mul_of_nonneg_left g2 (by positivity)
    linarith

end CyclicBaseChange.A
end
end
section
open Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A.QuadraticCMBaseChange
theorem pt_nonneg {κ : Type} (J : Finset κ) (ψ : κ → ℂ) (t₁ t₂ : ℂ) (C : ℝ)
    (hs : ∀ i ∈ J, ψ i = 1 ∨ ψ i = -1) (hb : ‖t₂‖ ≤ C) (he : ∀ i ∈ J, ψ i * t₁ = t₂) :
    0 ≤ (((C : ℂ) ^ 2) * (∑ p ∈ J ×ˢ J, ψ p.1 * conj (ψ p.2)) + (-((J.card : ℂ) ^ 2)) * (t₂ * conj t₂)).re := by
  have e : (∑ p ∈ J ×ˢ J, ψ p.1 * conj (ψ p.2)) = ((Complex.normSq (∑ i ∈ J, ψ i) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, Finset.sum_product, map_sum, Finset.sum_mul_sum]
  rw [e, Complex.mul_conj]
  by_cases h0 : t₂ = 0
  · subst h0
    simp only [map_zero, mul_zero, add_zero, Complex.ofReal_zero]
    have : ((C : ℂ) ^ 2 * ((Complex.normSq (∑ i ∈ J, ψ i) : ℝ) : ℂ)) = ((C ^ 2 * Complex.normSq (∑ i ∈ J, ψ i) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
    exact mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi⟩
  · simp
  have ht : t₁ ≠ 0 := fun c => h0 (by rw [← he i₀ hi, c, mul_zero])
  have hc : ∀ i ∈ J, ψ i = ψ i₀ := fun i m => mul_right_cancel₀ ht ((he i m).trans (he i₀ hi).symm)
  have hS : (∑ i ∈ J, ψ i) = (J.card : ℂ) * ψ i₀ := by
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have h1 : Complex.normSq (ψ i₀) = 1 := by
    rcases hs i₀ hi with h | h <;> simp [h]
  have h2 : Complex.normSq (∑ i ∈ J, ψ i) = (J.card : ℝ) ^ 2 := by
    rw [hS, Complex.normSq_mul, h1, Complex.normSq_natCast]; ring
  rw [h2]
  have h3 : Complex.normSq t₂ ≤ C ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have : ((C : ℂ) ^ 2 * ((((J.card : ℝ) ^ 2 : ℝ)) : ℂ) + -((J.card : ℂ) ^ 2) * ((Complex.normSq t₂ : ℝ) : ℂ))
      = (((J.card : ℝ) ^ 2 * (C ^ 2 - Complex.normSq t₂) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 h3)
theorem card_le {ι κ : Type} (q : ι → ℝ) (hq : IsSummableNormSystem q) (M : DirichletMeanRules₂) (J : Finset κ) (ψ : κ → ι → ℂ) (t₁ t₂ : ι → ℂ) (C : ℝ)
    (hs : ∀ i ∈ J, ∀ᶠ v in cofinite, ψ i v = 1 ∨ ψ i v = -1)
    (ho : ∀ i ∈ J, ∀ j ∈ J, Mean q (fun v => ψ i v * conj (ψ j v)) (if i = j then 1 else 0))
    (hb : ∀ᶠ v in cofinite, ‖t₂ v‖ ≤ C) (he : ∀ i ∈ J, ∀ᶠ v in cofinite, ψ i v * t₁ v = t₂ v)
    (h1 : Mean q (fun v => t₂ v * conj (t₂ v)) 1) : (J.card : ℝ) ≤ C ^ 2 := by
  obtain ⟨-, m2, m3, -, -, m6, m7, -⟩ := M ι q hq
  have hs' : ∀ᶠ v in cofinite, ∀ i ∈ J, ψ i v = 1 ∨ ψ i v = -1 := (Filter.eventually_all_finset J).2 hs
  have he' : ∀ᶠ v in cofinite, ∀ i ∈ J, ψ i v * t₁ v = t₂ v := (Filter.eventually_all_finset J).2 he
  have n1 : ∀ z : ℂ, (z = 1 ∨ z = -1) → ‖z‖ = 1 := fun z h => by rcases h with h | h <;> simp [h]
  have bd : ∀ i ∈ J, ∀ j ∈ J, Bdd fun v => ψ i v * conj (ψ j v) := fun i hi j hj =>
    ⟨1, by
      filter_upwards [hs'] with v h
      rw [norm_mul, Complex.norm_conj, n1 _ (h i hi), n1 _ (h j hj), one_mul]⟩
  have hP : Mean q (fun v => ∑ p ∈ J ×ˢ J, ψ p.1 v * conj (ψ p.2 v)) (J.card : ℂ) := by
    have := m7 (κ × κ) (J ×ˢ J).val (fun p v => ψ p.1 v * conj (ψ p.2 v)) (fun p => if p.1 = p.2 then 1 else 0)
      (fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_product.1 hp
        exact ⟨bd _ a _ b, ho _ a _ b⟩)
    have e : ((J ×ˢ J).val.map fun p : κ × κ => if p.1 = p.2 then (1 : ℂ) else 0).sum = (J.card : ℂ) := by
      change ∑ p ∈ J ×ˢ J, (if p.1 = p.2 then (1 : ℂ) else 0) = _
      rw [Finset.sum_product]
      simp
    rw [e] at this
    exact this
  have bP : Bdd fun v => ∑ p ∈ J ×ˢ J, ψ p.1 v * conj (ψ p.2 v) := ⟨((J ×ˢ J).card : ℝ), by
    filter_upwards [hs'] with v h
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun p hp => ?_).trans (by simp)
    obtain ⟨a, b⟩ := Finset.mem_product.1 hp
    rw [norm_mul, Complex.norm_conj, n1 _ (h _ a), n1 _ (h _ b), one_mul]⟩
  have bg : Bdd fun v => t₂ v * conj (t₂ v) := ⟨C * C, by
    filter_upwards [hb] with v h
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul h h (norm_nonneg _) ((norm_nonneg _).trans h)⟩
  have cb : ∀ (c : ℂ) (f : ι → ℂ), Bdd f → Bdd fun v => c * f v := fun c f ⟨D, h⟩ => ⟨‖c‖ * D, by
    filter_upwards [h] with v hv
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)⟩
  have hF := m2 _ _ _ _ (cb ((C : ℂ) ^ 2) _ bP) (cb (-((J.card : ℂ) ^ 2)) _ bg) (m3 _ _ ((C : ℂ) ^ 2) hP) (m3 _ _ (-((J.card : ℂ) ^ 2)) h1)
  have bF : Bdd fun v => ((C : ℂ) ^ 2) * (∑ p ∈ J ×ˢ J, ψ p.1 v * conj (ψ p.2 v)) + (-((J.card : ℂ) ^ 2)) * (t₂ v * conj (t₂ v)) := by
    obtain ⟨D, h⟩ := cb ((C : ℂ) ^ 2) _ bP
    obtain ⟨D', h'⟩ := cb (-((J.card : ℂ) ^ 2)) _ bg
    exact ⟨D + D', by
      filter_upwards [h, h'] with v a b
      exact (norm_add_le _ _).trans (add_le_add a b)⟩
  have p := m6 _ _ bF (by
    filter_upwards [hs', he', hb] with v a b c
    exact pt_nonneg J (fun i => ψ i v) (t₁ v) (t₂ v) C a c b) hF
  have e : (((C : ℂ) ^ 2 * (J.card : ℂ) + -((J.card : ℂ) ^ 2) * 1) : ℂ) = (((C ^ 2 * J.card - (J.card : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.ofReal_re] at p
  rcases Nat.eq_zero_or_pos J.card with h0 | h0
  · rw [h0]; simpa using sq_nonneg C
  · have h0' : (0 : ℝ) < J.card := by exact_mod_cast h0
    have : (J.card : ℝ) * (C ^ 2 - J.card) ≥ 0 := by nlinarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this h0')
theorem singleton_of_pairing_self_eq_one {α : Type} (A : Multiset α) (h : (A.map fun a => A.count a).sum = 1) : ∃ a, A = {a} := by
  have h1 : Multiset.card A ≤ 1 := by
    have := Multiset.card_nsmul_le_sum (s := A.map fun a => A.count a) (a := 1) (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      exact Multiset.one_le_count_iff_mem.2 ha)
    simpa [h] using this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h0
  · rw [Multiset.card_eq_zero.1 h0] at h; simp at h
  · exact Multiset.card_eq_one.1 h0
end CyclicBaseChange.A.QuadraticCMBaseChange
end
end
section
open Filter Topology Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentMonomialIdentities

def chi (a : ℝ) : Multiplicative ℝ →* ℝ :=
  { toFun := fun y => Real.exp (a * Multiplicative.toAdd y)
    map_one' := by simp
    map_mul' := fun x y => by simp [mul_add, Real.exp_add] }

theorem chi_inj : Function.Injective chi := by
  intro a b h
  have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  simpa [chi] using this

theorem sum_count {A : Multiset ℝ} {S : Finset ℝ} (hS : A.toFinset ⊆ S) (f : ℝ → ℝ) :
    (A.map f).sum = ∑ a ∈ S, (A.count a : ℝ) * f a := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset hS fun a _ ha => ?_
  have : A.count a = 0 := Multiset.count_eq_zero.2 (by simpa using ha)
  simp [this]

theorem multiset_eq_of_sum_exp_eq (A B : Multiset ℝ)
    (h : ∀ y : ℝ, (A.map fun a => Real.exp (a * y)).sum = (B.map fun a => Real.exp (a * y)).sum) : A = B := by
  have hl := linearIndependent_monoidHom (Multiplicative ℝ) ℝ
  have hl2 : LinearIndependent ℝ (fun a : ℝ => ((chi a : Multiplicative ℝ →* ℝ) : Multiplicative ℝ → ℝ)) :=
    hl.comp chi chi_inj
  have hA : A.toFinset ⊆ A.toFinset ∪ B.toFinset := Finset.subset_union_left
  have hB : B.toFinset ⊆ A.toFinset ∪ B.toFinset := Finset.subset_union_right
  have key : ∑ a ∈ A.toFinset ∪ B.toFinset, ((A.count a : ℝ) - B.count a) •
      ((chi a : Multiplicative ℝ →* ℝ) : Multiplicative ℝ → ℝ) = 0 := by
    funext y
    have := h (Multiplicative.toAdd y)
    rw [sum_count hA, sum_count hB] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    simpa [chi, sub_eq_zero] using this
  have h3 := linearIndependent_iff'.1 hl2 _ _ key
  ext a
  by_cases ha : a ∈ A.toFinset ∪ B.toFinset
  · have := h3 a ha
    exact_mod_cast sub_eq_zero.1 this
  · have h1 : a ∉ A := fun hh => ha (hA (by simpa using hh))
    have h2 : a ∉ B := fun hh => ha (hB (by simpa using hh))
    rw [Multiset.count_eq_zero.2 h1, Multiset.count_eq_zero.2 h2]

theorem perm_of_map {n : ℕ} {α : Type} (f g : Fin n → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : Perm (Fin n), ∀ i, g (σ i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem ext_inj {n : ℕ} {a b : Fin 4 → Fin n} (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ s : Perm (Fin n), ∀ k, s (a k) = b k := by
  refine ⟨((Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective b hb)).extendSubtype, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self k)]
  have : (Equiv.ofInjective a ha).symm ⟨a k, Set.mem_range_self k⟩ = k :=
    Equiv.ofInjective_symm_apply ha k
  simp [this]

theorem injective_vec_four {n : ℕ} {a b c d : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem gap {κ : Type} (s : Finset κ) (g : κ → ℝ) (M : ℝ) (h : ∀ j ∈ s, g j < M) :
    ∃ M', M' < M ∧ ∀ j ∈ s, g j ≤ M' := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M - 1, by linarith, by simp⟩
  | insert a s _ ih =>
    obtain ⟨M', h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨max M' (g a), max_lt h1 (h a (Finset.mem_insert_self _ _)), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact le_max_right _ _
    · exact (h2 j hj).trans (le_max_left _ _)

theorem pow_le_of {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : ∀ k : ℕ, a ^ (k + 1) ≤ C * b ^ (k + 1)) : a ≤ b := by
  by_contra hc
  push Not at hc
  have hr : 1 < a / b := (one_lt_div hb).2 hc
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hr
  have h1 : (a / b) ^ k ≤ (a / b) ^ (k + 1) := pow_le_pow_right₀ hr.le (Nat.le_succ k)
  have h2 : C < (a / b) ^ (k + 1) := hk.trans_le h1
  rw [div_pow, lt_div_iff₀ (by positivity)] at h2
  exact absurd (h k) (not_le.2 h2)

variable {ι : Type} {q : ι → ℝ}

theorem not_sum (hP : CyclicBaseChange.A.IsSummableNormSystem q) (hM : CyclicBaseChange.A.Mean q (fun _ => 1) 1)
    (h : Summable fun p => q p ^ (-1 : ℝ)) : False := by
  have hlog : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop := by
    refine Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.2 (show (1 : ℝ) < s from hs)
  have h0 : Tendsto (fun s : ℝ => (∑' v, (1 : ℂ) * ((q v ^ (-s) : ℝ) : ℂ)) / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlog.const_div_atTop (∑' p, q p ^ (-1 : ℝ)))
    filter_upwards [hlog.eventually_gt_atTop 0, self_mem_nhdsWithin] with s hs hs1
    have hs1' : (1 : ℝ) < s := hs1
    have e : (∑' v, (1 : ℂ) * ((q v ^ (-s) : ℝ) : ℂ)) = ((∑' v, q v ^ (-s) : ℝ) : ℂ) := by
      simp only [one_mul]
      exact (Complex.ofReal_tsum _).symm
    have h1 : ∑' v, q v ^ (-s) ≤ ∑' p, q p ^ (-1 : ℝ) :=
      (hP.2 s hs1').tsum_le_tsum (fun v => Real.rpow_le_rpow_of_exponent_le
        (by linarith [hP.1 v]) (by linarith)) h
    have h2 : 0 ≤ ∑' v, q v ^ (-s) :=
      tsum_nonneg fun v => Real.rpow_nonneg (by linarith [hP.1 v]) _
    rw [e, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h2, Real.norm_of_nonneg hs.le]
    exact div_le_div_of_nonneg_right h1 hs.le
  exact one_ne_zero (tendsto_nhds_unique hM h0)

theorem no_single {n : ℕ} (t : ι → Fin n → ℂ) {M M' : ℝ} (hP : CyclicBaseChange.A.IsSummableNormSystem q) (hM : CyclicBaseChange.A.Mean q (fun _ => 1) 1)
    (hS : Summable fun p => ‖∑ i, t p i‖ ^ 2 * q p ^ (-(1 + M))) (hM0 : 0 < M) (hlt : M' < M)
    (h : ∀ p, ∃ i, ‖t p i‖ = q p ^ M ∧ ∀ j, j ≠ i → ‖t p j‖ ≤ q p ^ M') : False := by
  have hq : ∀ p, 1 ≤ q p := fun p => by linarith [hP.1 p]
  have hq0 : ∀ p, 0 < q p := fun p => by linarith [hP.1 p]
  have hd : 0 < M - M' := sub_pos.2 hlt
  have hu : Tendsto (fun p => q p ^ (-(2 : ℝ))) cofinite (𝓝 0) := (hP.2 2 (by norm_num)).tendsto_cofinite_zero
  have hv : Tendsto (fun p => q p ^ (-(M - M'))) cofinite (𝓝 0) := by
    have h1 := hu.rpow_const (p := (M - M') / 2) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h1
    refine h1.congr fun p => ?_
    rw [← Real.rpow_mul (hq0 p).le]
    congr 1
    ring
  have hw : Tendsto (fun p => q p ^ (-(M - M')) * (n : ℝ)) cofinite (𝓝 0) := by
    simpa using hv.mul_const (n : ℝ)
  have hev := hw.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  refine not_sum hP hM (Summable.of_norm_bounded_eventually (hS.mul_left 4) ?_)
  filter_upwards [hev] with p hp
  have hp' : q p ^ (-(M - M')) * (n : ℝ) < 1 / 2 := hp
  obtain ⟨i, hi, hj⟩ := h p
  have hQ : 0 < q p ^ M := Real.rpow_pos_of_pos (hq0 p) _
  have h1 : ‖∑ j ∈ Finset.univ.erase i, t p j‖ ≤ (n : ℝ) * q p ^ M' := by
    have h2 := norm_sum_le_of_le (Finset.univ.erase i) (f := t p) (n := fun _ => q p ^ M')
      (fun j hj' => hj j (Finset.ne_of_mem_erase hj'))
    have h3 : ((Finset.univ.erase i).card : ℝ) ≤ n := by
      have : (Finset.univ.erase i).card ≤ n := by
        simpa using Finset.card_le_card (Finset.erase_subset i (Finset.univ : Finset (Fin n)))
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (hq0 p).le _))
  have h4 : q p ^ M' = q p ^ M * q p ^ (-(M - M')) := by
    rw [← Real.rpow_add (hq0 p)]
    congr 1
    ring
  have h5 : q p ^ M / 2 ≤ ‖∑ i, t p i‖ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h6 := norm_sub_le_norm_add (t p i) (∑ j ∈ Finset.univ.erase i, t p j)
    have h7 : (n : ℝ) * q p ^ M' ≤ q p ^ M / 2 := by
      rw [h4]
      nlinarith
    rw [hi] at h6
    linarith
  have h8 : q p ^ (-1 : ℝ) ≤ (q p ^ M) ^ 2 * q p ^ (-(1 + M)) := by
    rw [pow_two, ← Real.rpow_add (hq0 p), ← Real.rpow_add (hq0 p)]
    exact Real.rpow_le_rpow_of_exponent_le (hq p) (by linarith)
  have h9 : (q p ^ M / 2) ^ 2 ≤ ‖∑ i, t p i‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h10 : 0 ≤ q p ^ (-(1 + M)) := Real.rpow_nonneg (hq0 p).le _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hq0 p).le _)]
  have h11 := mul_le_mul_of_nonneg_right h9 h10
  nlinarith

end LaurentMonomialIdentities
end SchurFunctorLifts
end
end
