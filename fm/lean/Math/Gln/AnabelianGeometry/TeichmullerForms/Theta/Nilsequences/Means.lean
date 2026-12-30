import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.UniformLimits

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {Γ Γ' 𝕜 𝕜' I X : Type*} [RCLike 𝕜] [RCLike 𝕜'] {f g : Γ → 𝕜} {c d : 𝕜} {ε δ : ℝ}

namespace Sample
variable (A : Sample Γ)

theorem avg_eq (f : Γ → 𝕜) : A.avg f = (∑ i, f (A.pt i)) / Fintype.card A.ι :=
  Fintype.expect_eq_sum_div_card _

@[simp] theorem avg_const (c : 𝕜) : A.avg (fun _ => c) = c := Fintype.expect_const c

theorem avg_add (f g : Γ → 𝕜) : A.avg (fun y => f y + g y) = A.avg f + A.avg g := Finset.expect_add_distrib ..

theorem avg_sub (f g : Γ → 𝕜) : A.avg (fun y => f y - g y) = A.avg f - A.avg g := Finset.expect_sub_distrib ..

theorem avg_const_mul (c : 𝕜) (f : Γ → 𝕜) : A.avg (fun y => c * f y) = c * A.avg f := (Finset.mul_expect ..).symm

theorem avg_mul_const (c : 𝕜) (f : Γ → 𝕜) : A.avg (fun y => f y * c) = A.avg f * c := (Finset.expect_mul ..).symm

theorem avg_sum (s : Finset I) (f : I → Γ → 𝕜) : A.avg (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, A.avg (f i) :=
  Finset.expect_sum_comm ..

theorem avg_comm (B : Sample Γ') (f : Γ → Γ' → 𝕜) :
    A.avg (fun a => B.avg (f a)) = B.avg fun b => A.avg (f · b) := Finset.expect_comm ..

theorem map_avg {M : Type*} [FunLike M 𝕜 𝕜'] [AddMonoidHomClass M 𝕜 𝕜'] (L : M) (f : Γ → 𝕜) :
    L (A.avg f) = A.avg fun y => L (f y) := by
  simp only [avg, Finset.expect, map_nnrat_smul, map_sum]

theorem avg_mono {f g : Γ → ℝ} (h : ∀ i, f (A.pt i) ≤ g (A.pt i)) : A.avg f ≤ A.avg g :=
  Finset.expect_le_expect fun i _ => h i

theorem avg_le {f : Γ → ℝ} {C : ℝ} (h : ∀ i, f (A.pt i) ≤ C) : A.avg f ≤ C :=
  (A.avg_mono (g := fun _ => C) h).trans_eq (A.avg_const C)

theorem le_avg {f : Γ → ℝ} {C : ℝ} (h : ∀ i, C ≤ f (A.pt i)) : C ≤ A.avg f :=
  (A.avg_const C).ge.trans (A.avg_mono h)

theorem norm_avg (f : Γ → 𝕜) : ‖A.avg f‖ ≤ A.avg fun y => ‖f y‖ := RCLike.norm_expect_le (K := 𝕜)

theorem norm_avg_le {C : ℝ} (h : ∀ i, ‖f (A.pt i)‖ ≤ C) : ‖A.avg f‖ ≤ C := (A.norm_avg f).trans (A.avg_le h)

theorem norm_avg_sub_le (h : ∀ i, ‖f (A.pt i) - c‖ ≤ ε) : ‖A.avg f - c‖ ≤ ε := by
  simpa [avg_sub] using A.norm_avg_le (f := fun y => f y - c) h

theorem measurable_avg [MeasurableSpace X] {G : X → Γ → 𝕜} (h : ∀ y, Measurable (G · y)) :
    Measurable fun x => A.avg (G x) := by
  simp only [avg_eq]
  exact (Finset.measurable_sum _ fun i _ => h _).div_const _

theorem integrable_avg [MeasurableSpace X] {μ : Measure X} {G : X → Γ → 𝕜} (h : ∀ y, Integrable (G · y) μ) :
    Integrable (fun x => A.avg (G x)) μ := by
  simp only [avg_eq]
  exact (integrable_finsetSum _ fun i _ => h _).div_const _

theorem avg_integral [MeasurableSpace X] {μ : Measure X} {G : X → Γ → 𝕜} (h : ∀ y, Integrable (G · y) μ) :
    A.avg (fun y => ∫ x, G x y ∂μ) = ∫ x, A.avg (G x) ∂μ := by
  simp only [avg_eq, integral_div, integral_finsetSum _ fun i _ => h (A.pt i)]

def map (φ : Γ → Γ') : Sample Γ' := ⟨A.ι, fun i => φ (A.pt i)⟩

@[simp] theorem avg_map (φ : Γ → Γ') (f : Γ' → 𝕜) : (A.map φ).avg f = A.avg fun y => f (φ y) := rfl

variable [AddCommGroup Γ]

def conv (B : Sample Γ) : Sample Γ := ⟨A.ι × B.ι, fun i => A.pt i.1 + B.pt i.2⟩

theorem avg_conv (B : Sample Γ) (f : Γ → 𝕜) : (A.conv B).avg f = A.avg fun a => B.avg fun b => f (a + b) :=
  Finset.expect_product Finset.univ Finset.univ fun i : A.ι × B.ι => f (A.pt i.1 + B.pt i.2)

def Approx (f : Γ → 𝕜) (c : 𝕜) (ε : ℝ) : Prop := ∀ y, ‖A.avg (fun a => f (y + a)) - c‖ ≤ ε

variable {A}

theorem Approx.conv_left (h : A.Approx f c ε) (B : Sample Γ) : (B.conv A).Approx f c ε := fun y => by
  rw [avg_conv]
  exact B.norm_avg_sub_le fun i => by simpa only [add_assoc] using h (y + B.pt i)

theorem Approx.conv_right (h : A.Approx f c ε) (B : Sample Γ) : (A.conv B).Approx f c ε := fun y => by
  rw [avg_conv, avg_comm]
  exact B.norm_avg_sub_le fun i => by simpa only [add_assoc, add_comm (B.pt i)] using h (y + B.pt i)

theorem Approx.norm_sub_le {B : Sample Γ} (h : A.Approx f c ε) (h' : B.Approx f d δ) : ‖d - c‖ ≤ ε + δ := by
  simpa using norm_sub_le_of_le (h.conv_right B 0) (h'.conv_left A 0)

theorem Approx.of_norm_sub_le (h : A.Approx f c ε) (h' : ∀ y, ‖g y - f y‖ ≤ δ) : A.Approx g c (δ + ε) := fun y => by
  simpa [avg_sub] using norm_add_le_of_le (A.norm_avg_le (f := fun a => g (y + a) - f (y + a)) fun _ => h' _) (h y)

end Sample

theorem Bounded.integrable [MeasurableSpace X] {f : X → 𝕜} (hb : Bounded f) (hm : Measurable f) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable f μ :=
  .of_bound hm.aestronglyMeasurable _ (.of_forall hb.le_supNorm)

section means
variable [AddCommGroup Γ] [AddCommGroup Γ']

theorem HasMean.exists_approx {g : Γ → 𝕜'} {d : 𝕜'} (hf : HasMean f c) (hg : HasMean g d) (hε : 0 < ε) :
    ∃ A : Sample Γ, A.Approx f c ε ∧ A.Approx g d ε :=
  let ⟨A, hA⟩ := hf ε hε
  let ⟨B, hB⟩ := hg ε hε
  ⟨A.conv B, .conv_right hA B, .conv_left hB A⟩

theorem HasMean.unique (hf : HasMean f c) (hg : HasMean f d) : c = d :=
  eq_of_forall_dist_le fun ε hε => by
    obtain ⟨A, h₁, h₂⟩ := hf.exists_approx hg (half_pos hε)
    simpa [dist_eq_norm] using h₂.norm_sub_le h₁

theorem HasMean.hasMean (hf : HasMean f c) : HasMean f (mean f) := Classical.epsilon_spec ⟨c, hf⟩

theorem HasMean.mean_eq (hf : HasMean f c) : mean f = c := hf.hasMean.unique hf

theorem HasMean.congr (hf : HasMean f c) (h : ∀ y, f y = g y) (h' : c = d) : HasMean g d := funext h ▸ h' ▸ hf

theorem hasMean_const (c : 𝕜) : HasMean (fun _ : Γ => c) c :=
  fun _ hε => ⟨⟨Unit, 0⟩, fun _ => by simpa using hε.le⟩

theorem HasMean.add (hf : HasMean f c) (hg : HasMean g d) : HasMean (fun y => f y + g y) (c + d) := fun ε hε =>
  let ⟨A, h₁, h₂⟩ := hf.exists_approx hg (half_pos hε)
  ⟨A, fun y => by simpa [Sample.avg_add, add_sub_add_comm] using norm_add_le_of_le (h₁ y) (h₂ y)⟩

theorem HasMean.map (hf : HasMean f c) (L : 𝕜 →L[ℝ] 𝕜') : HasMean (fun y => L (f y)) (L c) := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε ‖L‖
  obtain ⟨A, hA⟩ := hf δ hδ
  exact ⟨A, fun y => by rw [← A.map_avg L, ← map_sub]; exact (L.le_opNorm_of_le (hA y)).trans h.le⟩

theorem HasMean.const_mul (hf : HasMean f c) (d : 𝕜) : HasMean (fun y => d * f y) (d * c) :=
  hf.map (.mul ℝ 𝕜 d)

theorem HasMean.star (hf : HasMean f c) : HasMean (fun y => conj (f y)) (conj c) :=
  hf.map (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap

theorem HasMean.sub (hf : HasMean f c) (hg : HasMean g d) : HasMean (fun y => f y - g y) (c - d) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem HasMean.sum {s : Finset I} {f : I → Γ → 𝕜} {c : I → 𝕜} (h : ∀ i ∈ s, HasMean (f i) (c i)) :
    HasMean (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact hasMean_const 0
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem HasMean.norm_le {g : Γ → ℝ} {d : ℝ} (hf : HasMean f c) (hg : HasMean g d) (h : ∀ y, ‖f y‖ ≤ g y) :
    ‖c‖ ≤ d := le_of_forall_pos_le_add fun ε hε => by
  obtain ⟨A, h₁, h₂⟩ := hf.exists_approx hg (half_pos hε)
  have h₃ := norm_sub_le_of_le ((A.norm_avg fun a => f (0 + a)).trans
    (A.avg_mono (g := fun a => g (0 + a)) fun _ => h _)) (h₁ 0)
  rw [sub_sub_cancel] at h₃
  linarith [(Real.le_norm_self _).trans (h₂ 0)]

theorem HasMean.le {f g : Γ → ℝ} {c d : ℝ} (hf : HasMean f c) (hg : HasMean g d) (h : ∀ y, f y ≤ g y) : c ≤ d := by
  simpa using (hasMean_const (0 : ℝ)).norm_le (hg.sub hf) (by simpa)

theorem HasMean.translate (hf : HasMean f c) (a : Γ) : HasMean (fun y => f (y + a)) c := fun ε hε =>
  let ⟨A, h⟩ := hf ε hε; ⟨A, fun y => by simpa only [add_right_comm y a] using h (y + a)⟩

theorem hasMean_comp_iff (φ : Γ' →+ Γ) (hφ : Function.Surjective φ) :
    HasMean (fun y => f (φ y)) c ↔ HasMean f c := by
  refine forall₂_congr fun ε _ => ⟨fun ⟨A, h⟩ => ⟨A.map φ, hφ.forall.2 fun y => by simpa using h y⟩, fun ⟨A, h⟩ => ?_⟩
  choose s hs using hφ
  exact ⟨A.map s, fun y => by simpa [hs] using h (φ y)⟩

theorem HasMean.pi {I : Type} [Fintype I] {f : I → Γ → 𝕜} {c : I → 𝕜} (h : ∀ i, HasMean (f i) (c i)) :
    HasMean (fun y : I → Γ => ∏ i, f i (y i)) (∏ i, c i) := fun ε hε => by
  classical
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 (by fun_prop : Continuous fun c : I → 𝕜 => ∏ i, c i) c ε hε
  choose A hA using fun i => h i _ (half_pos hδ)
  refine ⟨⟨∀ i, (A i).ι, fun k i => (A i).pt (k i)⟩, fun y => ?_⟩
  have := hc (fun i => (A i).avg fun a => f i (y i + a))
    ((dist_pi_lt_iff hδ).2 fun i => (dist_eq_norm _ _).trans_lt ((hA i _).trans_lt (half_lt_self hδ)))
  simpa [dist_eq_norm, Sample.avg_eq, Fintype.prod_sum] using this.le

theorem HasMean.tendsto_expect (hf : HasMean f c) {l : Filter I} {H : I → Finset Γ}
    (hne : ∀ i, (H i).Nonempty) (hH : ∀ a, ∀ᶠ i in l, ∀ y ∈ H i, y + a ∈ H i) :
    Tendsto (fun i => 𝔼 y ∈ H i, f y) l (𝓝 c) := by
  classical
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hf ε hε
  filter_upwards [eventually_all.2 fun k => hH (A.pt k)] with i hi
  have (k : A.ι) : 𝔼 y ∈ H i, f (y + A.pt k) = 𝔼 y ∈ H i, f y := by
    rw [← Finset.expect_image (f := f) (add_left_injective (A.pt k)).injOn, Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 (hi k)) (Finset.card_image_of_injective _ (add_left_injective _)).ge]
  have h := (RCLike.norm_expect_le (K := 𝕜)).trans (Finset.expect_le (hne i) fun y _ => hA y)
  simpa [Finset.expect_sub_distrib, Finset.expect_const (hne i), Sample.avg, Finset.expect_comm (H i), this,
    dist_eq_norm] using h

theorem hasMean_of_approx (h : ∀ ε > 0, ∃ (A : Sample Γ) (c : 𝕜), A.Approx f c ε) : HasMean f (mean f) := by
  choose A c hA using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := c) _
    (fun n m hnm => (dist_eq_norm _ _).trans_le (((hA m).norm_sub_le (hA n)).trans (by gcongr)))
    (add_zero (0 : ℝ) ▸ h0.add h0))
  refine HasMean.hasMean (c := d) fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((h0.add (hd.sub_const d).norm).eventually_le_const (u := ε) (by simpa)).exists
  exact ⟨A n, fun y => by simpa using (norm_add_le_of_le (hA n y) le_rfl).trans hn⟩

theorem IsUniformLimit.hasMean (h : IsUniformLimit (fun g => HasMean g (mean g)) f) : HasMean f (mean f) :=
  hasMean_of_approx fun ε hε =>
    let ⟨_, hg, hd⟩ := h _ (half_pos hε)
    let ⟨A, hA⟩ := hg _ (half_pos hε)
    ⟨A, _, add_halves ε ▸ Sample.Approx.of_norm_sub_le hA hd⟩

theorem hasMean_zero_of_forall (h : ∀ ε > 0, ∃ (g : Γ → ℝ) (d : ℝ), HasMean g d ∧ d ≤ ε ∧ ∀ y, ‖f y‖ ≤ g y) :
    HasMean f 0 := fun ε hε => by
  obtain ⟨g, d, hg, hd, h⟩ := h _ (half_pos hε)
  obtain ⟨A, hA⟩ := hg _ (half_pos hε)
  refine ⟨A, fun y => ?_⟩
  rw [sub_zero]
  linarith [(A.norm_avg fun a => f (y + a)).trans (A.avg_mono (g := fun a => g (y + a)) fun _ => h _),
    (Real.le_norm_self _).trans (hA y)]

theorem HasMean.squeeze {g : Γ → ℝ} (hg : HasMean g 0) (h : ∀ y, ‖f y‖ ≤ g y) : HasMean f 0 :=
  hasMean_zero_of_forall fun _ hε => ⟨g, 0, hg, hε.le, h⟩

theorem mem_conull {s : Set Γ} : s ∈ conull Γ ↔ HasMean (sᶜ.indicator 1) (0 : ℝ) := by
  refine ⟨fun h => ?_, fun h => mem_generate_of_mem h⟩
  induction h with
  | basic h => exact h
  | univ => simpa using hasMean_const (0 : ℝ)
  | @superset s t _ h ih => exact ih.squeeze fun y => by have := @h y; by_cases y ∈ s <;> by_cases y ∈ t <;> simp_all
  | @inter s t _ _ hs ht =>
    exact (add_zero (0 : ℝ) ▸ hs.add ht).squeeze fun y => by by_cases y ∈ s <;> by_cases y ∈ t <;> simp_all

instance conull_neBot : (conull Γ).NeBot :=
  ⟨fun h => one_ne_zero ((hasMean_const (Γ := Γ) (1 : ℝ)).unique
    ((mem_conull.1 (empty_mem_iff_bot.2 h)).congr (by simp) rfl))⟩

theorem map_conull (φ : Γ' →+ Γ) (hφ : Function.Surjective φ) : map φ (conull Γ') = conull Γ :=
  Filter.ext fun s => by rw [mem_map, mem_conull, mem_conull, ← hasMean_comp_iff φ hφ]; rfl

theorem tendsto_add_conull (a : Γ) : Tendsto (· + a) (conull Γ) (conull Γ) :=
  fun _ hs => mem_conull.2 ((mem_conull.1 hs).translate a)

theorem HasMean.tendsto_conull (h : HasMean (fun y => ‖f y‖) 0) : Tendsto f (conull Γ) (𝓝 0) :=
  Metric.tendsto_nhds.2 fun ε hε => mem_conull.2 <| (mul_zero ε⁻¹ ▸ h.const_mul ε⁻¹).squeeze fun y => by
    by_cases hy : ‖f y‖ < ε
    · rw [Set.indicator_of_notMem (by simpa), norm_zero]; positivity
    · rw [Set.indicator_of_mem (by simpa using hy)]; simpa [one_le_inv_mul₀ hε] using hy

theorem Bounded.hasMean_zero (hf : Bounded f) (h : Tendsto f (conull Γ) (𝓝 0)) : HasMean f 0 :=
  hasMean_zero_of_forall fun ε hε =>
    ⟨_, _, ((mem_conull.1 (Metric.tendsto_nhds.1 h ε hε)).const_mul (supNorm f)).add (hasMean_const ε), by simp,
      fun y => by
        by_cases hy : ‖f y‖ < ε
        · rw [Set.indicator_of_notMem (by simpa)]; simpa using hy.le
        · rw [Set.indicator_of_mem (by simpa using hy), Pi.one_apply]; linarith [hf.le_supNorm y]⟩

theorem Bounded.tendsto_conull_iff (hf : Bounded f) :
    Tendsto f (conull Γ) (𝓝 0) ↔ HasMean (fun y => ‖f y‖) 0 :=
  ⟨fun h => hf.norm.hasMean_zero (by simpa using h.norm), HasMean.tendsto_conull⟩

theorem HasMean.of_tendsto (hf : HasMean f c) (hb : Bounded fun y => g y - f y)
    (h : Tendsto (fun y => g y - f y) (conull Γ) (𝓝 0)) : HasMean g c := by
  simpa using hf.add (hb.hasMean_zero h)

end means

section folner
open TopologicalSpace
variable {U : Type*} [NormedAddCommGroup U]

theorem uniformContinuous_of_periodic {E : Type*} [UniformSpace E] {f : U → E}
    (h : ∀ᶠ a in 𝓝 0, Function.Periodic f a) : UniformContinuous f := fun s hs => by
  rw [uniformity_eq_comap_nhds_zero U]
  exact ⟨_, h, fun q hq => mem_uniformity_of_eq (x := f q.1) (y := f q.2) hs (by simpa using (hq q.1).symm)⟩

def folner (U : Type*) [NormedAddCommGroup U] [SeparableSpace U] : ℕ → Sample U
  | 0 => ⟨Unit, 0⟩
  | n + 1 => (folner U n).conv <| (Encodable.decode (α := Σ k, Fin (k + 1) → ℕ) n).elim ⟨Unit, 0⟩
    fun s => ⟨Fin (s.1 + 1), fun i => denseSeq U (s.2 i)⟩

variable [SeparableSpace U] {f : U → 𝕜}

theorem HasMean.eventually_approx (h : HasMean f c) (hf : UniformContinuous f) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (folner U n).Approx f c ε := by
  obtain ⟨A, hA⟩ := h _ (half_pos hε)
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.1 hf _ (half_pos hε)
  choose d hd using fun y => (denseRange_denseSeq U).exists_dist_lt y hδ
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A.ι))
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine eventually_atTop.2 ⟨Encodable.encode (α := Σ k, Fin (k + 1) → ℕ) ⟨k, fun i => d (A.pt (e i))⟩ + 1,
    Nat.le_induction ?_ fun n _ ih => ih.conv_right _⟩
  rw [folner, Encodable.encodek]
  refine .conv_left (fun y => ?_) _
  have := norm_add_le_of_le (A.norm_avg_le (f := fun a => f (y + denseSeq U (d a)) - f (y + a))
    fun i => (dist_eq_norm' _ _).ge.trans (hf (by simpa using hd _)).le) (hA y)
  rwa [Sample.avg_sub, sub_add_sub_cancel, add_halves, Sample.avg,
    ← Fintype.expect_equiv e _ _ fun _ => rfl] at this

theorem hasMean_of_tendsto [AddCommGroup Γ] {f : Γ → 𝕜} (A : ℕ → Sample Γ)
    (h : ∀ y : ℕ → Γ, Tendsto (fun n => (A n).avg fun a => f (y n + a)) atTop (𝓝 c)) : HasMean f c := fun ε hε => by
  by_contra! hn
  choose y hy using fun n => hn (A n)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (h y) ε hε).exists
  exact (hy n).not_gt (by rwa [← dist_eq_norm])

theorem hasMean_iff_folner (hf : UniformContinuous f) :
    HasMean f c ↔ ∀ y : ℕ → U, Tendsto (fun n => (folner U n).avg fun a => f (y n + a)) atTop (𝓝 c) :=
  ⟨fun h _ => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ hε =>
    (h.eventually_approx hf hε).mono fun _ hn => mem_closedBall_iff_norm.2 (hn _), hasMean_of_tendsto _⟩

theorem hasMean_integral [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {G : X → U → 𝕜} {c : X → 𝕜}
    (hm : ∀ y, Measurable (G · y)) (hb : ∃ C, ∀ x y, ‖G x y‖ ≤ C) (hu : ∀ x, UniformContinuous (G x))
    (h : ∀ x, HasMean (G x) (c x)) : Measurable c ∧ HasMean (fun y => ∫ x, G x y ∂μ) (∫ x, c x ∂μ) := by
  obtain ⟨C, hC⟩ := hb
  have ht (y x) := (hasMean_iff_folner (hu x)).1 (h x) y
  have hm' (n y) := (folner U n).measurable_avg (G := fun x a => G x (y + a)) fun _ => hm _
  refine ⟨measurable_of_tendsto_metrizable (hm' · 0) (tendsto_pi_nhds.2 (ht 0)),
    hasMean_of_tendsto (folner U) fun y => ?_⟩
  exact (tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => C) (fun n => (hm' n (y n)).aestronglyMeasurable)
    (integrable_const C) (fun n => .of_forall fun x => Sample.norm_avg_le _ fun _ => hC _ _)
    (.of_forall (ht y))).congr fun n =>
      (Sample.avg_integral _ fun _ => Bounded.integrable ⟨C, (hC · _)⟩ (hm _) μ).symm

end folner

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
