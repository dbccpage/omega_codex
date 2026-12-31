import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil
open scoped BigOperators

section group
variable {Γ Γ' : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] {f g : Γ → ℝ} {c d : ℝ}

def MeanLE (f : Γ → ℝ) (c : ℝ) : Prop := ∃ A : Sample Γ, ∀ y, 𝔼 i, f (y + A.pt i) ≤ c

theorem MeanLE.mono (hg : MeanLE g c) (h : ∀ y, f y ≤ g y) : MeanLE f c :=
  hg.imp fun _ hA y => (Finset.expect_le_expect fun _ _ => h _).trans (hA y)

theorem MeanLE.add (hf : MeanLE f c) (hg : MeanLE g d) : MeanLE (fun y => f y + g y) (c + d) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨⟨A.ι × B.ι, fun i => A.pt i.1 + B.pt i.2⟩, fun y => ?_⟩
  dsimp only
  rw [Finset.expect_add_distrib, ← Finset.univ_product_univ, Finset.expect_product,
    Finset.expect_product, Finset.expect_comm]
  refine add_le_add (Finset.expect_le Finset.univ_nonempty fun j _ => ?_)
    (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
  · simpa only [add_assoc, add_comm (B.pt j)] using hA (y + B.pt j)
  · simpa only [add_assoc] using hB (y + A.pt i)

theorem meanLE_of_hasMean (hf : HasMean f c) (h : c < d) : MeanLE f d :=
  (hf _ (sub_pos.2 h)).imp fun _ hA y => (sub_le_sub_iff_right c).1 (le_of_abs_le (hA y))

theorem mean_le_of_eventually (hf : HasMean f c) (h : ∀ᶠ y in conull Γ, f y ≤ d) : c ≤ d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨A, hA⟩ := hf ε hε
  obtain ⟨y, hy⟩ := (eventually_all.2 fun i => (tendsto_add_conull (A.pt i)).eventually h).exists
  have : A.avg (fun a => f (y + a)) ≤ d := Finset.expect_le Finset.univ_nonempty fun i _ => hy i
  linarith [neg_le_of_abs_le (hA y)]

theorem eventually_iff_hasMean {P : Γ → Prop} [DecidablePred P] :
    (∀ᶠ y in conull Γ, P y) ↔ HasMean (fun y => if P y then (0 : ℝ) else 1) 0 := by
  rw [Filter.Eventually, mem_conull]
  congr! 2 with y
  by_cases h : P y <;> simp [h]

theorem eventually_iff_meanLE {P : Γ → Prop} [DecidablePred P] :
    (∀ᶠ y in conull Γ, P y) ↔ ∀ δ > 0, MeanLE (fun y => if P y then 0 else 1) δ := by
  refine eventually_iff_hasMean.trans <| forall₂_congr fun δ _ => exists_congr fun A =>
    forall_congr' fun y => ?_
  rw [sub_zero, Sample.avg, Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => by positivity)]

theorem eventually_comp_conull {P : Γ → Prop} (h : ∀ᶠ y in conull Γ, P y) (φ : Γ' →+ Γ)
    (hφ : Function.Surjective φ) : ∀ᶠ x in conull Γ', P (φ x) := (map_conull φ hφ).le h

theorem eventually_frequently_of_prod {P : Γ × Γ' → Prop} (h : ∀ᶠ z in conull (Γ × Γ'), P z) :
    ∀ᶠ y in conull Γ', ∃ᶠ x in conull Γ, P (x, y) := by
  classical
  refine eventually_iff_meanLE.2 fun δ hδ => ?_
  obtain ⟨A, hA⟩ := eventually_iff_meanLE.1 h δ hδ
  refine ⟨⟨A.ι, fun i => (A.pt i).2⟩, fun y => ?_⟩
  have (i : A.ι) : ∀ᶠ x in conull Γ,
      (¬∃ᶠ x in conull Γ, P (x, y + (A.pt i).2)) → ¬P ((x, y) + A.pt i) :=
    eventually_imp_distrib_left.2 fun h =>
      (tendsto_add_conull (A.pt i).1).eventually (not_frequently.1 h)
  obtain ⟨x, hx⟩ := (eventually_all.2 this).exists
  refine (Finset.expect_le_expect fun i _ => ?_).trans (hA (x, y))
  have := hx i
  dsimp only
  split_ifs <;> first | norm_num; done | tauto

theorem frequently_conull_prod {P : Γ → Prop} {Q : Γ' → Prop} (hP : ∃ᶠ x in conull Γ, P x)
    (hQ : ∃ᶠ y in conull Γ', Q y) : ∃ᶠ z in conull (Γ × Γ'), P z.1 ∧ Q z.2 := by
  classical
  simp only [Filter.Frequently, eventually_iff_meanLE, MeanLE, ite_not, not_forall, not_exists,
    not_le, Fintype.expect_eq_sum_div_card, Finset.sum_boole] at hP hQ ⊢
  obtain ⟨δ, hδ, hP⟩ := hP
  obtain ⟨ε, hε, hQ⟩ := hQ
  refine ⟨δ * ε, by positivity, fun A => ?_⟩
  obtain ⟨y, hy⟩ := hQ ⟨A.ι, fun i => (A.pt i).2⟩
  simp only [← Fintype.card_subtype] at hy hP ⊢
  have h0 : Fintype.card {i // Q (y + (A.pt i).2)} ≠ 0 := fun h => by
    simp only [h, Nat.cast_zero, zero_div] at hy
    exact hy.not_gt hε
  have := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h0)
  obtain ⟨x, hx⟩ := hP ⟨{i // Q (y + (A.pt i).2)}, fun i => (A.pt i).1⟩
  refine ⟨(x, y), (mul_lt_mul'' hx hy hδ.le hε.le).trans_eq ?_⟩
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.2 h0)]
  congr 2
  exact Fintype.card_congr ⟨fun i => ⟨i.1.1, i.2, i.1.2⟩, fun i => ⟨⟨i.1, i.2.2⟩, i.2.1⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem tendsto_update_conull {ι : Type*} [DecidableEq ι] (i : ι) :
    Tendsto (fun z : Γ × (ι → Γ) => Function.update z.2 i z.1) (conull _) (conull _) :=
  (map_conull (.mk' (fun z : Γ × (ι → Γ) => Function.update z.2 i z.1) fun _ _ =>
    Function.update_add ..) fun z => ⟨(z i, z), Function.update_eq_self i z⟩).le

theorem frequently_conull_pi {ι : Type*} [Fintype ι] {P : Γ → Prop} (h : ∃ᶠ x in conull Γ, P x) :
    ∃ᶠ z in conull (ι → Γ), ∀ i, P (z i) := by
  classical
  suffices ∀ s : Finset ι, ∃ᶠ z in conull (ι → Γ), ∀ i ∈ s, P (z i) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact .of_forall (by simp)
  | insert i s _ ih =>
    exact (tendsto_update_conull i).frequently ((frequently_conull_prod h ih).mono (by grind))

theorem BoundedInDensity.tendsto_mul {F E : Γ → ℂ} (hF : BoundedInDensity F)
    (hE : Tendsto E (conull Γ) (𝓝 0)) : Tendsto (fun y => F y * E y) (conull Γ) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_iff_meanLE.2 fun δ hδ => ?_
  obtain ⟨C, hC : MeanLE (fun y => if ‖F y‖ ≤ C then 0 else 1) _⟩ := hF _ (half_pos hδ)
  have := eventually_iff_meanLE.1 ((hE.norm.const_mul C).eventually_lt_const (u := ε) (by simpa))
  refine add_halves δ ▸ (hC.add (this _ (half_pos hδ))).mono fun y => ?_
  simp only [dist_zero_right, norm_mul]
  split_ifs <;> nlinarith [norm_nonneg (E y)]

end group

section measure
variable {U X : Type*} [NormedAddCommGroup U] [TopologicalSpace.SeparableSpace U] [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem eventually_conull_lt_measure {P : U → X → Prop} (hP : ∀ y, MeasurableSet {x | P y x})
    (hper : ∀ᶠ a in 𝓝 0, Function.Periodic P a) {t : ℝ}
    (ht : t < μ.real {x | ∀ᶠ y in conull U, P y x}) : ∀ᶠ y in conull U, t < μ.real {x | P y x} := by
  classical
  have huc (φ : (X → Prop) → ℝ) : UniformContinuous fun y => φ (P y) :=
    uniformContinuous_of_periodic (hper.mono fun a h => h.comp φ)
  refine eventually_iff_hasMean.2 <|
    (hasMean_iff_folner (huc fun Q => if t < μ.real {x | Q x} then 0 else 1)).2 fun y => ?_
  let e (y : U) (x : X) : ℝ := if P y x then 0 else 1
  have he (y : U) : e y = {x | P y x}ᶜ.indicator 1 := by ext x; simp [e, Set.indicator]
  have hm (y : U) : Measurable (e y) := he y ▸ measurable_one.indicator (hP y).compl
  let w (n : ℕ) (x : X) : ℝ := 𝔼 i, e (y n + (folner U n).pt i) x
  have hw (n : ℕ) : Measurable (w n) := by simp only [w, Fintype.expect_eq_sum_div_card]; fun_prop
  let A := {x | Tendsto (w · x) atTop (𝓝 0)}
  have hA : t < μ.real A := ht.trans_le <| measureReal_mono fun x hx =>
    (hasMean_iff_folner (huc fun Q => if Q x then 0 else 1)).1 (eventually_iff_hasMean.1 hx) y
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ.restrict A) (F := w) (f := 0) 1
    (fun n => (hw n).aestronglyMeasurable) (integrable_const 1) (fun n => .of_forall fun x => by
      rw [Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => by positivity)]
      exact Finset.expect_le Finset.univ_nonempty fun _ _ => ite_le_one zero_le_one le_rfl)
    (ae_restrict_mem (s := A) (measurableSet_tendsto _ hw))
  refine squeeze_zero (g := fun n => (∫ x in A, w n x ∂μ) / (μ.real A - t))
    (fun n => Finset.expect_nonneg fun _ _ => by positivity) (fun n => ?_)
    (by simpa using hlim.div_const (μ.real A - t))
  simp only [w, Sample.avg, Fintype.expect_eq_sum_div_card, he]
  rw [integral_div, div_right_comm,
    integral_finsetSum _ fun _ _ => by exact (integrable_const 1).indicator (hP _).compl]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [le_div_iff₀ (sub_pos.2 hA), integral_indicator_one (hP _).compl]
  split_ifs with h
  · simp
  rw [measureReal_restrict_apply (hP _).compl, Set.inter_comm, one_mul]
  exact (sub_le_sub_left (not_lt.1 h) _).trans le_measureReal_sdiff

theorem ae_exists_meanLE {ι : Type*} {G : ι → X → U → ℝ} (hm : ∀ n y, Measurable (G n · y))
    (hb : ∀ n x y, G n x y ∈ Set.Icc 0 1) (hu : ∀ n x, UniformContinuous (G n x))
    (hmean : ∀ᵐ x ∂μ, ∀ n, ∃ c, HasMean (G n x) c)
    (h : ∀ ε > 0, ∃ n, ∀ᶠ y in conull U, ∫ x, G n x y ∂μ ≤ ε) :
    ∀ᵐ x ∂μ, ∀ δ > 0, ∃ n, MeanLE (G n x) δ := by
  classical
  obtain ⟨s, hs, hsm, hc⟩ := hmean.exists_measurable_mem
  let K (n : ι) (x : X) (y : U) : ℝ := if x ∈ s then G n x y else 0
  have hK (n x y) : K n x y ∈ Set.Icc 0 1 := by by_cases hx : x ∈ s <;> grind
  have this (n x) : ∃ c, HasMean (K n x) c := by
    by_cases hx : x ∈ s <;> simp only [K, hx, ite_true, ite_false]
    exacts [hc x hx n, ⟨0, hasMean_const 0⟩]
  choose c hc using this
  have hc0 (n x) : 0 ≤ c n x := (hasMean_const 0).le (hc n x) fun y => (hK n x y).1
  have key (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ x ∂μ, ∃ n, c n x < δ := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) measureReal_nonneg
    obtain ⟨n, hn⟩ := h (δ * ε) (by positivity)
    obtain ⟨hcm, hint⟩ := hasMean_integral μ (G := K n) (fun y => (hm n y).ite hsm measurable_const)
      ⟨1, fun x y => (abs_of_nonneg (hK n x y).1).trans_le (hK n x y).2⟩
      (fun x => by by_cases hx : x ∈ s <;> simp [K, hx, hu, uniformContinuous_const]) (hc n)
    have hi : Integrable (c n) μ := .of_mem_Icc 0 1 hcm.aemeasurable <| .of_forall fun x =>
      ⟨hc0 n x, (hc n x).le (hasMean_const 1) fun y => (hK n x y).2⟩
    have := (mul_meas_ge_le_integral_of_nonneg (.of_forall (hc0 n)) hi δ).trans <|
      mean_le_of_eventually hint <| hn.mono fun y =>
        (integral_congr_ae (mem_of_superset hs fun x hx => ite_eq_left hx)).trans_le
    refine le_trans (measureReal_mono fun x hx => ?_) (le_of_mul_le_mul_left this hδ)
    exact not_lt.1 fun h => hx ⟨n, h⟩
  filter_upwards [hs, ae_all_iff.2 fun k : ℕ => key (1 / (k + 1)) (by positivity)] with x hx h δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  exact (h k).imp fun n hn => by simpa [K, hx] using meanLE_of_hasMean (hc n x) (hn.trans hk)

end measure

end MainClauses.AnabelianReciprocity.Forms.Theta
