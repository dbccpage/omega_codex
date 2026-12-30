import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.BoxMeasure
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

structure Hy (P : Finset (Kind B)) : Prop where
  mem : ∀ κ, κ ∈ P ↔ IsAdmissibleKind W c i M κ
  wb : ∃ K, ∀ κ ∈ P, ∀ t ∈ rng W c i κ, ‖wt W c i (pt W i M κ t)‖ ≤ K
  pb : ∃ K, ∀ κ ∈ P, ∀ κ' ∈ P, ∀ t ∈ rng W c i κ, ∀ t' ∈ rng W c i κ',
    ‖pfG W 0 (pt W i M κ t) (pt W i M κ' t')‖ ≤ K
  wm : ∀ κ ∈ P, Measurable fun t => wt W c i (pt W i M κ t)
  pm : ∀ κ ∈ P, ∀ κ' ∈ P, Measurable fun q : ℝ × ℝ => pfG W 0 (pt W i M κ q.1) (pt W i M κ' q.2)

theorem rng_meas (κ : Kind B) : MeasurableSet (rng W c i κ) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact measurableSet_Icc
  · exact (measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)

theorem rng_sub (κ : Kind B) : rng W c i κ ⊆ Set.Icc (-3 * W.H c i) (3 * W.H c i) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact le_rfl
  · intro t ht
    have := abs_le.1 ht.1
    exact ⟨by linarith, this.2⟩

instance fin_rng (κ : Kind B) : IsFiniteMeasure (volume.restrict (rng W c i κ)) :=
  isFiniteMeasure_restrict.2 ((measure_mono (rng_sub W c i κ)).trans_lt measure_Icc_lt_top).ne

instance isFiniteMeasure_boxMeasure {m : ℕ} (κ : Fin m → Kind B) : IsFiniteMeasure (bm W c i κ) := by
  unfold bm; infer_instance

instance isFiniteMeasure_productBoxMeasure {k : ℕ} (d : Fin k → KindTuple B) : IsFiniteMeasure (productBoxMeasure W c i d) := by
  unfold productBoxMeasure; infer_instance

theorem ae_pi_all {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j))
    [∀ j, SigmaFinite (μ j)] (p : ∀ j, α j → Prop) (h : ∀ j, ∀ᵐ x ∂μ j, p j x) :
    ∀ᵐ t ∂Measure.pi μ, ∀ j, p j (t j) :=
  ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval μ j).ae (h j)

theorem ae_mem_range_boxMeasure {m : ℕ} (κ : Fin m → Kind B) : ∀ᵐ t ∂bm W c i κ, ∀ a, t a ∈ rng W c i (κ a) :=
  ae_pi_all _ (fun a x => x ∈ rng W c i (κ a)) fun a => ae_restrict_mem (rng_meas W c i (κ a))

theorem ae_mem_range_nestedMeasure {k : ℕ} (d : Fin k → KindTuple B) : ∀ᵐ t ∂productBoxMeasure W c i d, ∀ j a, t j a ∈ rng W c i ((d j).2 a) :=
  ae_pi_all _ (fun j (x : Fin (d j).1 → ℝ) => ∀ a, x a ∈ rng W c i ((d j).2 a)) fun j => ae_mem_range_boxMeasure W c i (d j).2

theorem w1_bd {P : Finset (Kind B)} (hy : Hy W c i M P) : ∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧
    ∀ {m : ℕ} (κ : Fin m → Kind B), (∀ a, κ a ∈ P) → ∀ t, (∀ a, t a ∈ rng W c i (κ a)) → ‖w1 W c i M κ t‖ ≤ F m := by
  obtain ⟨Kw, hKw⟩ := hy.wb
  obtain ⟨Kp, hKp⟩ := hy.pb
  refine ⟨fun m => (max Kp 1) ^ (m * m) * (max Kw 1) ^ m, fun m => by positivity, ?_⟩
  intro m κ hκ t ht
  have h1 : ‖∏ a, ∏ b, (if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1)‖ ≤
      (max Kp 1) ^ (m * m) := by
    rw [norm_prod]
    calc ∏ a, ‖∏ b, (if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1)‖
        ≤ ∏ _a : Fin m, (max Kp 1) ^ m := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => ?_)
          rw [norm_prod]
          calc ∏ b, ‖(if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1)‖
              ≤ ∏ _b : Fin m, max Kp 1 := by
                refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => ?_)
                split_ifs
                · exact (hKp _ (hκ a) _ (hκ b) _ (ht a) _ (ht b)).trans (le_max_left _ _)
                · simp
            _ = (max Kp 1) ^ m := by simp
      _ = (max Kp 1) ^ (m * m) := by simp [pow_mul]
  have h2 : ‖∏ a, wt W c i (pt W i M (κ a) (t a))‖ ≤ (max Kw 1) ^ m := by
    rw [norm_prod]
    calc ∏ a, ‖wt W c i (pt W i M (κ a) (t a))‖ ≤ ∏ _a : Fin m, max Kw 1 :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => (hKw _ (hκ a) _ (ht a)).trans (le_max_left _ _))
      _ = _ := by simp
  rw [w1, norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

theorem w1_meas {P : Finset (Kind B)} (hy : Hy W c i M P) {m : ℕ} (κ : Fin m → Kind B) (hκ : ∀ a, κ a ∈ P) :
    Measurable (w1 W c i M κ) := by
  have h1 : ∀ a b : Fin m, Measurable fun t : Fin m → ℝ =>
      if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1 := by
    intro a b
    by_cases h : a < b
    · have e : (fun t : Fin m → ℝ => if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else (1:ℂ))
          = fun t => pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) := funext fun t => if_pos h
      rw [e]
      exact Measurable.comp (g := fun q : ℝ × ℝ => pfG W 0 (pt W i M (κ a) q.1) (pt W i M (κ b) q.2))
        (f := fun t : Fin m → ℝ => (t a, t b)) (hy.pm _ (hκ a) _ (hκ b)) ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
    · have e : (fun t : Fin m → ℝ => if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else (1:ℂ))
          = fun _ => 1 := funext fun t => if_neg h
      rw [e]; exact measurable_const
  have h2 : Measurable fun t : Fin m → ℝ =>
      ∏ a, ∏ b, if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else (1 : ℂ) :=
    Finset.measurable_prod (f := fun a (t : Fin m → ℝ) =>
      ∏ b, if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else (1 : ℂ)) _
      fun a _ => Finset.measurable_prod (f := fun b (t : Fin m → ℝ) =>
        if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else (1 : ℂ)) _ fun b _ => h1 a b
  have h3 : Measurable fun t : Fin m → ℝ => ∏ a, wt W c i (pt W i M (κ a) (t a)) :=
    Finset.measurable_prod (f := fun a (t : Fin m → ℝ) => wt W c i (pt W i M (κ a) (t a))) _
      fun a _ => (hy.wm _ (hκ a)).comp (measurable_pi_apply a)
  exact h2.mul h3

theorem measurable_nestedWeight {P : Finset (Kind B)} (hy : Hy W c i M P) {k : ℕ} (d : Fin k → KindTuple B) (hd : ∀ j, d j ∈ LL c P) :
    Measurable (wD W c i M d) := by
  unfold wD
  refine Finset.measurable_prod _ fun j _ => (w1_meas W c i M hy (d j).2 fun a => ?_).comp (measurable_pi_apply j)
  have := hd j
  simp only [LL, Finset.mem_sigma, Fintype.mem_piFinset] at this
  exact this.2 a

theorem norm_nestedWeight_le_prod {P : Finset (Kind B)} (hy : Hy W c i M P) : ∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧
    ∀ {k : ℕ} (d : Fin k → KindTuple B), (∀ j, d j ∈ LL c P) → ∀ t, (∀ j a, t j a ∈ rng W c i ((d j).2 a)) →
      ‖wD W c i M d t‖ ≤ ∏ j, F (d j).1 := by
  obtain ⟨F, hF0, hF⟩ := w1_bd W c i M hy
  refine ⟨F, hF0, fun d hd t ht => ?_⟩
  rw [wD, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hF _ (fun a => ?_) _ (ht j))
  have := hd j
  simp only [LL, Finset.mem_sigma, Fintype.mem_piFinset] at this
  exact this.2 a

theorem nu_eq {P : Finset (Kind B)} (hmem : ∀ κ, κ ∈ P ↔ IsAdmissibleKind W c i M κ) (Φ : List (Ptc B) → ℂ)
    (hΦ : ∀ l, c.R < rkL l → Φ l = 0) :
    nu' W c i M (fun l => Φ (l.flatMap kindPointMembers)) = nuQ W c i M P Φ := by
  unfold nu' nuQ LL
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  rw [finsum_cond_eq_sum_of_cond_iff (t := Fintype.piFinset fun _ : Fin m => P) _ ?_]
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [box_int]; rfl
  · intro κ hne
    constructor
    · rintro ⟨hp, -⟩
      exact Fintype.mem_piFinset.2 fun a => (hmem _).2 (hp a)
    · intro hκ
      refine ⟨fun a => (hmem _).1 (Fintype.mem_piFinset.1 hκ a), ?_⟩
      by_contra hr
      push Not at hr
      apply hne
      have h0 : ∀ t : Fin m → ℝ, Φ ((List.ofFn fun a => pt W i M (κ a) (t a)).flatMap kindPointMembers) = 0 := by
        intro t
        apply hΦ
        have h := rk_l1 W i M κ t
        unfold l1 at h
        rw [h]; exact hr
      simp [h0]

theorem sum_cons {α : Type*} (L : Finset α) {k : ℕ} (G : α → (Fin k → α) → ℂ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => L), G (d 0) (Fin.tail d) =
      ∑ d₀ ∈ L, ∑ d' ∈ Fintype.piFinset (fun _ : Fin k => L), G d₀ d' := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun d => (d 0, Fin.tail d)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Fintype.mem_piFinset] at hd
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hd 0, fun j => hd j.succ⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hp.1
    · simpa using hp.2 j
  · intro d _; simp
  · intro p _; simp
  · intro d _; rfl

end ArtinGaloisProofs.A6Nest
