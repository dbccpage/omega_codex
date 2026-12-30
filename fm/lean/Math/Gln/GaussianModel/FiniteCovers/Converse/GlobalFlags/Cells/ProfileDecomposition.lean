import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.Foundations.Motives.Trace.Energy
import Gln.GaussianModel.Foundations.CurveSquare.Composition.Convolution
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Energy

noncomputable section
namespace FiniteCoverTheory.Converse.Cut
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Convex Filter Topology MeasureTheory Set
open GaussianFoundations.Motives.Trace (part part_apply isOpenProfile_part)
open GaussianFoundations.SlidingFunctions.Curves (isOpen_of_fin)
open scoped ENNReal Pointwise

variable {Z : Flow} {Γ : Type} {ψ : Z → ℝ} {K a : ℝ} {𝓔 : Zeros.Energy Z} {κ : Measure Z}

theorem tame_indicator (t : 𝓔.Tame ψ) (le : ψ ≤ 1) {U : Set Z} (u : IsClopen U) : 𝓔.Tame (U.indicator ψ) := by
  obtain ⟨A, tame, sub, one⟩ := 𝓔.exists_one_le (IsCompact.inter_right t.compact u.1) u.2 inter_subset_right
  convert t.inf tame; ext z
  by_cases e : ψ z = 0
  · simpa [indicator, e] using tame.nonneg z
  by_cases m : z ∈ U
  · simpa [m] using (le z).trans (one z ⟨subset_tsupport _ e, m⟩)
  · simpa [m, image_eq_zero_of_notMem_tsupport (mt (sub ·) m)] using t.nonneg z

variable [Group Γ] [Fintype Γ] {σ : Z →* Γ}

theorem sum_tame_le (k : 𝓔.Crosses κ) (lc : IsLocallyConstant σ) (n : 0 ≤ K) (h : κ {u | |Z.pos u| ≤ 1 / 2 ∧ σ u ≠ 1} ≤ .ofReal K) (t : 𝓔.Tame ψ)
    (le : ψ ≤ 1) (s : ∀ z, ψ z ≠ 0 → |Z.pos z - a| ≤ 1 / 4) : ∑ γ, 𝓔.E (part σ γ ψ) ≤ 𝓔.E ψ + K * comass ψ := by
  classical
  have cl (A : Set Γ) : IsClopen (σ ⁻¹' A) := ⟨⟨lc Aᶜ⟩, lc A⟩
  have tame (A) := tame_indicator t le (cl A)
  have ms : MeasurableSet {u | |Z.pos u| ≤ 1 / 2 ∧ σ u ≠ 1} := 
    (measurableSet_le Z.measurable_pos.abs (measurable_const (a := (1 / 2 : ℝ)))).inter (lc {γ | γ ≠ 1}).measurableSet
  suffices ∀ A : Finset Γ, ∑ γ ∈ A, 𝓔.E (part σ γ ψ) ≤ 𝓔.E ((σ ⁻¹' A).indicator ψ) + K * comass ((σ ⁻¹' A).indicator ψ) by simpa using this .univ
  intro A
  induction A using Finset.cons_induction with
  | empty => simp [← Pi.zero_def]
  | cons γ A new ih =>
    have d : Disjoint (σ ⁻¹' {γ}) (σ ⁻¹' A) := .preimage _ (by simpa)
    have sub (A : Set Γ) : tsupport ((σ ⁻¹' A).indicator ψ) ⊆ σ ⁻¹' A := closure_minimal support_indicator_subset (cl A).1
    have len := k.len .zero (tame {γ}) (tame A) (d.mono (sub _) (sub _))
    rw [Finset.sum_cons, Finset.coe_cons, insert_eq, preimage_union, indicator_union_of_disjoint d, ← Pi.add_def, part]
    have b := tame {γ}; have c := tame A
    set B := (σ ⁻¹' {γ}).indicator ψ; set C := (σ ⁻¹' A).indicator ψ
    have pb := (isOpen_of_fin b.fin).profile; have pc := (isOpen_of_fin c.fin).profile
    have pos (z x) : 0 ≤ Z.exp x * B x * C (x * z) := mul_nonneg (mul_nonneg (Z.exp_pos x).le (b.nonneg x)) (c.nonneg _)
    have : 𝓔.len 0 B C ≤ K * comass B := by
      rw [len]
      refine (integral_mono_of_nonneg (.of_forall fun z => integral_nonneg (pos z))
        ((integrableOn_const (C := comass B) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).integrable_indicator ms) (.of_forall fun z => ?_)).trans ?_
      · by_cases m : z ∈ {u | |Z.pos u| ≤ 1 / 2 ∧ σ u ≠ 1}
        · rw [indicator_of_mem m]
          exact integral_mono_of_nonneg (.of_forall (pos z)) b.integrable_exp (.of_forall fun x =>
            mul_le_of_le_one_right (mul_nonneg (Z.exp_pos x).le (b.nonneg x)) (indicator_apply_le' (fun _ => le _) fun _ => zero_le_one))
        rw [indicator_of_notMem m]
        refine (integral_eq_zero_of_ae (.of_forall fun x => by_contra fun ne => m ?_)).le
        obtain ⟨⟨-, u⟩, v⟩ := (mul_ne_zero_iff.1 ne).imp_left mul_ne_zero_iff.1
        rw [indicator_apply_ne_zero] at u v
        have p := abs_le.1 (s _ u.2); have q := abs_le.1 (s _ v.2)
        rw [Z.pos_mul] at q
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun e => new (by simpa [e, show σ x = γ from u.1] using v.1)⟩
      · rw [integral_indicator_const _ ms]
        exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal n h) (comass_nonneg pb)
    have p : 0 ≤ Zeros.mass B * Zeros.comass C + Zeros.comass B * Zeros.mass C :=
      add_nonneg (mul_nonneg (mass_nonneg pb) (comass_nonneg pc)) (mul_nonneg (comass_nonneg pb) (mass_nonneg pc))
    simp only [Zeros.Energy.len, zero_add, Zeros.Energy.energy_zero] at this
    rw [comass_add pb pc]; linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] (c : GaussianFoundations.Curve L Z)

theorem exists_tame (f : c.square.Fin ψ) (le : ψ ≤ 1) (s : ∀ z, ψ z ≠ 0 → |Z.pos z - a| ≤ 1 / 8) {ε : ℝ} (p : 0 < ε) :
    ∃ φ, c.square.energy.Tame φ ∧ φ ≤ 1 ∧ (∀ z, φ z ≠ 0 → |Z.pos z - a| ≤ 1 / 4) ∧ c.square.E φ ≤ Real.exp ε * c.square.E ψ ∧ Z.dist₁ φ ψ ≤ ε := by
  obtain ⟨δ, q, near⟩ := conv_near f.1.profile p
  obtain ⟨χ, t, sub, (one : mass χ = 1)⟩ := c.square.energy.exists_mass_one
    (Metric.closedBall_mem_nhds (1 : Z) (show 0 < min δ (min ε (1 / 8)) by positivity))
  have o := isOpen_of_fin t.fin
  have small {z} (m : z ∈ tsupport χ) : dist z 1 ≤ δ ∧ |Z.pos z| ≤ ε ∧ |Z.pos z| ≤ 1 / 8 :=
    (le_min_iff.1 (sub m)).imp_right fun l => le_min_iff.1 (by simpa only [Z.pos_one, sub_zero] using (Z.abs_pos_sub_le z 1).trans l)
  have k := Square.fin_of_below (C := c.square) (c := Real.exp ε * c.square.E ψ) fun a q => Square.below_conv f.1 o one q fun z m =>
    ((f.below q.le).shift z).mono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_of_abs_le (small m).2.1)) f.nonneg)
  refine ⟨conv ψ χ, ⟨k.1, ?_⟩, fun z => ?_, fun z n => ?_, k.2, by simpa [one] using near 1 χ o.profile fun z n => (small (subset_tsupport _ n)).1⟩
  · simpa [adj_conv] using continuous_adj (Compose.continuous_conv o.adj f.1.adj.profile (continuous_adj t.continuous))
  · exact (integral_mono (Compose.integrable_conv f.1 o.profile z) t.integrable fun y => mul_le_of_le_one_left (o.nonneg y) (le _)).trans one.le
  · obtain ⟨y, n⟩ := exists_ne_zero_of_integral_ne_zero n
    have u := abs_le.1 (s _ (left_ne_zero_of_mul n)); have v := abs_le.1 (small (subset_tsupport _ (right_ne_zero_of_mul n))).2.2
    rw [Z.pos_mul, Z.pos_inv] at u
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem sum_part_le (lc : IsLocallyConstant σ) (n : 0 ≤ K) (h : c.κTotal {u | |Z.pos u| ≤ 1 / 2 ∧ σ u ≠ 1} ≤ .ofReal K)
    (le : ψ ≤ 1) (s : ∀ z, ψ z ≠ 0 → |Z.pos z - a| ≤ 1 / 8) : ∑ γ, c.energy (part σ γ ψ) ≤ c.energy ψ + .ofReal (K * comass ψ) := by
  classical
  by_cases f : c.square.Fin ψ; swap; · simp [GaussianFoundations.Curve.energy, f]
  have eq {φ} (f : c.square.Fin φ) : c.energy φ = .ofReal (c.square.E φ) := ite_eq_left f
  choose φ t le s en near using fun n : ℕ => exists_tame c f le s (ε := 1 / (n + 1)) (by positivity)
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have cpt := Z.isCompact_preimage_pos (isCompact_closedBall a (1 / 4))
  have fin (n γ) : c.square.Fin (part σ γ (φ n)) := (tame_indicator (t n) (le n) (lc.isClopen_fiber γ)).fin
  have pr (n) := (isOpen_of_fin (t n).fin).profile
  have co := tendsto_comass cpt f.1.profile (.of_forall fun n => ⟨pr n, s n⟩) (squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) near lim)
  have low (γ) : Tendsto (fun n => min (c.energy (part σ γ (φ n))) (c.energy (part σ γ ψ))) atTop (𝓝 (c.energy (part σ γ ψ))) := by
    refine tendsto_order.2 ⟨fun y l => ?_, fun y l => .of_forall fun _ => min_lt_of_right_lt l⟩
    simp only [lt_min_iff, l, and_true]
    by_contra! fr
    have := frequently_iff_neBot.1 fr
    have k := c.square.fin_of_tendsto (l := atTop ⊓ 𝓟 {n | c.energy (part σ γ (φ n)) ≤ y}) (f := fun n => part σ γ (φ n)) (c := y.toReal) cpt
      (isOpenProfile_part lc f.1 γ) (eventually_inf_principal.2 (.of_forall fun n m =>
        ⟨fin n γ, (ENNReal.ofReal_le_iff_le_toReal l.ne_top).1 (eq (fin n γ) ▸ m), fun z k => s n z (indicator_apply_ne_zero.1 k).2⟩))
      ((squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => le_trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        ((pr n).integrable.sub f.1.profile.integrable).abs (.of_forall fun z => by simp only [part_apply]; split_ifs <;> simp)) (near n)) lim).mono_left inf_le_left)
    exact l.not_ge (eq k.1 ▸ ENNReal.ofReal_le_of_le_toReal k.2)
  rw [eq f]
  refine (le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun γ _ => low γ)
    (ENNReal.tendsto_ofReal ((lim.rexp.mul_const (c.square.E ψ)).add (co.const_mul K))) fun i => ?_).trans (by simpa using ENNReal.ofReal_add_le)
  grw [Finset.sum_le_sum fun γ _ => (min_le_left ..).trans (eq (fin i γ)).le, ← ENNReal.ofReal_sum_of_nonneg fun γ _ => (fin i γ).nonneg, ← en i]
  exact ENNReal.ofReal_le_ofReal (sum_tame_le c.crosses_total lc n h (t i) (le i) (s i))

end FiniteCoverTheory.Converse.Cut
