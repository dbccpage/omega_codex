import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.DiagonalSlices
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle.Lift.Fits
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory NeutralBundleDegrees Surface Real
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [Terms W K] [Group G] [Fintype G]
  {Q : Surface K} {g : Lift K} {S : Finset ℕ} {p p' : ℕ} {b c e m t τ ν η : ℝ} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)}
  {U U' : GaussianFoundations.Flag (W.Sub Unit)} {c' : GaussianFoundations.Flag (W.Sub Unit)} (h : g.Fits Q S p p' c C U)
include h

theorem inf_le (m0 : 0 < m) (τ0 : 0 ≤ τ) (le : m ≤ t) :
    U t ⊓ Q.horizontalVanishing p' (t - m) ⊓ (U (t + τ) ⊔ Q.horizontalVanishing p (m + τ)) ≤ U (t + τ) := by
  have a := h.spans.gap_ord (t := t + τ) (b := m + τ) le_rfl (by linarith) (sub_nonneg.2 le) (le_max_of_le_left (by linarith))
  have b := h.spans.gap_ord (t := t + τ) (b := m + τ) le_rfl (by linarith) le_rfl (le_max_of_le_left (by linarith))
  simp only [horizontalVanishing_of_nonpos h.frame.snd le_rfl, horizontalVanishing_of_nonpos h.frame.fst le_rfl, inf_top_eq, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub] at a b
  have e : U (t + τ) ⊓ Q.horizontalVanishing p' (t - m) ⊔ Q.horizontalVanishing p (m + τ) = U (t + τ) ⊔ Q.horizontalVanishing p (m + τ) :=
    GaussianFoundations.eq_of_le_of_rk_le (sup_le_sup_right inf_le_left _) (by linarith)
  rw [← e, sup_comm, ← inf_sup_assoc_of_le _ (inf_le_inf_right _ (GaussianFoundations.Flag.antitone U (le_add_of_nonneg_right τ0)))]
  exact sup_le ((h.spans.le_step _ _ (m0.trans_le le)).trans (GaussianFoundations.Flag.antitone U (by linarith))) inf_le_left

theorem le_sum_diagonal (k : g.Centred C c') {N n : ℕ} (two : 2 ≤ (N : ℝ)) (pos : 0 < ν)
    (split : ∀ s ∈ Set.Icc (1 : ℝ) 2, Splitting g.φ g.ψ g.L g.E₀ (fun v => ((ν * s : ℝ) • C v)) e)
    (hm : m = (2 * Fintype.card G * N : ℝ)⁻¹) (τ0 : 0 < τ) (le : 1 / 4 ≤ t) (low : t ≤ 3 / 4) (big : 1 < t + n * τ) :
    m * ((∫ u in -g.s..g.s, GaussianFoundations.Flag.excess g.z (av g.L) u) - g.loss -
      2 * g.s * (e + ν * 2 * (m + 2 * τ + 3 * ((Q.cost * (1 / 2 + log (4 * N)) + c) / N)))) ≤
    ∑ j ∈ .range n, g.gain g.E 0 (U (t + (j + 1 : ℕ) * τ) ⊔ Q.horizontalVanishing p (m + τ)) (U (t + j * τ) ⊔ Q.horizontalVanishing p (m + τ)) := by
  have N0 : (0 : ℝ) < N := two_pos.trans_le two
  have half : (N : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have N1 := inv_pos.2 N0
  let B (i : ℕ) : Strip G := ⟨log ν + i * (N : ℝ)⁻¹ / 2, log ν + (i + 1) * (N : ℝ)⁻¹ / 2, (N : ℝ)⁻¹, 1⟩
  let Z : Strip G := ⟨log ν, log ν + 1 / 2, (N : ℝ)⁻¹, 1⟩
  have thin (i) : Thin (B i) := by refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only [B] <;> linarith
  have thinZ : Thin Z := by refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only [Z] <;> linarith
  have length (i) : (B i).hi - (B i).lo = (2 * N : ℝ)⁻¹ := by dsimp only [B]; ring
  have mZ : Z.mass = m := by simp only [Strip.mass, Z, hm]; ring
  have mB (i) : (B i).mass = m / N := by simp only [Strip.mass, B, hm]; ring
  have total : ∑ i ∈ .range N, (B i).mass = m := by simp [mB, mul_div_cancel₀ _ N0.ne']
  have inside {i} (lt : i ∈ Finset.range N) : (i + 1) * (N : ℝ)⁻¹ ≤ 1 := (div_le_one N0).2 (mod_cast Finset.mem_range.1 lt)
  have m0 := mZ ▸ thinZ.mass_pos
  have mt := (mZ ▸ thinZ.mass_le_quarter).trans le
  have union : Q.ker Z = (Finset.range N).inf fun i => Q.ker (B i) := by
    refine GaussianFoundations.eq_of_le_of_rk_le (Finset.le_inf fun i lt => Q.ker_anti thinZ.toOk (thin i).toOk rfl
      (le_add_of_nonneg_right (by positivity)) (by dsimp only [B, Z]; linarith [inside lt]) le_rfl) ?_
    have next {i j : ℕ} (lt : i < j) : (B i).hi ≤ (B j).lo := by dsimp only [B]; gcongr; exact mod_cast lt
    have := Q.len_ker (s := .range N) h.frame.fst ⟨fun i _ => (thin i).toOk, fun _ _ _ _ ne _ => ne.lt_or_gt.imp next next⟩ le_rfl
      (by linarith)
    rw [step_ord_of_nonpos h.frame.fst le_rfl, inf_top_eq] at this
    linarith [thinZ.len_ker (Q := Q)]
  refine le_trans ?_ ((Finset.sum_le_sum (s := .range N) fun i lt => le_trans (mul_le_mul_of_nonneg_left (b := (∫ u in -g.s..g.s,
    GaussianFoundations.Flag.excess g.z (av g.L) u) - g.loss - 2 * g.s * (e + ν * 2 * (m + 2 * τ + 3 * ((Q.cost * (1 / 2 + log (4 * N)) + c) / N)))) ?_ (thin i).mass_pos.le)
    (h.le_sum_strip (e := e) k (thin i) ?_ τ0 ((mB i).trans_le (div_le_self m0.le (by linarith))) mt low big)).trans ?_)
  · rw [← Finset.sum_mul, total]
  iterate 2
    have range : exp (i * (N : ℝ)⁻¹ / 2) ∈ Set.Icc 1 2 :=
      ⟨one_le_exp (by positivity), (le_log_iff_exp_le two_pos).1 (by linarith [inside lt, log_two_gt_d9])⟩
    have ex : exp (B i).lo = ν * exp (i * (N : ℝ)⁻¹ / 2) := by simp only [B, exp_add, exp_log pos]
    first
    | rw [ex, turn_one]; exact split _ range
    | have sl : (Q.cost * (1 / 2 + log (4 * N)) + c) / N = Q.slack c (B i) := by
        rw [slack, length, show 2 / (2 * N : ℝ)⁻¹ = 4 * N by rw [div_inv_eq_mul]; ring]
        dsimp only [B]; ring
      have := (thin i).slack_nonneg (Q := Q) (zero_le_one.trans h.frame.one_le)
      have := g.nonneg
      rw [sl, ex]
      gcongr
      exact range.2
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show t + (j + 1 : ℕ) * τ = t + j * τ + τ by push_cast; ring]
  replace mt : m ≤ t + j * τ := le_add_of_le_of_nonneg mt (by positivity)
  generalize t + j * τ = t at mt
  have f := (h.flat t).inf (g.flat_horizontalVanishing h.frame.snd (t - m))
  have fo := g.flat_horizontalVanishing h.frame.fst (m + τ)
  have gapB {B : Strip G} (thin : Thin B) (le : B.mass ≤ m) :=
    h.spans.gap_ker (t := t) thin (sub_nonneg.2 mt) (le_max_of_le_left (by linarith))
  obtain ⟨fin, sum⟩ := g.gain_sum (θ := 0) g.is.marking (k := fun i => Q.stripVanishing (B i)) (lo := fun i => Q.stripVanishing (B i) ⊔ U (t + τ)) f.fin
    (fun i => ⟨le_sup_left, (thin i).eht_stripVanishing_ne_top, ht_sup_ne (thin i).eht_stripVanishing_ne_top (h.flat _).fin⟩) (.range N) <| by
      simp only [fun i => gapB (thin i) ((mB i).trans_le (div_le_self m0.le (by linarith)))]
      rw [← Finset.sum_mul, total.trans mZ.symm, ← gapB thinZ mZ.le]
      refine FiniteCoverTheory.Flags.excess_anti_right _ ?_
      rw [stripVanishing, union, Finset.apply_inf_eq_inf_comp _ Host.left_embed.inf (GaussianFoundations.Flag.Map.top _)]
      rfl
  have into := Gates.gain_into ((h.flat (t + τ)).sup fo) ((h.flat t).sup fo) (sup_le_sup_right (GaussianFoundations.Flag.antitone U (by linarith)) _) f
  rw [inf_eq_right.2 (le_sup_of_le_left (b := Q.horizontalVanishing p (m + τ)) (inf_le_left (a := U t))), inf_comm] at into
  exact sum.trans (le_trans (g.gain_onto g.is.marking ⟨inf_le_left, ht_inf_ne f.fin fin, f.fin⟩
    ((f.inf ((h.flat _).sup fo)).nest f inf_le_left) (le_inf inf_le_left (Finset.le_inf fun _ _ =>
      le_sup_of_le_right (h.inf_le m0 τ0.le mt))) (sup_eq_right.2 inf_le_left)) into)

theorem layer_eq {a : ℝ} (low : t ≤ 3 / 4) (a0 : 0 ≤ a) (le : a ≤ b) (b1 : b ≤ 3 / 4) :
    U t ⊓ Q.horizontalVanishing p a ⊔ Q.horizontalVanishing p b = Q.horizontalVanishing p a := by
  have := h.spans.gap_ord (t := t) a0 le le_rfl (le_max_of_le_right (by linarith))
  rw [horizontalVanishing_of_nonpos h.frame.snd le_rfl, inf_top_eq, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, h.small.rho_eq_one low, Host.left_embed.rk_eq,
    Q.len_ord h.frame.fst (a0.trans le) (by linarith)] at this
  refine GaussianFoundations.eq_of_le_of_rk_le (sup_le inf_le_right (antitone_horizontalVanishing le)) ?_
  rw [Host.left_embed.rk_eq, Q.len_ord h.frame.fst a0 (by linarith)]
  linarith

theorem exists_sum_le (spans : Q.HasSpans) (h' : g.Fits Q S p p' c C' U') (η0 : 0 < η) (agree : ∀ σ, Q.Agree (p, 1) C C' σ η)
    {μ : GaussianFoundations.Flag (W.Sub Unit)} (e : GaussianFoundations.Flag.mean μ = 0) (D : CompleteSublattice (W.Sub Unit)) (left : ∀ Y, left Y ∈ D)
    (right : ∀ v t, right ((C' v) t) ∈ D) (within : ∀ a ∈ D, ∀ b ∈ D, Within g.E μ (g.Φ a) (g.Φ b))
    (b0 : 0 < b) (b1 : b ≤ 3 / 4) (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 2) {n : ℕ} (big : 1 ≤ n * τ) : ∃ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
    ∑ j ∈ .range n, g.gain g.E 0 (U (t + (j + 1 : ℕ) * τ) ⊔ Q.horizontalVanishing p b) (U (t + j * τ) ⊔ Q.horizontalVanishing p b) ≤
      b * (g.ceiling μ + 2 * g.loss + 3 * η / τ * g.ceiling (av g.L)) := by
  obtain ⟨δ, δ0, layers⟩ := spans.layers h.frame h.small h'.small h.spans h'.spans η0 agree
  obtain ⟨N, lt⟩ := exists_nat_gt (b / δ)
  have N0 : (0 : ℝ) < N := (div_pos b0 δ0).trans lt
  obtain ⟨α, α0, αδ, rfl⟩ : ∃ α > 0, α ≤ δ ∧ N * α = b :=
    ⟨b / N, div_pos b0 N0, (div_le_comm₀ δ0 N0).1 lt.le, mul_div_cancel₀ _ N0.ne'⟩
  let o (i : ℕ) := Q.horizontalVanishing p (i * α)
  let V (U : GaussianFoundations.Flag (W.Sub Unit)) (i : ℕ) := U ⊓ GaussianFoundations.Flag.ind (o i) ⊔ GaussianFoundations.Flag.ind (o (i + 1))
  have inside {i : ℕ} (lt : i < N) : (i + 1 : ℕ) * α ≤ 3 / 4 := le_trans (by gcongr; exact lt) b1
  have int (i) := (integrable_gap (V U i) (V U' i)).fun_add (integrable_gap (V U' i) (V U i))
  obtain ⟨t, mem, grid⟩ := exists_grid (integrable_finsetSum (.range N) fun i _ => int i)
    (fun _ => Finset.sum_nonneg fun _ _ => add_nonneg (GaussianFoundations.exc_nonneg ..) (GaussianFoundations.exc_nonneg ..)) τ0 (1 / 4) (n + 1)
  have low : t ≤ 3 / 4 := by linarith [mem.2]
  have anti (U : GaussianFoundations.Flag (W.Sub Unit)) : Antitone fun j : ℕ => U (t + j * τ) := fun _ _ le => GaussianFoundations.Flag.antitone U (by gcongr)
  have top : o 0 = ⊤ := horizontalVanishing_of_nonpos h.frame.fst (by simp)
  have inD (t i) : U' t ⊓ o i ⊔ o (i + 1) ∈ D := D.supClosed (D.infClosed (h'.spans.made D (fun Y _ => left Y) right t) (left _)) (left _)
  refine ⟨t, ⟨mem.1.le, low⟩, (Gates.sum_gain_le (o := o) (N := N) (fun j => h.flat _) (fun j => h'.flat _) (fun i => g.flat_horizontalVanishing h.frame.fst _)
    (anti U) (anti U') (fun _ _ le => antitone_horizontalVanishing (by gcongr)) top
    (by simpa [horizontalVanishing_of_nonpos h.frame.fst le_rfl] using h.layer_eq low le_rfl b0.le b1)
    (fun i lt => h'.layer_eq (by simpa) (by positivity) (by gcongr; simp) (inside lt))
    (step_eq_bot h.spans.inCap (by linarith [mem.1])) (step_eq_bot h'.spans.inCap (by linarith [mem.1])) e
    fun i j => within _ (inD ..) _ (inD ..)).trans ?_⟩
  have sum : ∑ i ∈ .range N, ∑ j ∈ .range (n + 1), dist (U (t + j * τ) ⊓ o i ⊔ o (i + 1)) (U' (t + j * τ) ⊓ o i ⊔ o (i + 1)) ≤
      N * (3 * α * η) / τ := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_) (grid.trans (div_le_div_of_nonneg_right ?_ τ0.le))
    · have pos : 0 < t + j * τ := add_pos_of_pos_of_nonneg (by linarith [mem.1]) (by positivity)
      obtain le | lt := le_or_gt (t + j * τ) 1
      · simp only [V, GaussianFoundations.Flag.sup_apply, GaussianFoundations.Flag.inf_apply, step_indic_of_mem _ pos le, GaussianFoundations.dist_eq_excess_add_excess, FiniteCoverTheory.Flags.d1_eq, le_refl]
      · rw [step_eq_bot h.spans.inCap lt, step_eq_bot h'.spans.inCap lt, _root_.dist_self]; exact add_nonneg (GaussianFoundations.exc_nonneg ..) (GaussianFoundations.exc_nonneg ..)
    · rw [integral_finsetSum _ fun i _ => int i]
      refine (Finset.sum_le_card_nsmul _ _ (3 * α * η) fun i lt => ?_).trans_eq (by simp)
      rw [integral_add (integrable_gap ..) (integrable_gap ..), ← gap_eq_integral, ← gap_eq_integral, ← FiniteCoverTheory.Flags.d1_eq]
      exact (layers (i * α) _ (by positivity) (by gcongr; simp) (by push_cast; linarith) (inside (Finset.mem_range.1 lt))).trans_eq
        (by push_cast; ring)
  have c : 0 ≤ g.ceiling (av g.L) := by rw [Gates.ceiling_eq]; positivity
  rw [g.price_defect_left_top_eq (neutral_iff.1 (Q.neutral_ord h.frame.fst) _), Host.left_embed.rk_eq, Q.len_ord h.frame.fst b0.le (by linarith)]
  linear_combination mul_le_mul_of_nonneg_right sum c

end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle.Lift.Fits
