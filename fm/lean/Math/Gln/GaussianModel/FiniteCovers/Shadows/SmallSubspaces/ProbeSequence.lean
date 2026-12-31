import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.LimitHypotheses
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Finset Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Ω : SubField L} {n N : ℕ} {t ε γ : ℝ}

namespace Probe
variable (P : Probe L Z)

def cov (H : L.Sheaf Unit) (X : L.Sub Unit) (v : L.Place) : ℝ := P.layerCorank 0 1 (H ⊔ sheaf X) v - (1 - rk X) * P.layerCorank 0 1 H v

def slice (n : ℕ) (H : L.Sheaf Unit) (s : ℕ) : L.Sheaf Unit := ideal ((↑(s - 1) / n : ℝ) • P.J) • H

theorem antitone_slice (n H) : Antitone (P.slice n H) := fun _ _ l =>
  smul_le_smul_left (by simp) (by have := P.nonneg; gcongr)

variable {P} in
theorem Good.cov_le {v} (g : P.Good v) (p : 0 < t) (n0 : 0 < n) (l : t ≤ 1 / n) (H) {X} (x : Bdl X) :
    n * P.cov H X v ≤ P.meet t n (P.slice n H) X v - rk X * P.meet t n (P.slice n H) ⊤ v + 2 := by
  have o := g.pos
  let ℓ (G : L.Sheaf Unit) (c : ℝ) (s : ℕ) := n / order P.J v * lenTo G v ((1 + (c - s) / n) * order P.J v)
  have step G {c : ℝ} (c0 : 0 ≤ c) {s} (m : s < n) : 1 - tail G v ((1 + (c - (s + 1)) / n) * order P.J v) ≤ ℓ G c s - ℓ G c (s + 1) ∧
      ℓ G c s - ℓ G c (s + 1) ≤ 1 - tail G v ((1 + (c - s) / n) * order P.J v) := by
    have m : (s + 1 : ℝ) ≤ n := mod_cast m
    have a : 0 ≤ (1 + (c - (s + 1)) / n) * order P.J v := mul_nonneg (by field_simp; linarith) o.le
    have b : (1 + (c - (s + 1)) / n) * order P.J v ≤ (1 + (c - s) / n) * order P.J v := by gcongr; simp
    simp only [ℓ, ← mul_sub, Nat.cast_succ]; constructor
    · grw [← le_lenTo_sub G v a b, Nat.card_unique]; exact le_of_eq (by field_simp; ring)
    · grw [lenTo_sub_le G v a b, Nat.card_unique]; exact le_of_eq (by field_simp; ring)
  have tl (G : L.Sheaf Unit) {s : ℕ} (m : s < n) {c : ℝ} (c0 : 0 ≤ c) : P.above c (P.slice n G (1 + s)) v = tail G v ((1 + c - s / n) * order P.J v) := by
    have : (s / n : ℝ) ≤ 1 + c := (div_le_one_of_le₀ (mod_cast m.le) n.cast_nonneg).trans (by simpa)
    rw [above, slice, (g.hasOrder.smul (by positivity)).tail_smul G (by positivity)]; simp [o, this.not_gt, sub_mul]
  have k (s) (m : s ∈ range n) : (1 - rk X) * (ℓ H 0 s - ℓ H 0 (s + 1)) + rk X - (ℓ (H ⊔ sheaf X) 2 s - ℓ (H ⊔ sheaf X) 2 (s + 1)) ≤
      rk (P.layer t v (P.slice n H (1 + s)) ⊓ redAt v _ X) - rk X * rk (P.layer t v (P.slice n H (1 + s))) := by
    rw [mem_range] at m
    have a : ℓ H 0 s - ℓ H 0 (s + 1) ≤ rk (P.layer t v (P.slice n H (1 + s))) := by
      grw [(step H le_rfl m).2, g.rk_layer p, P.corank_le_tail zero_le_one p o, Nat.card_unique, Nat.cast_one]
      exact sub_le_sub_left (by simpa [above, neg_div, sub_eq_add_neg] using (tl H m le_rfl).le) 1
    have b : P.layer t v (P.slice n H (1 + s)) ⊔ redAt v _ X ≤ P.layer t v (P.slice n (H ⊔ sheaf X) (1 + s)) := by
      rw [← g.layer_sheaf p x, ← g.layer_inf_ideal p (sheaf X), ← smul_sheaf (by simp)]
      refine sup_le (Lax.mono _ (smul_le_smul_right (by simp) le_sup_left)) (Lax.mono _ (le_trans ?_ (smul_le_smul_right (by simp) le_sup_right)))
      simpa [slice, n0.ne'] using P.antitone_slice n (sheaf X) (by omega : 1 + s ≤ 1 + n)
    have b := rk_mono b
    grw [g.rk_layer p, ← g.above_le_corank p, ← P.above_anti l, tl _ m (by positivity), eq_sub_of_add_eq (rk_sup_add_inf ..), Spec.rk_eq, Nat.card_unique, Nat.cast_one] at b
    have c := (step (H ⊔ sheaf X) zero_le_two m).1
    rw [show (1 + (2 - (s + 1)) / n : ℝ) = 1 + 1 / n - s / n by ring] at c
    linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 (rk_le_one X))]
  have k := sum_le_sum k
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_range_sub', sum_range_sub', sum_sub_distrib, ← mul_sum] at k
  have a := (step (H ⊔ sheaf X) zero_le_two n0).2.trans (sub_le_self _ (tail_nonneg ..))
  have b := (step (H ⊔ sheaf X) zero_le_one n0).2.trans (sub_le_self _ (tail_nonneg ..))
  have c : 0 ≤ ℓ (H ⊔ sheaf X) 2 n := mul_nonneg (by positivity) (lenTo_nonneg ..)
  simp only [meet, score, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, cov, layerCorank_eq]
  simp [ℓ, show (2 - 1 : ℝ) = 1 by norm_num, div_eq_mul_inv, n0.ne'] at k a b c ⊢; linarith

end Probe

namespace Probes
variable {D : Probes L Z} {A : ℕ → Set L.Place}

theorem exists_likely (e : 0 < ε) (h : ∀ i, ε < (D.P i).μ.real (A i)) : ∃ V, ∃ p > 0, D.Likely A V p ∧ (D.cell V).Nonempty := by
  obtain ⟨p, p0, l⟩ := exists_pos_mul_lt (half_pos e) D.C
  lift p to NNReal using p0.le
  choose V v a b using fun i => hahn_decomposition (((D.P i).μ.restrict (A i)).map (D.P i).ζ) (p • (D.P i).μ.map (D.P i).ζ)
  refine ⟨V, p, p0, fun i => ⟨v i, fun W w s => ?_⟩, cell_nonempty.2 ⟨_, half_pos e, .of_forall fun i => ?_⟩⟩
  · simpa [Measure.map_apply (D.P i).measurable w, (D.P i).measurable w, Measure.real] using ENNReal.toReal_mono (measure_ne_top _ _) (a i W w s)
  have k : (D.P i).μ.real (A i \ (D.P i).ζ ⁻¹' V i) ≤ p * (D.P i).μ.real ((D.P i).ζ ⁻¹' V i)ᶜ := by
    simpa [Measure.map_apply (D.P i).measurable (v i).compl, (D.P i).measurable (v i), Measure.real, Set.sdiff_eq_compl_inter] using
      ENNReal.toReal_mono (measure_ne_top _ _) (b i _ (v i).compl subset_rfl)
  grw [← le_measureReal_sdiff, D.real_le i _ᶜ] at k; linarith [h i]

theorem exists_le [Integers.Large L] (o : ∀ i, (D.P i).Over Ω) (h : Closure Ω) {H : ℕ → L.Sheaf Unit} {X : ℕ → ℕ → L.Sub Unit} (m : D.Made Ω H)
    (x : ∀ u, smalls D.𝒰 ⊤ (X u)) (s : ∀ i, Steps N (X · i)) (one : ∀ i, X 1 i = ⊤)
    (flat : ∀ i Y, Ω Y → score N (X · i) Y ≤ score N (X · i) ⊤ * rk Y + γ) (e : 0 < ε) :
    ∃ i, (D.P i).μ.real {v | γ + ε < ∑ u ∈ Icc 1 N, (D.P i).cov (H i) (X u i) v} ≤ ε := by
  by_contra! big
  obtain ⟨V, p, p0, like, ne⟩ := exists_likely e big
  obtain ⟨𝕜, _, _, Λ, _, cl⟩ := exists_limit_field D.le_atTop h.exists_near_pow
  obtain ⟨k, _, _, Λ', _, -⟩ := exists_limit_field (Ω := (⊤ : SubField L)) D.le_atTop fun {ι _ _ Y} _ b => ⟨Y, trivial, b, by
    obtain _ | _ := isEmpty_or_nonempty ι
    · simp [rk_eq_zero.1 (le_antisymm (by simpa using rk_le_card Y) (rk_nonneg Y))]
    · exact add_le_add le_rfl (le_mul_of_one_le_left (ht_nonneg b) (mod_cast Nat.card_pos))⟩
  obtain ⟨j, hj⟩ := exists_incl Λ Λ' smalls_top
  choose f hf using fun y : D.Pt => y.exists_emb Λ'
  obtain ⟨n, large, n0⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const e).eventually_gt_atTop (N * (2 * N + 4))).and (eventually_gt_atTop 0)).exists
  let μ s := D.value fun i => (D.P i).slice n (H i) s
  have loc s : D.locals Ω (μ s) := Made.locals fun i => Probe.sheaves_smul (m i) ((D.P i).isDiv_self.smul (by positivity))
  obtain ⟨y, bad, le⟩ := Fields.exists_le (Φ := fields o h (Λ := Λ) (f := fun y => (f y).comp j) fun y _ _ _ s => by rw [SitedFieldEmbedding.comp_apply, hj s, hf y (smalls_top s)])
    (j := j) (e := f) (N := N) (γ := γ) (X := fun u => Λ'.lim (X u)) (cl ‹_› h) p0 (fun _ _ => rfl) (isOpen_cell fun i => (like i).1) ne
    (fun _ => raises o h _ hj (fun y => hf y) like p0)
    (cumulativeSteps_mem (Q := D.algebraic Ω) (C := fun s y => Pt.Λ y |>.lim (μ s)) (fun s => ⟨_, loc s, fun _ => rfl⟩) n) (fun _ => steps_cumulativeSteps ..)
    ⟨fun _ _ l => Λ'.lim_mono (x _) (x _) (.of_forall fun i => (s i).anti l), by simp [funext fun i => (s i).top], fun l => by simp [funext fun i => (s i).bot l]⟩
    (by simp [funext one]) fun Y => by
      obtain ⟨Y, y, rfl⟩ := Λ.surjective Y
      rw [hj y, ← Λ'.lim_top]
      exact le_of_tendsto_of_tendsto' (tendsto_score_limit Λ' x (smalls_top y) N)
        (((tendsto_score_limit Λ' x (Families.top _) N).mul (Λ.tendsto_rk y)).add_const γ) fun i => flat i _ (y.1 i).1
  have loc s := locals_top (loc s)
  simp only [← lim_cumulativeSteps y.Λ loc, hf y (x _)] at le; rw [← y.Λ.lim_top, ← Λ'.lim_top] at le
  obtain ⟨ξ, lt, bad, ⟨g, t⟩, _, l⟩ := (((tendsto_finsetSum (Icc 1 N) fun u _ => tendsto_score_limit y.Λ (cumulativeSteps_mem loc n) (locals_smalls (x u)) n).eventually_lt
    ((((tendsto_score_limit Λ' x (Families.top _) N).comp (D.tendsto_i.mono_left y.le)).mul (tendsto_score_limit y.Λ (cumulativeSteps_mem loc n) (Families.top _) n)).add_const
      (n * (γ + ε) - 2 * N)) (by linarith)).and (Eventually.and bad (y.le (D.most_good.and (D.tendsto_t (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / n))))))).exists
  have eq W : score n (cumulativeSteps n (μ · ξ)) W = score n (μ · ξ) W := sum_congr rfl fun s m => by
    rw [cumulativeSteps_eq (X := (μ · ξ)) (fun _ _ l => Lax.mono _ (Probe.antitone_slice _ _ _ l)) (by grind) (mem_Icc.1 m).2]
  have k := sum_le_sum (s := Icc 1 N) fun u _ => g.cov_le t n0 l.le (H ξ.i) ((x u).1 ξ.i).2
  simp only [eq, Function.comp] at lt; rw [score] at lt
  simp [sum_add_distrib, ← mul_sum, ← sum_mul, Probe.meet, μ, value, red] at k lt
  linarith [mul_le_mul_of_nonneg_left bad.out.le n.cast_nonneg]

end Probes
end FiniteCoverTheory.Shadows
