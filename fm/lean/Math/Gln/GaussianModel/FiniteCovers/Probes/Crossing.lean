import Gln.GaussianModel.FiniteCovers.Probes.RemoteStripRanks
import Gln.GaussianModel.FiniteCovers.Probes.Layers

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

theorem Probes.ThinStripHypotheses.basic {w : ℕ} {h h' ξ ℓ η Q : ℝ} (T : ThinStripHypotheses w h h' ξ ℓ η Q) : 1 ≤ Q ∧ 0 < η ∧ 0 < ℓ ∧ ℓ ≤ 1 / 2 ∧ h' ∈ Ioo 0 h ∧ h * ℓ < w := by
  have Q1 := (one_le_exp (abs_nonneg ξ)).trans T.pos
  have q : 0 < Q⁻¹ := by positivity
  have l := q.trans_le T.length.1
  have e := l.trans_le T.length.2
  have p := q.trans_le T.thin.1
  have ph := pos_of_mul_pos_right (p.trans_le T.thin.2) (sq_nonneg η)
  exact ⟨Q1, e, l, by linarith [T.length.2, T.η_le], ⟨p, T.thin.2.trans_lt (mul_lt_of_lt_one_left ph (by nlinarith [T.η_le]))⟩, by linarith [T.width.1, mul_pos ph l]⟩

namespace Plane

theorem crossing_pair : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃h h' ξ ℓ η Q R b σ : ℝ⦄ ⦃m : Z → L.SubspaceFlag⦄, ThinStripHypotheses w h h' ξ ℓ η Q → 1 ≤ R → w ≤ b →
    letI φ : Z → ℝ := strip h ξ ℓ
    M.Free w φ → NearBoundedHeightSubbundle R (Q⁻¹ ^ 10) (M.poly w) → CellIn P.IsSubspaceOfW m → (∀ z, ‖m z‖ ^ 2 ≤ σ) → NearBoundedHeightFlag R (Q⁻¹ ^ 10) (cellFlag (P.K w) φ m) →
    P.Mostly (R * Q ^ C) fun p v => ∀ r > (0 : ℕ),
      letI β : Z → ℝ := strip h' (ξ + r * log p) ℓ
      letI red := redJets v ((h - h') * exp ξ * log p * P.D.ord p v) (P.K w β)
      |pair ((M.on w β).map red) ((cellFlag (P.K w) β fun z => m (z * (P.θ (p, v) ^ r)⁻¹)).map red) - pair (M.on w φ) (cellFlag (P.K w) φ m)| ≤
        C * (w * σ / b + b * (b * η + h * ℓ)) := by
  obtain ⟨C, H⟩ := P.layers_pair
  refine ⟨C + 2, fun M w h h' ξ ℓ η Q R b σ m T R1 wb f ⟨S, bS, hS, near⟩ c n G => ?_⟩
  obtain ⟨Q1, e, pl, l, th, lt⟩ := T.basic
  have pw := M.width_pos f.mass_lt
  have pb : 0 < b := f.fibred.pos.trans_le wb
  have ms : mass (strip h ξ ℓ : Z → ℝ) = h * ℓ := Layers.mass_strip pl.le
  have pm : 0 < h * ℓ := mul_pos (th.1.trans th.2) pl
  set φ : Z → ℝ := strip h ξ ℓ
  set F := cellFlag (P.K w) φ m
  obtain ⟨G, nearG, hG⟩ := G
  have anti (S) : Antitone fun t => S ⊓ P.mult w default (w + t) := fun _ _ l => inf_le_inf_left _ (P.mult_anti w _ (by linarith))
  let X := FlagTruncation.clip (anti (M.poly w)) (-w) 0
  have le : X ≤ M.V w := le_of_lt_steps fun s t l => (reg_le _ l).trans (by
    split_ifs; exacts [(M.V_eq_top (by linarith [f.mass_lt])).ge, M.le_V pw _ (by linarith), bot_le])
  have ge : M.mean ≤ (X.map (jet (P.K w φ))).mean + h * ℓ := by
    have : (M.on w φ).shift (-(h * ℓ)) ≤ X.map (jet _) := Flag.le_def.2 fun t => by
      rw [shift_apply, Flag.map_apply, Flag.map_apply, jet_le_iff, val_jet]
      refine le_trans ?_ (sup_le_sup_right (le_reg _ t) _)
      split_ifs; exacts [by simp, f.V_le _ (by linarith), (M.V_eq_bot (by linarith)).trans_le bot_le]
    have := mean_mono this
    rw [mean_shift, f.mean_on (ms ▸ pm), f.fibred.rk_jets_top (ms ▸ pm)] at this; linarith
  have cheap {Y : ℝ → L.Sub Unit} (a : Antitone Y) {x y} (h : ∀ t, Bdl (Y t) ∧ ht (Y t) ≤ R) : (FlagTruncation.clip a x y).In fun X => Bdl X ∧ ht X ≤ R :=
    FlagTruncation.in_truncation a (Degrees.closed R) ⟨Class.bot _, by simp; linarith⟩ ⟨Class.top _, by simp; linarith⟩ h
  have small : Q * Q⁻¹ ^ 10 ≤ Q⁻¹ ^ 5 := (show _ = Q⁻¹ ^ 9 by field_simp).trans_le (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ Q1) (by simp))
  refine (H (y := ![X, FlagTruncation.clip (FlagTruncation.antitone_val F) (-b) b]) (b := b) T R1 ((Nat.one_le_cast.2 pw).trans wb)
    (Fin.forall_fin_two.2 ⟨(FlagTruncation.lawSupportedIn_clip (anti (M.poly w)) (by simp)).mono (Icc_subset_Icc (neg_le_neg wb) pb.le), FlagTruncation.lawSupportedIn_clip (FlagTruncation.antitone_val F) (by linarith)⟩)
    (Fin.forall_fin_two.2 ⟨⟨FlagTruncation.clip (anti S) (-w) 0, ?_, cheap (anti S) fun t => ?_⟩, FlagTruncation.clip (FlagTruncation.antitone_val G) (-b) b, ?_, cheap (FlagTruncation.antitone_val G) hG⟩)).mono
    (by gcongr; simp) fun p g => ?_
  · refine (FlagTruncation.dist_truncation_le₂ (anti (M.poly w)) (anti S) (integrates_Ioc (a := -w) (b := 0) (by simp) (Q⁻¹ ^ 10)) (indicator_nonneg fun _ _ => by positivity) fun t m => ?_).trans ?_
    · rw [indicator_of_mem m]; exact (dist_inf_inf ..).trans (by rwa [dist_self, add_zero])
    · rw [zero_sub, neg_neg]; grw [T.width.2]; exact small
  · have u := P.neutral_of_const (P.const_mult w default (w + t))
    exact ⟨Bdl.inf bS u.1, (ht_inf_neutral bS u).trans hS⟩
  · refine (FlagTruncation.dist_truncation_le₂ (FlagTruncation.antitone_val F) (FlagTruncation.antitone_val G) (integrates_dist F G) (fun _ => dist_nonneg) fun t _ => ?_).trans
      (nearG.trans ((le_mul_of_one_le_left (by positivity) Q1).trans small))
    rw [← Jets.corank_mul_dist]; exact mul_le_of_le_one_left dist_nonneg (by simp [cork])
  filter_upwards [P.ae_translates g] with v t H r pr
  have t := t ξ r th ⟨pl.le, l⟩ lt
  set β : Z → ℝ := strip h' (ξ + r * log p) ℓ
  set a := (h - h') * exp ξ * log p * P.D.ord p v
  have sp := isSpec_redJets v a (P.K w β)
  have A := t.abs_trunc f.mass_lt.le c n pb
  have B := H r pr ![(M.on w β).map (redJets v a _), FlagTruncation.trunc b ((cellFlag (P.K w) β fun z => m (z * (P.θ (p, v) ^ r)⁻¹)).map (redJets v a _))] _ pm.le
    (Fin.forall_fin_two.2 ⟨(M.on_lawSupportedIn_Icc_of_mass_le (f.mass_lt.le.trans wb) w β).map _, FlagTruncation.trunc_lawSupportedIn_Icc pb.le _⟩)
    (Fin.forall_fin_two.2 ⟨fun s => (redAt v a).mono (le_sup_of_le_left (le s)), fun s => by
      refine ((redAt v a).mono (jet_le_iff.1 (congr($(FlagTruncation.map_clip F b) s)).le)).trans ?_
      change _ ≤ (FlagTruncation.trunc b _ s : Jets _).1
      rw [FlagTruncation.trunc_apply, FlagTruncation.trunc_apply]; split_ifs
      exacts [le_top, t.flag_le c s, by simpa using t.red_le isOpen_univ]⟩)
    (Fin.forall_fin_two.2 ⟨(sp.mean _).trans_le ((M.mean_on_le f.mass_lt t.fibred' (t.mass_pos (ms ▸ pm))).trans ge), by
      change (FlagTruncation.trunc b _).mean ≤ ((FlagTruncation.clip (FlagTruncation.antitone_val F) (-b) b).map (jet (P.K w φ))).mean + _
      rw [FlagTruncation.map_clip, FlagTruncation.trunc, FlagTruncation.trunc, mean_comp, mean_comp, sp.law, law_eq _ fun s => (law_Ici F s).trans (t.rk_flag c s).symm]; linarith⟩)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at B
  rw [FlagTruncation.map_clip] at B
  have D := (abs_pair_sub (FlagTruncation.trunc_lawSupportedIn_Icc pb.le F) (X.map (jet _)) (M.on w φ)).trans (mul_le_mul_of_nonneg_left
    (show _ ≤ h * ℓ by rw [Flag.dist_of_le (Flag.map_mono _ le), f.mean_on (ms ▸ pm)]; linarith) pb.le)
  simp only [(FlagTruncation.trunc b F).pair_comm] at D
  have s := (sq_nonneg _).trans (n 1)
  have z : 0 ≤ C * (w * σ / b) + b * (2 * b * η + h * ℓ) := by positivity
  rw [abs_le] at A B D ⊢; push_cast
  exact ⟨by linarith [A.1, B.1, D.1], by linarith [A.2, B.2, D.2]⟩

theorem passes : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃h h' ξ ℓ η Q R b σ : ℝ⦄ ⦃m m' : Z → L.SubspaceFlag⦄, ThinStripHypotheses w h h' ξ ℓ η Q → 1 ≤ R → w ≤ b →
    letI φ : Z → ℝ := strip h ξ ℓ
    M.Free w φ → NearBoundedHeightSubbundle R (Q⁻¹ ^ 10) (M.poly w) →
    (∀ x ∈ ({m, m'} : Set _), CellIn P.ConstW x ∧ (∀ z, ‖x z‖ ^ 2 ≤ σ) ∧ NearBoundedHeightFlag R (Q⁻¹ ^ 10) (cellFlag (P.K w) φ x)) →
    P.Mostly (R * Q ^ C) fun p v => ∀ r > (0 : ℕ),
      M.Passes w φ (strip h' (ξ + r * log p) ℓ) (P.θ (p, v) ^ r) m m' (C * (w * σ / b + b * (b * η + h * ℓ))) := by
  obtain ⟨C, H⟩ := P.crossing_pair
  refine ⟨2 * C + 1, fun M w h h' ξ ℓ η Q R b σ m m' T R1 wb f cost k => ?_⟩
  obtain ⟨Q1, e, pl, l, th, lt⟩ := T.basic
  obtain ⟨c, n, a⟩ := k m (.inl rfl)
  obtain ⟨c', n', a'⟩ := k m' (.inr rfl)
  refine ((H T R1 wb f cost (c.mono fun _ h => h.2) n a).and (H T R1 wb f cost (c'.mono fun _ h => h.2) n' a')).mono ?_ fun p g => ?_
  · have : 2 ≤ Q := le_of_one_div_le_one_div (by positivity) ((one_div Q).trans_le (T.length.1.trans l))
    rw [← mul_two, mul_assoc, pow_succ]; gcongr; omega
  filter_upwards [P.ae_translates g] with v t H r pr
  refine (t ξ r th ⟨pl.le, l⟩ lt).passes f.mass_lt.le c c' ?_
  have pb : 0 < b := f.fibred.pos.trans_le wb
  have s := (sq_nonneg _).trans (n 1)
  have ph := th.1.trans th.2
  have z : 0 ≤ w * σ / b + b * (b * η + h * ℓ) := by positivity
  push_cast; linarith [neg_le_of_abs_le (H.1 r pr), le_of_abs_le (H.2 r pr)]

theorem passes_at : ∃ C : ℕ, ∀ p ∈ P.good, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃h ε ξ ℓ Q R : ℝ⦄, (w : ℝ) ∈ Icc (mass M.ψ + 2) Q → ℓ ∈ Icc Q⁻¹ (1 / 2) →
    ε ∈ Icc Q⁻¹ (1 / 2) → Q⁻¹ ≤ h → h * log p ≤ 1 / 2 → 1 ≤ R → M.Free w (strip h ξ (log p)) → NearBoundedHeightSubbundle R (Q⁻¹ ^ 10) (M.poly w) →
    (placesOver P.D p).real {v | ¬∀ r > (0 : ℕ), ∀ (m : Z → L.SubspaceFlag) (σ : ℝ), ∀ b > 0, CellIn P.ConstW m → (∀ z, ‖m z‖ ^ 2 ≤ σ) →
      M.Passes w (strip h ξ ℓ) (strip ((1 - ε) * h) (ξ + r * log p) ℓ) (P.θ (p, v) ^ r) m 0
        (C * (w * σ / b + b * (log p / ℓ) * (h * log p + w * ε)))} ≤ R * Q ^ C / exp ξ := by
  refine ⟨11, fun p g M w h ε ξ ℓ Q R ⟨w2, wQ⟩ ⟨ℓQ, l⟩ ⟨εQ, e⟩ hQ small R1 f cost => ?_⟩
  have μ := mass_nonneg M.profile.profile
  have Q2 : 2 ≤ Q := by linarith
  have q : 0 < Q⁻¹ := by positivity
  have pl := q.trans_le ℓQ
  have pe := q.trans_le εQ
  have ph := q.trans_le hQ
  have lp := half_le_log p
  have pw := f.fibred.pos
  have PQ : Q⁻¹ ≤ log p := by linarith
  refine le_trans ?_ ((f.measure_le (ε := ε) (ℓ := ℓ) ph g ⟨pe, by linarith⟩ ⟨pl.le, by linarith⟩ (by linarith) (cost.mono le_rfl ?_)).trans ?_)
  rotate_left
  · calc _ ≤ Q⁻¹ ^ 4 := pow_le_pow_of_le_one q.le (by linarith) (by simp)
      _ = Q⁻¹ * (Q⁻¹ * Q⁻¹) / Q := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ (Q / (Q⁻¹ * Q⁻¹) + Q ^ 3) * (R / (Q⁻¹ * (Q⁻¹ * Q⁻¹) / Q) / (Q⁻¹ * Q⁻¹ * exp ξ * Q⁻¹)) := by gcongr; exact one_le_pow₀ (by linarith)
      _ = R * (Q ^ 10 * 2) / exp ξ := by field_simp; ring
      _ ≤ _ := by rw [pow_succ Q 10]; gcongr
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((P.ae_translates g).mono fun v t => mt fun H r _ m σ b pb c n => ?_))
  have t := t (w := w) (h := h) (h' := (1 - ε) * h) ξ r ⟨mul_pos (by linarith) ph, by nlinarith⟩ ⟨pl.le, l⟩ (by nlinarith)
  rw [show h - (1 - ε) * h = ε * h by ring] at t
  have fφ := f.part ph (x := ξ) (y := ℓ) le_rfl (by linarith)
  have ms : mass (strip h ξ ℓ : Z → ℝ) = h * ℓ := Layers.mass_strip pl.le
  have ms' : mass (strip ((1 - ε) * h) (ξ + r * log p) ℓ : Z → ℝ) = (1 - ε) * mass (strip h ξ ℓ : Z → ℝ) := by rw [ms, Layers.mass_strip pl.le, mul_assoc]
  generalize (strip h ξ ℓ : Z → ℝ) = φ, (strip ((1 - ε) * h) (ξ + r * log p) ℓ : Z → ℝ) = β, ε * h * exp ξ * log p * P.D.ord p v = a, P.θ (p, v) ^ r = u at *
  have pm : 0 < mass φ := ms ▸ mul_pos ph pl
  have c' : CellIn P.IsSubspaceOfW m := c.mono fun _ h => h.2
  have sp := isSpec_redJets v a (P.K w β)
  refine t.passes f.mass_lt.le c (.const ((isLat_class _).and (isLat_class _)).zero) ?_
  have A := neg_le_of_abs_le (t.abs_trunc f.mass_lt.le c' n pb)
  have B := FlagTruncation.pair_sub_le (y := M.on w φ) (z := cellFlag (P.K w) φ m) (y' := (M.on w β).map (redJets v a _))
    (z' := (cellFlag (P.K w) β fun z => m (z * u⁻¹)).map (redJets v a _)) pb.le
    (by rw [sp.mean, fφ.mean_on pm]; exact M.mean_on_le f.mass_lt t.fibred' (t.mass_pos pm)) (fun s => (sp.rk_eq _).trans (t.rk_flag c' s))
    (((integrates_rk_shift (M.on w φ) (3 * (h * log p))).add (integrates_Ioc (a := -w) (b := 0) (by simp) (5 * ε))).mul (log p / ℓ)) fun x s => by
      have anti := sub_nonneg.2 (rk_mono ((M.on w φ).antitone (le_add_of_nonneg_right (a := x) (b := 3 * (h * log p)) (by positivity))))
      by_cases k : x ∈ Ioc (-w : ℝ) 0
      · refine (t.rk_inf_le pm ms' pe.le c' (M.V w x) s).trans ?_
        rw [indicator_of_mem k, fφ.rk_on pm, fφ.rk_on pm, ← Flag.map_apply, fφ.rk_on pm, ms]
        grw [H x k]
        rw [mul_assoc, mul_div_mul_left _ _ ph.ne', mul_div_right_comm]
        linarith [le_mul_of_one_le_left pe.le ((one_le_div pl).2 (l.trans lp))]
      rw [indicator_of_notMem k, add_zero]
      refine le_trans ?_ (mul_nonneg (by positivity) anti)
      obtain k | k := not_and_or.1 k
      · simp [M.V_eq_top (t := x) (by linarith), sp.rk_eq, t.rk_flag c']
      · simp [M.V_eq_bot (not_le.1 k)]
  rw [t.fibred.rk_jets_top pm] at B
  have s := (sq_nonneg _).trans (n 1)
  have z : 0 ≤ 9 * (w * σ / b) + b * (log p / ℓ) * (5 * (h * log p) + w * ε) := by positivity
  simp only [Pi.zero_def, t.fibred.cellFlag_const, t.fibred'.cellFlag_const, Flag.map_zero, pair_zero_right]
  push_cast; linarith

end Plane
end FiniteCoverTheory
