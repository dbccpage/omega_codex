import Gln.GaussianModel.FiniteCovers.Averages.Values.ShearerInequality
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Congruence

noncomputable section
namespace FiniteCoverTheory.LieCells
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Stage
open GaussianFoundations.SlidingFunctions.Cells.Crossing hiding fills_place fills_small stage_crossing
open GaussianFoundations.Integers (PrimePlace placesOver window log_prime_pos)
open GaussianFoundations.Rules (IsOpenProfile mass)
open GaussianFoundations.Motives.Marks (MeanLE)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : SlidingFunctions.Cells.Stage D Z} {h a τ r ξ e d P : ℝ} {n : ℕ}
  {p : Nat.Primes} {X Q : L.Sub Unit} {v : L.Place}

variable (A) in
def Spans (h : ℝ) (p : Nat.Primes) (v : L.Place) (a : ℝ) : Prop := ∀ ξ, ∃ N : (Loc v a).Sub Unit, A.w * (1 - rk N) = h * log p ∧
  ∀ U, mass A.inner * exc U N ≤ ∫ z in Z.pos ⁻¹' Ico ξ (ξ + log p + A.ι), exc U (redAt v a (A.K h z))

theorem ae_spans (g : p ∈ A.C.good) (ph : 0 < h) (l : h ≤ A.R) (w : h * log p < A.w) : ∀ᵐ v ∂placesOver D p, ∀ a > 0, Spans A h p v a := by
  filter_upwards [A.C.apart_all p g, ae_liesOver D p] with v apart o a pa ξ
  let V := Z.pos ⁻¹' Ioo (ξ + A.ι - A.t) (ξ + A.ι - A.t + log p)
  let R (U : Set Z) := redAt v a (A.C.K A.w (constIndicatorProfile h U))
  have oV : IsOpen V := isOpen_Ioo.preimage Z.continuous_pos
  have bV : Bornology.IsBounded V := (Z.isCompact_setOf_pos_mem_Icc _ _).isBounded.subset (preimage_mono Ioo_subset_Icc_self)
  have prof {U} (o : IsOpen U) (s : U ⊆ V) := Motives.Local.isOpenProfile_constIndicatorProfile_Icc ph.le o (s.trans (preimage_mono Ioo_subset_Icc_self))
  have whole : mass (constIndicatorProfile h V) = h * log p := by simp [V, Motives.Values.mass_constIndicatorProfile_preimage, (log_prime_pos p).le, mul_comm]
  have sub {U U' : Set Z} (s : U ⊆ U') : constIndicatorProfile h U ≤ constIndicatorProfile h U' := indicator_le_indicator_of_subset s fun _ => ph.le
  have fits {U} (o : IsOpen U) (s : U ⊆ V) : mass (constIndicatorProfile h U) < A.w :=
    (Rules.mass_mono (prof o s).profile (prof oV le_rfl).profile (sub s)).trans_lt (whole ▸ w)
  have rank {U} (o : IsOpen U) (s : U ⊆ V) : rk (R U) = 1 - mass (constIndicatorProfile h U) / A.w := (Spec.rk_eq ..).trans (A.C.rk_K (prof o s) (fits o s))
  have anti {U' U} (o' : IsOpen U') (o : IsOpen U) (s' : U' ⊆ U) (s : U ⊆ V) : R U ≤ R U' :=
    (redAt v a).mono (A.C.K_anti (prof o' (s'.trans s)) (prof o s) (fits o s) (sub s'))
  have union {U B} (oU : IsOpen U) (oB : IsOpen B) (s : U ⊆ V) (t : B ⊆ V) (d : Disjoint U B) : R (U ∪ B) = R U ⊓ R B := by
    have u := union_subset s t; have ou := oU.union oB
    have top : constIndicatorProfile h U ⊔ constIndicatorProfile h B ≤ constIndicatorProfile h V := sup_le (sub s) (sub t)
    have e : R U ⊔ R B = ⊤ := o.regular.sup_eq_top pa <| apart A.w _ _ _ (prof oU s) (prof oB t)
      ((Rules.mass_mono ((prof oU s).sup (prof oB t)).profile (prof oV le_rfl).profile top).trans_lt (whole ▸ w))
      (funext fun z => by by_cases m : z ∈ U; exacts [by simp [constIndicatorProfile, m, disjoint_left.1 d m, ph.le], by simpa [constIndicatorProfile, m] using (prof oB t).nonneg z])
      fun x k => mem_of_indicator_ne_zero (s := V) (k.trans_le (top x)).ne'
    have add : mass (constIndicatorProfile h (U ∪ B)) = mass (constIndicatorProfile h U) + mass (constIndicatorProfile h B) := by
      rw [constIndicatorProfile, indicator_union_of_disjoint d]; exact integral_add (prof oU s).profile.integrable (prof oB t).profile.integrable
    have := rk_sup_add_inf (R U) (R B)
    refine eq_of_le_of_rk_le (le_inf (anti oU ou subset_union_left u) (anti oB ou subset_union_right u)) ?_
    rw [e, rank oU s, rank oB t] at this; rw [rank ou u, add, add_div]; simp at this; linarith
  refine ⟨R V, by have := A.w_pos; rw [rank oV le_rfl, whole]; field_simp; ring, fun X => ?_⟩
  have ent : IsEntropy V fun U => exc X (R U) := by
    refine ⟨?_, fun a b c d => excess_mono₃ le_rfl (anti a b c d), fun {U' U B} o' oU oB s' s t d => ?_, fun {U} o s n => ?_⟩
    · simp [show R ∅ = ⊤ from eq_of_le_of_rk_le le_top (by simp [rank, constIndicatorProfile, mass])]
    · have := excess_mono₃ (inf_le_inf_left X (anti o' oU s' s)) (le_refl (R B))
      simp only [union oU oB s t d, union o' oB (s'.trans s) t (d.mono_left s'), excess_eq_rank_sub_rank_inf₂, inf_assoc] at this ⊢; linarith
    · rw [eq_of_le_of_rk_le (anti o oV s le_rfl)]
      rw [rank o s, rank oV le_rfl, show mass (constIndicatorProfile h U) = mass (constIndicatorProfile h V) from
        integral_congr_ae (indicator_ae_eq_of_ae_eq_set (ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 s], n⟩))]
  have oc : IsOpen {x | 0 < A.inner x} := A.open_inner.lsc.isOpen_preimage 0
  have fin : volume {x | 0 < A.inner x} ≠ ⊤ :=
    ne_top_of_le_ne_top A.open_inner.compact.measure_ne_top (measure_mono fun x m => subset_tsupport _ (ne_of_gt m))
  have ms : MeasurableSet (Z.pos ⁻¹' Ico ξ (ξ + log p + A.ι)) := Z.measurable_pos measurableSet_Ico
  rw [← integral_indicator ms]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (exc_nonneg ..)) (ent.shearer oV bV oc fin (IntegrableOn.integrable_indicator ?_ ms) fun z => ?_)
  · exact (integral_mono A.open_inner.profile.integrable ((integrableOn_const fin).integrable_indicator oc.measurableSet)
      (le_indicator (fun x _ => (A.inner_le x).trans (A.outer_le x)) fun x (n : ¬0 < A.inner x) => not_lt.1 n)).trans (integral_indicator_one oc.measurableSet).le
  · exact ((continuous_excess₃ continuous_const ((redMap v _).continuous.comp (A.uniformContinuous_K ph.le l).continuous)).continuousOn.integrableOn_compact
      (Z.isCompact_setOf_pos_mem_Icc _ _)).mono_set (preimage_mono Ico_subset_Icc_self)
  refine le_indicator_apply (fun _ => excess_mono₃ le_rfl ((redAt v a).mono (A.C.K_anti (prof (oV.inter (oc.preimage (by fun_prop))) inter_subset_left)
    (A.isOpen_outer ph.le z) (A.fits l z) (indicator_le' (fun x m => le_mul_of_one_le_right ph.le (A.outer_eq m.2).ge)
      fun x _ => (A.isOpen_outer ph.le z).nonneg x)))) fun n => ?_
  rw [eq_empty_of_forall_notMem (s := V ∩ _) fun x m => n ?_]
  · exact ent.empty.le
  · have := A.pos_mem (m.2.out.trans_le (A.inner_le _)); simp at this; constructor <;> linarith [m.1.1, m.1.2]

instance instIsFiniteMeasureCarrierRestrictVolumePreimageRealPosIco (a b : ℝ) : IsFiniteMeasure (volume.restrict (Z.pos ⁻¹' Ico a b)) := isFiniteMeasure_restrict.2 (by simp [Z.volume_preimage_pos])

theorem integral_of_periods {u : Z → ℝ} (b : BddReal u) (low : ∀ z, -1 ≤ u z) (l : 1 / 2 ≤ P) (n : ∀ s ≥ ξ, Nearly (onBand Z s) e (0 ≤ u ·))
    (k : ∀ s ≥ ξ, ∫ z in Z.pos ⁻¹' Ico s (s + P), u z ≤ d) : ∫ z in unitBand Z ξ, u z ≤ 2 * (d + (P + 1) * e) := by
  have pe := (n ξ le_rfl).nonneg
  have int s t : IntegrableOn (fun z => max (u z) 0) (Z.pos ⁻¹' Ico s t) := BddReal.integrable (by fun_prop)
  have one (s) (m : ξ ≤ s) : ∫ z in Z.pos ⁻¹' Ico s (s + P), max (u z) 0 ≤ d + (P + 1) * e := by
    have long (N : ℕ) : Nearly (volume.restrict (Z.pos ⁻¹' Ico s (s + N))) (N * e) (0 ≤ u ·) := by
      induction N with
      | zero => simp [Nearly]
      | succ N ih =>
        rw [Nat.cast_succ, ← add_assoc, ← Ico_union_Ico_eq_Ico (b := s + N) (by simp) (by simp), preimage_union,
          Measure.restrict_union (Ico_disjoint_Ico_same.preimage _) (band_measurableSet ..), Nearly, measureReal_add_apply, add_one_mul]
        exact add_le_add ih (n (s + N) (m.trans (by simp)))
    have : Nearly (volume.restrict (Z.pos ⁻¹' Ico s (s + P))) _ (0 ≤ u ·) := (ENNReal.toReal_mono (by finiteness)
      (Measure.restrict_mono (preimage_mono (Ico_subset_Ico_right (by simp [Nat.le_ceil]))) le_rfl _)).trans (long ⌈P⌉₊)
    have := (this.imp (Q := fun z => max (u z) 0 - u z ≤ 0) (by simp)).integral_le le_rfl zero_le_one fun z => by grind
    grw [integral_sub (int _ _) b.integrable, (Nat.ceil_lt_add_one (by linarith)).le] at this; linarith [k s m]
  have two := integral_mono_measure (f := fun z => max (u z) 0) ((Measure.restrict_mono (s := unitBand Z ξ) (μ := volume)
    (s' := Z.pos ⁻¹' Ico ξ (ξ + P) ∪ Z.pos ⁻¹' Ico (ξ + 1 / 2) (ξ + 1 / 2 + P)) (by clear * - l; simp only [unitBand]; grind) le_rfl).trans
      (Measure.restrict_union_le _ _)) (.of_forall fun _ => le_max_right ..) (Integrable.add_measure (int _ _) (int _ _))
  rw [integral_add_measure (int _ _) (int _ _)] at two
  exact (integral_mono b.integrable (int _ _) fun _ => le_max_left ..).trans (two.trans (by linarith [one ξ le_rfl, one (ξ + 1 / 2) (by simp)]))

theorem fills_place {Ξ F} (x : A.Level τ r X) (low : A.Low F τ Ξ) (spans : Spans A h p v a) (m : h ∈ Icc A.R⁻¹ (A.R / 2))
    (f : A.R⁻¹ ≤ exp (ξ - 1)) (pe : 0 ≤ e) (vanish : ∀ y, ξ - 1 ≤ Z.pos y → redAt v a Q ≤ redAt v a (A.K h y))
    (rank : A.w * (1 - rk (redAt v a Ξ ⊔ redAt v a Q)) ≤ (1 - r) * ((1 + A.ε) * (h * log p)) + e) :
    BddReal (filled A h Ξ v a) ∧ r - 8 * log p * (22 * A.ε + 4 / h * e) ≤ ∫ z in unitBand Z ξ, filled A h Ξ v a z := by
  have ph := (inv_pos.2 A.R_pos).trans_le m.1; have pε := A.ε_pos; have pι := A.ι_pos; have half := half_le_log p; have pμ := A.μ_pos; have pw := A.w_pos
  have l : h ≤ A.R := by linarith [m.2]
  have bdd : BddReal (filled A h Ξ v a) := ⟨funext (filled_eq ph l v _) ▸ ((continuous_excess₃ continuous_const
    ((redMap v _).continuous.comp (A.uniformContinuous_K ph.le l).continuous)).div_const _).measurable,
    1, fun _ => (abs_of_nonneg (share_nonneg ..)).trans_le (share_le_one ..)⟩
  have key (s) (j : s ≥ ξ) : ∫ z in Z.pos ⁻¹' Ico s (s + (log p + A.ι)), r + 13 * A.ε - filled A h Ξ v a z ≤ 18 * A.ε * log p + e / h := by
    obtain ⟨N, rN, k⟩ := spans s
    specialize k (redAt v a Ξ ⊔ redAt v a Q)
    rw [add_assoc, setIntegral_congr_fun (g := fun z => h * A.μ * filled A h Ξ v a z) (Z.measurable_pos measurableSet_Ico) fun z i => by
      simp only [filled_eq ph l, exc, sup_assoc, sup_of_le_right (vanish z (by linarith [i.1]))]; field_simp, integral_const_mul] at k
    rw [integral_sub (integrable_const _) bdd.integrable, setIntegral_const, show volume.real (Z.pos ⁻¹' Ico s (s + (log p + A.ι))) = log p + A.ι by
      simp [Measure.real, Z.volume_preimage_pos]; positivity, smul_eq_mul]
    have n : 0 ≤ ∫ z in Z.pos ⁻¹' Ico s (s + (log p + A.ι)), filled A h Ξ v a z := integral_nonneg fun _ => share_nonneg ..
    generalize ∫ z in Z.pos ⁻¹' Ico s (s + (log p + A.ι)), filled A h Ξ v a z = I at *
    have pm := A.mass_pos
    grw [A.μ_le, μ', ← sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)] at k
    field_simp at k
    have : (1 + A.ε) * h * (r * log p - A.ε * log p - e / h) ≤ (1 + A.ε) * h * I := by
      rw [mul_sub, mul_assoc _ h (e / h), mul_div_cancel₀ _ ph.ne']; linarith [show 0 ≤ A.ε * e + A.ε ^ 2 * h * log p by positivity]
    nlinarith only [le_of_mul_le_mul_left this (by positivity), x.mem.2, A.small, A.ι_le_inv, A.inv_le, pι, pε, half]
  have := integral_of_periods (by fun_prop) (fun z => by linarith [x.mem.1, show filled A h Ξ v a z ≤ 1 from share_le_one ..]) (by linarith)
    (fun s k => (x.share_le low m (f.trans (exp_le_exp.2 (by linarith)))).imp fun z k =>
      sub_nonneg.2 (le_trans (by grw [filled_eq ph l, excess_redAt_le, share, A.rk_K ph.le l, sub_sub_cancel]) k)) key
  rw [integral_sub (integrable_const _) bdd.integrable] at this
  simp only [integral_const, probReal_univ, smul_eq_mul] at this
  rw [div_mul_comm]; exact ⟨bdd, by nlinarith only [this, half, pε, A.ι_small, div_nonneg pe ph.le]⟩

theorem fills_small (x : A.Level τ r X) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 10 ≤ exp (ξ - 1)) (small : log p ≤ A.ε⁻¹)
    (g : p ∈ A.C.good) (wide : 2 * h * log p + 4 * A.b ≤ A.w) : Fills A h ξ p τ r (8 * log p * (22 * A.ε + 8 * A.ε / h)) := by
  have pR := A.R_pos; have ph := (inv_pos.2 pR).trans_le m.1; have pε := A.ε_pos; have pP := log_prime_pos p; have pw := A.w_pos
  have l : h ≤ A.R := by linarith [m.2]
  have two := mul_le_mul_of_nonneg_right (show A.ε ≤ 1 by linarith [A.small]) (mul_pos ph pP).le
  have mem : (1 + A.ε) * (h * log p) ∈ Ioc (h * log p) A.w := by constructor <;> linarith [mul_pos pε (mul_pos ph pP), A.b_pos]
  obtain ⟨T, mult⟩ := A.C.chain_all p g A.w (mod_cast pw)
  obtain ⟨F, Ξ, low, rank⟩ := x.chain small mult (c := (1 + A.ε) * (h * log p)) ⟨by positivity, by linarith⟩
  rw [exc, mult.2.2.1 _ ⟨by positivity, mem.2⟩, mul_sub, mul_sub, mul_div_cancel₀ _ pw.ne'] at rank
  have nT := (mult.2.1 ((1 + A.ε) * (h * log p))).1
  have i := integrable_filled (X := Ξ) (p := p) (ξ := ξ) ph l
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = A.ε * h * log p * exp (ξ - 1 - A.t) := ⟨_, rfl⟩
  have pΔ : 0 < Δ := by rw [hΔ]; positivity
  have b := low.trimmed.bdl
  have c := (cost_lengthBound_sup b nT.1).le (K := A.R ^ 4 * exp (-A.t))
    (by linarith [low.trimmed.ht_le (by positivity), nT.2, ht_nonneg (Bdl.sup b nT.1), ht_nonneg (Bdl.inf b nT.1)])
  replace c := ((Marks.mean_over (D := D) c p pΔ).mul pw.le).le (b := A.ε) (by
    grw [hΔ, sub_eq_add_neg _ A.t, exp_add, ← f, ← half_le_log p, ← m.1, A.w_le, ← A.inv_le]; field_simp; linarith [A.gap 0 2])
  refine ⟨F, Ξ, low, ?_⟩
  suffices k : MeanLE (placesOver D p) (8 * log p * (22 * A.ε + 8 * A.ε / h))
      fun v => r - ∫ z in unitBand Z ξ, filled A h Ξ v (D.thick (h / 4) (Z.pos z - A.t) (p, v)) z by
    have := k.integral_le ((integrable_const r).sub i.integral_prod_left)
    rw [integral_sub (integrable_const _) i.integral_prod_left] at this
    rw [integral_prod _ i]; simp only [integral_const, probReal_univ, smul_eq_mul] at this; linarith
  refine (((c.mul (c := 4 / h) (by positivity)).add (.const _ (22 * A.ε + 4 / h * A.ε))).mul (c := 8 * log p) (by positivity)).mono
    (le_of_eq (by rw [probReal_univ]; ring)) ?_
  filter_upwards [i.prod_right_ae, ae_liesOver D p, mult.2.2.2, ae_spans g ph l (mem.1.trans_le mem.2)] with v i o vanish apart
  have po := o.pos; have pa := mul_pos pΔ po
  replace vanish (z) (k : ξ - 1 ≤ Z.pos z) : redAt v (Δ * D.ord p v) (T ((1 + A.ε) * (h * log p))) ≤ redAt _ _ (A.K h z) := by
    refine ((vanish _ h (Z.pos z - A.t) _ (A.isOpen_outer ph.le z) (A.fits l z) ph (le_indicator (fun _ _ => mul_le_of_le_one_right ph.le (A.outer_le _))
      fun x n => mul_nonpos_of_nonneg_of_nonpos ph.le (not_lt.1 fun q => n ?_)) mem).mono (by grw [hΔ, k]; linarith)).le o.regular pa
    have := A.pos_mem q; simp at this; constructor <;> linarith [A.ι_small]
  generalize T ((1 + A.ε) * (h * log p)) = Q at rank vanish ⊢
  have loss : 0 ≤ rk (Ξ ⊔ Q) - rk (redAt v (Δ * D.ord p v) Ξ ⊔ redAt _ _ Q) := sub_nonneg.2 ((rk_mono ((redAt _ _).sup_le ..)).trans (by simp))
  obtain ⟨bdd, k⟩ := fills_place x low (apart _ pa) m (by linarith [m.1, A.le_pow 10]) (add_nonneg pε.le (mul_nonneg pw.le loss)) vanish (by linarith)
  have deeper := setIntegral_mono_on bdd.integrable i (band_measurableSet Z ξ) fun z k => by
    simp only [filled_eq ph l]
    exact div_le_div_of_nonneg_right (exc_redAt_le_exc_redAt_of_le o.regular pa (hΔ ▸ Marks.thick_le (ω := (p, v)) o (by positivity) (by nlinarith only [A.small, ph])
      (by linarith only [k.1])) ..) (mul_pos ph A.μ_pos).le
  linarith only [k, deeper]

theorem stage_crossing (l : A.HasLevels) (big : (100 : ℝ) ≤ n) (small : A.ε ≤ ((n : ℝ) ^ 3)⁻¹) (m : h ∈ Icc (n : ℝ)⁻¹ n) (f : A.R ^ 20 ≤ exp ξ)
    (g : p ∈ A.C.good) (c : A.R ^ 6 ≤ log p ∨ log p * A.ε ≤ ((n : ℝ) ^ 3)⁻¹ ∧ 2 * h * log p + 4 * A.b ≤ A.w)
    (H : ∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D A.Y A.C.frob (window D 1 P) h A.t ξ' ≤ d) (k : ℕ) :
    defect D A.Y (A.C.frob · ^ k) (onPrime D p) (h / 4) A.t ξ ≤ 16 / 3 * d + 104 * (A.b / n) := by
  have pn : (0 : ℝ) < n := by linarith
  have ph := (inv_pos.2 pn).trans_le m.1; have pε := A.ε_pos; have := A.R_pos
  obtain ⟨G⟩ := exists_grid l big (by grw [small]; field_simp; linarith)
  have nR : 2 * n ≤ A.R := le_trans (by field_simp; nlinarith) ((inv_le_inv₀ A.R_pos (by positivity)).1 (A.inv_le.trans small))
  have mem : h ∈ Icc A.R⁻¹ (A.R / 2) := ⟨(inv_anti₀ pn (by linarith)).trans m.1, by linarith [m.2]⟩
  refine G.crossing mem ((A.pow_le 7 20).trans f) g (fun i => ?_) H k
  obtain c | ⟨e, w⟩ := c
  · exact (fills_large (G.level i) ⟨mem.1, by linarith [m.2]⟩ ((A.le_pow 20).trans f) c).mono (by grw [small, ← m.1]; field_simp; nlinarith)
  refine (fills_small (G.level i) mem ?_ ?_ g w).mono (le_of_eq_of_le (b := 8 * (log p * A.ε) * (22 + 8 / h)) (by ring) ?_)
  · grw [exp_sub, ← f, exp_one_lt_three]; field_simp; linarith [A.gap 0 10]
  · rw [← one_div, le_div_iff₀ pε]; exact e.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  · grw [e, ← m.1]; field_simp; nlinarith

end FiniteCoverTheory.LieCells
