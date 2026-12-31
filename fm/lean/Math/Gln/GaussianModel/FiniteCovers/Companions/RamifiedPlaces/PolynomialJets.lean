import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ReducedFlags.Packing

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Places GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Cells Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)
open scoped Pointwise

variable {Z : Flow} {U V : Set Z} {h ξ κ τ r P : ℝ}

theorem volume_meets (u : MeasurableSet U) (v : MeasurableSet V) (f : volume U ≠ ⊤) (p : 0 < volume.real V) (q : 0 < κ) :
    volume {z | κ * volume.real V ≤ volume.real (U ∩ (· * z⁻¹) ⁻¹' V)} ≤ .ofReal (volume.real U / κ) := by
  have m : MeasurableSet {x : Z × Z | x.2 ∈ U ∧ x.2 * x.1⁻¹ ∈ V} := (measurable_snd u).inter (v.preimage (by fun_prop))
  have e : ∫⁻ z, volume (U ∩ (· * z⁻¹) ⁻¹' V) = volume V * volume U := by
    refine ((Measure.prod_apply m).symm.trans (Measure.prod_apply_symm m)).trans (.trans (lintegral_congr fun x => ?_) (lintegral_indicator_const u _))
    by_cases k : x ∈ U <;> simp [k]
    simpa [div_eq_mul_inv, preimage] using (Measure.measurePreserving_div_left volume x).measure_preimage v.nullMeasurableSet
  have g : Measurable fun z : Z => volume (U ∩ (· * z⁻¹) ⁻¹' V) := measurable_measure_prodMk_left m
  refine (measure_mono fun _ => ENNReal.ofReal_le_of_le_toReal).trans ((meas_ge_le_lintegral_div g.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans ?_)
  rw [e, ← ofReal_measureReal f, ← ofReal_measureReal (ENNReal.toReal_pos_iff.1 p).2.ne, ← ENNReal.ofReal_mul p.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by field_simp; rfl)

structure IsLong (ξ P : ℝ) (U : Set Z) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ Z.pos ⁻¹' Ioo ξ (ξ + P)

namespace IsLong
variable (u : IsLong ξ P U)
include u

theorem union (v : IsLong ξ P V) : IsLong ξ P (U ∪ V) := ⟨u.1.union v.1, union_subset u.2 v.2⟩
theorem finite : volume U ≠ ⊤ := measure_ne_top_of_subset (u.2.trans (preimage_mono Ioo_subset_Icc_self)) (Z.isCompact_setOf_pos_mem_Icc _ _).measure_ne_top
theorem profile (p : 0 ≤ h) : IsOpenProfile (constIndicatorProfile h U) := Motives.Local.isOpenProfile_constIndicatorProfile_Icc p u.1 (u.2.trans (preimage_mono Ioo_subset_Icc_self))
theorem mass_eq : mass (constIndicatorProfile h U) = volume.real U * h := integral_indicator_const _ u.1.measurableSet

theorem orbit (Δ : Finset Z) : volume (U * (Δ : Set Z)) ≠ ⊤ ∧ volume.real (U * (Δ : Set Z)) ≤ Δ.card * volume.real U := by
  have : volume (U * (Δ : Set Z)) ≤ Δ.card * volume U := by
    rw [← iUnion_mul_right_image]; exact (measure_biUnion_finset_le Δ _).trans (by simp)
  have f := ENNReal.mul_ne_top (ENNReal.natCast_ne_top Δ.card) u.finite
  exact ⟨ne_top_of_le_ne_top f this, by simpa using! ENNReal.toReal_mono f this⟩

end IsLong

theorem slab_mono_of_subset (p : 0 ≤ h) (s : U ⊆ V) : constIndicatorProfile h U ≤ constIndicatorProfile h V := indicator_le_indicator_of_subset s fun _ => p

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {A : Cells.Stage D Z} {p : Nat.Primes} {v : L.Place}
  {Δ : Finset Z} {X : L.Sub Unit} (o : Parted A.C.K p v Δ)
include o

theorem Parted.le_rk (u : IsLong ξ (log p) U) (x : IsLong ξ (log p) V) (ph : 0 < h) (m : volume.real (U ∪ V) * h < A.w) :
    1 - volume.real (U * (Δ : Set Z) ∩ V) * h / A.w ≤ rk (val v (A.C.K A.w (constIndicatorProfile h U)) ⊔ val v (A.C.K A.w (constIndicatorProfile h V))) := by
  have w := u.union x; have pw := A.w_pos
  rw [← w.mass_eq] at m
  have lu := slab_mono_of_subset ph.le (subset_union_left (s := U) (t := V)); have lv := slab_mono_of_subset ph.le (subset_union_right (s := U) (t := V))
  have fits {φ} (k : IsOpenProfile φ) (l : φ ≤ constIndicatorProfile h (U ∪ V)) := (Rules.mass_mono k.profile (w.profile ph.le).profile l).trans_lt m
  have anti {φ ψ} (j : IsOpenProfile φ) (k : IsOpenProfile ψ) (l : φ ≤ ψ) (l' : ψ ≤ constIndicatorProfile h (U ∪ V)) := (val v).mono (A.C.K_anti j k (fits k l') l)
  refine le_of_forall_pos_le_add fun e n => ?_
  obtain ⟨φ, k, l, -⟩ := (u.profile ph.le).exists_within (mul_pos n pw)
  have s : tsupport φ ⊆ U := fun z j => mem_of_indicator_ne_zero ((k.profile.nonneg z).trans_lt (k.3 z j)).ne'
  have x' : IsLong ξ (log p) (V \ (tsupport φ * (Δ : Set Z))) :=
    ⟨x.1.sdiff ((isClosed_tsupport φ).mul_right_of_isCompact Δ.finite_toSet.isCompact), sdiff_subset.trans x.2⟩
  have l₁ := k.le (u.profile ph.le)
  have l₂ : constIndicatorProfile h (V \ (tsupport φ * (Δ : Set Z))) ≤ constIndicatorProfile h V := slab_mono_of_subset ph.le sdiff_subset
  have l₃ := sup_le (l₁.trans lu) (l₂.trans lv)
  have top := o A.w ξ _ _ k.isOpen (x'.profile ph.le) (fits (k.isOpen.sup (x'.profile ph.le)) l₃)
    (fun z j => w.2 (mem_of_indicator_ne_zero (j.trans_le (l₃ z)).ne')) fun g i z => by
      by_cases j : φ z = 0
      · rw [j]; exact min_eq_left ((x'.profile ph.le).nonneg _)
      · rw [constIndicatorProfile, indicator_of_notMem fun c => c.2 (mul_mem_mul (subset_tsupport φ j) i)]; exact min_eq_right (k.profile.nonneg z)
  have t := excess_sup_sup (val v (A.C.K A.w φ)) (val v (A.C.K A.w (constIndicatorProfile h (V \ (tsupport φ * (Δ : Set Z)))))) (val v (A.C.K A.w (constIndicatorProfile h U)))
    (val v (A.C.K A.w (constIndicatorProfile h V)))
  rw [top, excess_of_ge₂ le_top, excess_of_ge₂ (anti k.isOpen (u.profile ph.le) l₁ lu), excess_of_ge₂ (anti (x'.profile ph.le) (x.profile ph.le) l₂ lv)] at t
  have : rk (A.C.K A.w φ) - rk (A.C.K A.w (constIndicatorProfile h U)) + (rk (A.C.K A.w (constIndicatorProfile h (V \ (tsupport φ * (Δ : Set Z))))) - rk (A.C.K A.w (constIndicatorProfile h V))) ≤
      e + volume.real (U * (Δ : Set Z) ∩ V) * h / A.w := by
    have : volume.real V ≤ volume.real (U * (Δ : Set Z) ∩ V) + volume.real (V \ (tsupport φ * (Δ : Set Z))) :=
      (measureReal_mono (by have := mul_subset_mul_right (t := (Δ : Set Z)) s; clear * - this; grind)
        (measure_ne_top_of_subset (union_subset inter_subset_right sdiff_subset) x.finite)).trans (measureReal_union_le ..)
    rw [A.C.rk_K k.isOpen (fits k.isOpen (l₁.trans lu)), A.C.rk_K (x'.profile ph.le) (fits (x'.profile ph.le) (l₂.trans lv)),
      A.C.rk_K (u.profile ph.le) (fits (u.profile ph.le) lu), A.C.rk_K (x.profile ph.le) (fits (x.profile ph.le) lv), x.mass_eq, x'.mass_eq]
    grw [this]; field_simp; linarith
  simp only [Spec.rk_eq, rk_top, Nat.card_unique, Nat.cast_one] at t; linarith

theorem Parted.fills (l : A.Level τ r X) (ph : 0 < h) (hR : h ≤ A.R) (e : A.ε ≤ κ) (wide : 6 * A.b ≤ κ * A.w) (ξ) :
    volume {z | Z.pos z ∈ Icc ξ (ξ + log p - 1) ∧ share (val v (A.K h z)) (val v X) < r - 3 * κ} ≤ .ofReal (Δ.card * (A.w / h) / κ) := by
  have pw := A.w_pos; have pκ := A.ε_pos.trans_le e; have pm := A.mass_pos.trans_le A.mass_inner_le
  let O := {z | 0 < A.inner z}
  have region {z} (m : Z.pos z ∈ Icc ξ (ξ + log p - 1)) : IsLong (ξ - A.t) (log p) ((· * z⁻¹) ⁻¹' O) :=
    ⟨(A.open_inner.lsc.isOpen_preimage 0).preimage (by fun_prop), fun x k => by
      have := A.pos_mem (lt_of_lt_of_le k (A.inner_le _)); simp at this; constructor <;> linarith [m.1, m.2, A.ι_small]⟩
  have le (z) : constIndicatorProfile h ((· * z⁻¹) ⁻¹' O) ≤ Z.shift z (h • A.outer) :=
    indicator_le' (fun x k => by change _ ≤ h * _; rw [A.outer_eq k, mul_one]) fun x _ => (A.isOpen_outer ph.le z).nonneg x
  have vol (z : Z) : volume.real ((· * z⁻¹) ⁻¹' O) = volume.real O := by simp [Measure.real]
  by_contra bad
  obtain ⟨z₀, m₀, s₀⟩ := nonempty_of_measure_ne_zero (ne_zero_of_lt (not_le.1 bad))
  replace s₀ := (Cells.share_nonneg ..).trans s₀.le
  have k := region m₀
  have upper := Rules.mass_mono (k.profile ph.le).profile (A.isOpen_outer ph.le _).profile (le _)
  have lower := Rules.mass_mono (A.isOpen_inner ph.le z₀).profile (k.profile ph.le).profile <|
    le_indicator (fun _ _ => mul_le_of_le_one_right ph.le ((A.inner_le _).trans (A.outer_le _))) fun _ n => mul_nonpos_of_nonneg_of_nonpos ph.le (not_lt.1 n)
  rw [k.mass_eq, vol, Rules.mass_shift, Rules.mass_smul, mul_comm h, mul_le_mul_iff_left₀ ph] at upper lower
  have find {U} (u : IsLong (ξ - A.t) (log p) U) (m : volume.real U * h ≤ A.w) : ∃ z, Z.pos z ∈ Icc ξ (ξ + log p - 1) ∧
      share (val v (A.K h z)) (val v X) < r - 3 * κ ∧ volume.real (U * (Δ : Set Z) ∩ (· * z⁻¹) ⁻¹' O) < κ * volume.real O := by
    by_contra! n
    refine bad ((measure_mono fun z a => n z a.1 a.2).trans ((volume_meets u.1.mul_right.measurableSet
      (A.open_inner.lsc.isOpen_preimage 0).measurableSet (u.orbit Δ).1 (A.mass_pos.trans_le lower) pκ).trans ?_))
    grw [(u.orbit Δ).2, (le_div_iff₀ ph).2 m]
  have pack (n : ℕ) (m : n * (h * mass A.outer) < A.w) : ∃ U, IsLong (ξ - A.t) (log p) U ∧ volume.real U ≤ n * mass A.outer ∧
      rk (val v X ⊔ val v (A.C.K A.w (constIndicatorProfile h U))) ≤ 1 - n * ((1 - r + κ) * (h * A.μ)) := by
    induction n with
    | zero => exact ⟨∅, ⟨by simp, by simp⟩, by simp, by simpa using rk_le_one _⟩
    | succ n ih =>
      push_cast at m ⊢
      obtain ⟨U, u, y, t⟩ := ih (by linarith [mul_pos ph pm])
      obtain ⟨z, i, s, j⟩ := find u (by grw [y]; linarith [mul_pos ph pm])
      have x := region i
      rw [Cells.share, Spec.rk_eq, A.rk_K ph.le hR, sub_sub_cancel, div_lt_iff₀ (mul_pos ph A.μ_pos)] at s
      grw [show A.K h z ≤ _ from A.C.K_anti (x.profile ph.le) (A.isOpen_outer ph.le z) (A.fits hR z) (le z)] at s
      specialize vol z
      generalize (· * z⁻¹) ⁻¹' O = V at x s j vol
      have y' : volume.real (U ∪ V) ≤ (n + 1) * mass A.outer := by grw [measureReal_union_le, vol]; linarith
      have fit : volume.real (U ∪ V) * h < A.w := by grw [y']; linarith
      have w := u.union x
      have anti {W} (k : IsLong (ξ - A.t) (log p) W) (s : W ⊆ U ∪ V) := sup_le_sup_left
        ((val v).mono (A.C.K_anti (k.profile ph.le) (w.profile ph.le) (w.mass_eq ▸ fit) (slab_mono_of_subset ph.le s))) (val v X)
      refine ⟨_, w, y', (rk_mono (le_inf (anti u subset_union_left) (anti x subset_union_right))).trans ?_⟩
      have a := rk_sup_add_inf (val v X ⊔ val v (A.C.K A.w (constIndicatorProfile h U))) (val v X ⊔ val v (A.C.K A.w (constIndicatorProfile h V)))
      have b := (o.le_rk u x ph fit).trans (rk_mono (sup_le_sup (le_sup_right (a := val v X)) (le_sup_right (a := val v X))))
      rw [exc, Spec.rk_eq, A.C.rk_K (x.profile ph.le) (by grw [x.mass_eq, measureReal_mono subset_union_right w.finite]; exact fit), x.mass_eq, vol] at s
      grw [j] at b
      have : (1 - 2 * κ) * (h * A.μ) ≤ volume.real O * h / A.w - κ * volume.real O * h / A.w := by
        unfold Stage.μ; field_simp
        linarith [A.mass_le, mul_le_mul e A.mass_inner_le A.mass_pos.le pκ.le, mul_le_mul_of_nonneg_left upper pκ.le]
      linarith
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, n * (h * mass A.outer) < A.w ∧ A.w - 1 ≤ n * (h * mass A.outer) := by
    obtain ⟨n, k⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos pw (mul_pos ph pm)))
    rw [Nat.ceil_eq_iff (by simp), lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at k
    exact ⟨n, k.1, by push_cast at k; linarith [A.mul_outer_le_one hR]⟩
  obtain ⟨U, -, -, t⟩ := pack n n₁
  grw [← rk_mono le_sup_left, Spec.rk_eq] at t
  have d := l.le_rk.trans (mul_le_mul_of_nonneg_left t pw.le) |>.trans_eq (c := A.w - n * (h * mass A.outer) * (1 - r + κ)) (by unfold Stage.μ; field_simp)
  nlinarith [l.mem.2, A.one_le_b, A.small]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
