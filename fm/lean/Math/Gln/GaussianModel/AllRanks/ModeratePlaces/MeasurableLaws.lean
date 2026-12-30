import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory
open scoped ENNReal

section

variable {E E' : Type} [VField E] [VField E'] {a b : E} {ε t : ℝ}

def _root_.Grand.trimPole (ε : ℝ) (a : E) : ℝ≥0∞ := ∫⁻ s in Iio 0, .ofReal (rks s a - ε)

theorem le_trimPole (p : 0 ≤ t) (a : E) : .ofReal (t * (rks (-t) a - ε)) ≤ trimPole ε a := calc
  _ = ∫⁻ _ in Ico (-t) 0, ENNReal.ofReal (rks (-t) a - ε) := by simp [ENNReal.ofReal_mul p, mul_comm]
  _ ≤ ∫⁻ s in Ico (-t) 0, .ofReal (rks s a - ε) := setLIntegral_mono' measurableSet_Ico fun s m => by gcongr; exact m.1
  _ ≤ _ := lintegral_mono_set Ico_subset_Iio_self

theorem trimPole_le_pole (d : ‖a - b‖ ≤ ε) : trimPole ε a ≤ pole b := lintegral_mono fun s => ENNReal.ofReal_le_ofReal <| by
  linarith [(abs_le.1 (abs_rks_sub_le s a b)).2, rks_le_rank s (a - b)]

theorem within_mean {g : 𝔖} (u : IsUnit a) (p : a ⫫ g • a) (h : 0 ≤ v (a * g • Ring.inverse a)) : Within (mean a) (mean a) a := by
  have w := isUnit_ringInverse.2 u
  rw [v_mul_of_apart (by rw [smul_inverse]; apart) u.ne_zero (isUnit_copy_iff.2 w).ne_zero, v_smul] at h
  have t := mt v_eq_top.1 u.ne_zero
  have t' := mt v_eq_top.1 w.ne_zero
  have e := (EReal.coe_toReal t fun e => by simp [e] at h).symm
  have e' := (EReal.coe_toReal t' fun e => by simp [e] at h).symm
  have k : Within (v a).toReal (v a).toReal a := ⟨u, e.ge, by rw [e, e'] at h; rw [e']; norm_cast at h ⊢; linarith⟩
  rwa [le_antisymm k.mean_mem.2 k.mean_mem.1]

end

variable {X : Type*} [MeasurableSpace X] {E : X → Type} [∀ x, VField (E x)] {a : ∀ x, E x}

def LawMeasurable (a : ∀ x, E x) : Prop := ∀ s, Measurable fun x => rks s (a x)

namespace LawMeasurable

variable (h : LawMeasurable a)
include h

theorem uncurry : Measurable fun p : X × ℝ => rks p.2 (a p.1) := measurable_of_Iio fun r => by
  convert MeasurableSet.iUnion fun q : ℚ => (measurableSet_lt (h q) (measurable_const (a := r))).prod (measurableSet_Iio (a := (q : ℝ)))
  ext ⟨x, s⟩
  simp only [mem_preimage, mem_Iio, mem_iUnion, mem_prod, mem_ofPred_eq]
  refine ⟨fun l => ?_, fun ⟨q, l, k⟩ => (rks_mono _ k.le).trans_lt l⟩
  obtain ⟨t, l, k⟩ := (((tendsto_rks_right s (a x)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually_lt_const l).and self_mem_nhdsWithin |>.exists
  obtain ⟨q, k, m⟩ := exists_rat_btwn (show s < t from k)
  exact ⟨q, (rks_mono _ m.le).trans_lt l, k⟩

protected theorem pole : Measurable fun x => pole (a x) := h.uncurry.ennreal_ofReal.lintegral_prod_right'

protected theorem len : Measurable fun x => len (a x) := (h.uncurry.const_sub 1).ennreal_ofReal.lintegral_prod_right'

protected theorem trimPole (ε : ℝ) : Measurable fun x => trimPole ε (a x) := (h.uncurry.sub_const ε).ennreal_ofReal.lintegral_prod_right'

protected theorem mean : Measurable fun x => mean (a x) := h.len.ennreal_toReal.sub h.pole.ennreal_toReal

end LawMeasurable

end Grand.Place
