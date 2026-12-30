import Gln.GaussianModel.AllRanks.ModeratePlaces.SpecialisationMeasure

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory
open scoped ENNReal

variable {L : Type} [CField L] {μ : Measure (Pt (Entire L))} {y : Pt (Entire L)} {a b : L} {ε : ℝ}

def special (y : Pt (Entire L)) : Special L y.Field := .ofEntire ((𝒪.incl _).comp y.hom)

@[simp] theorem special_coe (a : Entire L) : special y a = y a := Special.ofEntire_coe ..

theorem special_const (c : Const L) : 0 ≤ v (special y c) := special_coe (y := y) ((entire L).ofConst c) ▸ 𝒪.v_nonneg _

theorem special_resolvent (f : a ∈ (special y).finite) {γ : Const L} (e : (a - γ) * resolvent a = 1) :
    (special y a - special y γ) * y (resolvent a) = 1 := by
  rw [← special_coe, ← Special.map_sub _ f (by simp)]; exact Special.Place.map_eq_one _ (sub_mem f (by simp)) (by simp) e

theorem finite_iff : a ∈ (special y).finite ↔ IsUnit (y (resolvent a)) := by
  obtain ⟨γ, e⟩ := resolvent_spec a
  rw [Special.Place.mem_iff_resolvent _ (by simp) (by simp) e, special_coe]

theorem pole_special (f : a ∈ (special y).finite) : pole (special y a) = y.len (resolvent a) := by
  obtain ⟨γ, e⟩ := resolvent_spec a
  rw [← Pt.len_hom, len_eq_pole (mul_eq_one_symm (special_resolvent f e)), sub_eq_add_neg, Valued.LengthLaw.pole_add_int (by simp [special_const])]

theorem lawMeasurable_special (a : L) : LawMeasurable fun y : Pt (Entire L) => special y a := fun s => by
  classical
  have m (b) : LawMeasurable fun y : Pt (Entire L) => y b := fun _ => (Pt.upperSemicontinuous_rks _ _).measurable
  obtain ⟨γ, e⟩ := resolvent_spec a
  obtain ⟨f, k, h⟩ : ∃ f : Pt (Entire L) → ℝ, Measurable f ∧ ∀ y, a ∈ (special y).finite → rks s (special y a) = f y := by
    obtain l | l := lt_or_ge s 0
    · refine ⟨_, (m (resolvent a)).inverse s, fun y f => ?_⟩
      dsimp only
      rw [Valued.Basic.inverse_eq (mul_eq_one_symm (special_resolvent f e)), sub_eq_add_neg, rks_add_int (by simp [special_const]) l]
    refine ⟨_, m (1 + (entire L).ofConst γ * resolvent a) s, fun y f => ?_⟩
    rw [← rks_mul_resolvent (special_resolvent f e) (by simp) (special_const γ) l]
    simp only [← special_coe, ← Special.map_mul _ f (Special.coe_entire_mem ..)]
    congr 2; simp [← e, sub_mul]
  convert k.indicator ((Pt.lowerSemicontinuous_rank (resolvent a)).measurable (measurableSet_singleton 1)) with y
  by_cases u : a ∈ (special y).finite
  · simp [indicator, ← isUnit_iff_rank, finite_iff.1 u, h y u]
  · simp [indicator, ← isUnit_iff_rank, mt finite_iff.2 u, Special.junk _ u]

theorem ae_finite_of_height (h : height μ a ≠ ∞) : ∀ᵐ y ∂μ, a ∈ (special y).finite :=
  (ae_lt_top (Pt.measurable_len _) h).mono fun _ l => finite_iff.2 (isUnit_of_len (by simpa using l.ne))

theorem height_eq (f : ∀ᵐ y ∂μ, a ∈ (special y).finite) : height μ a = ∫⁻ y, pole (special y a) ∂μ :=
  lintegral_congr_ae (f.mono fun _ f => (pole_special f).symm)

theorem height_mul_le (a b : L) : height μ (a * b) ≤ height μ a + height μ b := by
  by_cases h : height μ a + height μ b = ∞
  · simp [h]
  obtain ⟨f, g⟩ := (ENNReal.add_ne_top.1 h).imp ae_finite_of_height ae_finite_of_height
  refine (lintegral_mono_ae ?_).trans (lintegral_add_left (Pt.measurable_len _) _).le
  filter_upwards [f, g] with y f g
  rw [← pole_special f, ← pole_special g, ← pole_special (mul_mem f g), Special.map_mul _ f g]
  exact pole_mul_le ..

theorem ae_finite_of_closure (h : a ∈ closure {b | height μ b ≠ ∞}) : ∀ᵐ y ∂μ, a ∈ (special y).finite := by
  obtain ⟨b, h, t⟩ := mem_closure_iff_seq_limit.1 h
  filter_upwards [ae_all_iff.2 fun n => ae_finite_of_height (h n)] with y f using (special y).isClosed_finite.mem_of_tendsto t (.of_forall f)

variable (fin : ∀ a : L, ∀ᵐ y ∂μ, a ∈ (special y).finite)
include fin

theorem ae_rank_sub_le (a b : L) : ∀ᵐ y ∂μ, ‖special y a - special y b‖ ≤ ‖a - b‖ := by
  filter_upwards [fin a, fin b] with y f g using Special.map_sub _ f g ▸ Special.rank_le ..

theorem lintegral_trimPole_le (d : ‖a - b‖ ≤ ε) : ∫⁻ y, trimPole ε (special y a) ∂μ ≤ height μ b :=
  (lintegral_mono_ae ((ae_rank_sub_le fin a b).mono fun _ l => trimPole_le_pole (l.trans d))).trans (height_eq (fin b)).ge

theorem height_le_of_powers {l : ℝ≥0∞} (h : ∀ (γ : Const L) (n : ℕ) c, IsPow (a - γ) n c → ∫⁻ y, trimPole (1 / 4) (special y c) ∂μ ≤ l * n) :
    height μ a ≤ l * 2 := by
  obtain ⟨γ, e⟩ := resolvent_spec a
  have m (n : ℕ) := (lawMeasurable_special (standardTensorPower default n (a - γ))).trimPole (1 / 4)
  refine le_trans (b := (∫⁻ y, liminf (fun n : ℕ => trimPole (1 / 4) (special y (standardTensorPower default n (a - γ))) * (n : ℝ≥0∞)⁻¹) atTop ∂μ) * 2) ?_ ?_
  swap
  · gcongr
    exact (lintegral_liminf_le fun n => (m n).mul_const _).trans <| liminf_le_of_frequently_le' <| .of_forall fun n =>
      (lintegral_mul_const _ (m n)).trans_le (ENNReal.div_le_of_le_mul (h γ n _ (isPow_tensorPower ..)))
  refine (lintegral_mono_ae ?_).trans (lintegral_mul_const' _ _ (by simp)).le
  filter_upwards [ae_all_iff.2 fun n => fin (standardTensorPower default n (a - γ))] with y f
  refine ENNReal.le_of_forall_nnreal_lt fun s l => (ENNReal.div_le_iff (by simp) (by simp)).1 (le_liminf_of_le (h := ?_))
  have t := tendsto_rks_isPow_zero (fun n => (isPow_tensorPower default n (resolvent a)).map ((𝒪.incl _).comp y.hom)) (s := s) (by simp)
    (by rw [ell_eq_len (by simp)]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 (l.trans_eq (y.len_hom _).symm))
  filter_upwards [t.eventually_le_const (u := 1 / 4) (by simp), eventually_ne_atTop 0] with n l o
  have i := Special.Place.map_eq_one (special y) (f n) (Special.coe_entire_mem _ (standardTensorPower default n (resolvent a)))
    (by rw [← (entire L).incl_apply, map_tensorPower, ← map_mul, CSubring.incl_apply, e, map_one])
  have k := le_rks_add_rks_inverse i (neg_add_cancel (n * s : ℝ)).ge
  simp only [special_coe, NHom.comp_apply, 𝒪.incl_apply] at k l
  refine (ENNReal.le_div_iff_mul_le (.inl (by simpa)) (by simp)).2 (le_trans ?_ (le_trimPole (t := n * s) (by positivity) _))
  grw [← show 2⁻¹ ≤ rks (-(n * s)) (special y (standardTensorPower default n (a - γ))) - 1 / 4 by linarith]
  simp [ENNReal.ofReal_mul', ENNReal.ofReal_inv_of_pos, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

end Grand.Place
