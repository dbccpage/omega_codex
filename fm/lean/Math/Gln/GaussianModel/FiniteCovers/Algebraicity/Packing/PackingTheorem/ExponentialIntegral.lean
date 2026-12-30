import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.RiemannSums

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
variable {E L : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [Lattice L] [BoundedOrder L] [RankLattice L] {X Z : Flag L} {Y : Flag E}
  {A B : L} {r c : ℝ}

theorem ae_swap {p : ℝ × ℝ → Prop} (h : ∀ᵐ q ∂joint X Z, p q) : ∀ᵐ q ∂joint Z X, p q.swap :=
  ae_of_ae_map (by fun_prop) (joint_swap Z X ▸ h)

theorem ae_le_shift (h : X ≤ Z.shift c) : ∀ᵐ p ∂joint X Z, p.1 ≤ p.2 + c := by
  rw [← X.comp_id .id, le_iff_ae, shift, joint_comp] at h
  exact ae_of_ae_map (by fun_prop) h

theorem bdd_const (c : ℝ) : Bdd (const c : Flag L) := ⟨c, c, lawSupportedIn_Icc_iff₂.2 ⟨le_rfl, le_rfl⟩⟩

namespace Bdd
variable (h : Bdd X)
include h

theorem map (f : Map L E) : Bdd (X.map f) := let ⟨a, b, k⟩ := h; ⟨a, b, k.map f⟩

theorem comp {φ} (s : Score φ) : Bdd (X.comp φ s) :=
  let ⟨a, b, k⟩ := h; ⟨φ a, φ b, k.comp s measurableSet_Icc fun _ m => ⟨s.mono m.1, s.mono m.2⟩⟩

theorem shift (c) : Bdd (X.shift c) := h.comp _
theorem smul (c : ℝ) : Bdd (c • X) := h.comp _

theorem add [CompleteSpace L] (k : Bdd Z) : Bdd (X + Z) := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨c, d, k⟩ := k
  rw [lawSupportedIn_Icc_iff₂] at h k
  exact ⟨a + c, b + d, lawSupportedIn_Icc_iff₂.2 ⟨by simpa using add_le_add h.1 k.1, by simpa using add_le_add h.2 k.2⟩⟩

theorem integrable {f : ℝ → ℝ} (c : Continuous f := by fun_prop) : Integrable f X.law := let ⟨_, _, k⟩ := h; k.integrable c

theorem joint (k : Bdd Z) {f : ℝ × ℝ → ℝ} (c : Continuous f := by fun_prop) : Integrable f (joint X Z) := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', k⟩ := k
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Icc a b ×ˢ Icc a' b') ((ae_fst X Z h).and (ae_snd X Z k))]
  exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem integral_le (k : Bdd Y) (top : rk (⊤ : L) = rk (⊤ : E)) (l : ∀ t, rk (X t) ≤ rk (Y t)) (r : ℝ) :
    r * ∫ y, exp (r * y) ∂X.law ≤ r * ∫ y, exp (r * y) ∂Y.law := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', k⟩ := k
  have mono : Monotone fun y => r * exp (r * y) := fun x y l => by
    rcases le_total 0 r with p | p
    · dsimp; gcongr
    · exact mul_le_mul_of_nonpos_left (exp_le_exp.2 (mul_le_mul_of_nonpos_left l p)) p
  have s : Score fun y => r * exp (r * max (min y (max b b')) (min a a')) :=
    .of_continuous (fun _ _ _ => mono (by gcongr)) (by fun_prop) 0 _ fun y => by
      rw [zero_mul, zero_add]
      exact abs_le_max_abs_abs (mono (le_max_right _ (min a a'))) (mono (max_le_max_right _ (min_le_right y _)))
  simp only [← integral_const_mul]
  convert (integrates_mean (X.comp _ s)).le (integrates_mean (Y.comp _ s)) (fun t => ?_) using 1
  · rw [mean_comp]; exact integral_congr_ae (Eventually.mono h fun y m => by simp [m.1, m.2])
  · rw [mean_comp]; exact integral_congr_ae (Eventually.mono k fun y m => by simp [m.1, m.2])
  · obtain e | e | ⟨c, e⟩ := s.cases t <;> simp only [comp_eq_on, e, on_Ici] <;> simp [top, l]

end Bdd

def val (r : ℝ) (X : Flag L) (A : L) : ℝ := ∫ y, exp (r * y) ∂(X.map (induce ⊥ A)).law

theorem rk_induce_bot (A C : L) : rk (induce ⊥ A C) = rk (C ⊓ A) := by simp [rk_induce]

theorem val_nonneg (r) (X : Flag L) (A) : 0 ≤ val r X A := integral_nonneg fun _ => (exp_pos _).le

theorem val_eq (p : 0 ≤ c) (h : ∀ t, rk (X t ⊓ A) = c * rk (Y t)) : val r X A = c * ∫ y, exp (r * y) ∂Y.law := by
  lift c to NNReal using p
  rw [val, law_eq _ (μ := c • Y.law) fun t => by simp [rk_induce_bot, h], integral_smul_nnreal_measure]; rfl

@[simp] theorem val_bot : val r X ⊥ = 0 := by simpa using val_eq (X := X) (Y := X) (A := ⊥) (r := r) le_rfl

theorem val_top : val r X ⊤ = ∫ y, exp (r * y) ∂X.law := by simpa using val_eq (X := X) (Y := X) (A := ⊤) (r := r) zero_le_one

theorem val_shift (c) : val r (X.shift c) A = exp (r * c) * val r X A := by
  rw [val, map_shift, shift, integral_comp _ _ _, val, ← integral_const_mul]
  simp only [mul_add, exp_add, mul_comm]

theorem val_smul (p : 0 ≤ c) : val r (c • X) = val (r * c) X := funext fun A => by
  rw [val, Flag.map_smul, smul_eq _ p, integral_comp _ _ _]
  simp only [val, mul_assoc]

theorem val_step (s) : val r X (Z s) = ∫ p in {p | s ≤ p.2}, exp (r * p.1) ∂joint X Z := by
  rw [val, law_eq _ (μ := ((joint X Z).restrict {p | s ≤ p.2}).map Prod.fst), integral_map (by fun_prop) (by fun_prop)]
  intro t
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, measureReal_restrict_apply (measurable_fst measurableSet_Ici)]
  exact (joint_and X Z t s).trans (rk_induce_bot ..).symm

namespace Bdd
variable (h : Bdd X)
include h

theorem val_sub_eq (e : ∀ t, rk (Y t) = rk (X t ⊓ B) - rk (X t ⊓ A)) : val r X B - val r X A = ∫ y, exp (r * y) ∂Y.law := by
  have i := (h.map (induce ⊥ B)).integrable (f := fun y => exp (r * y))
  have l := law_eq (X.map (induce ⊥ B)) (μ := Y.law + (X.map (induce ⊥ A)).law) fun t => by
    rw [measureReal_add_apply]; simp [rk_induce_bot, e]
  rw [l, integrable_add_measure] at i
  rw [val, l, integral_add_measure i.1 i.2, val, add_sub_cancel_right]

theorem val_sub (l : A ≤ B) : val r X B - val r X A = ∫ y, exp (r * y) ∂(X.map (induce A B)).law := h.val_sub_eq fun _ => rk_induce l _

theorem val_mono (r) : Monotone (val r X) := fun _ _ l => sub_nonneg.1 (h.val_sub l ▸ integral_nonneg fun _ => (exp_pos _).le)

theorem val_induce (l : A ≤ B) (C : Between A B) : val r (X.map (induce A B)) C = val r X C.1 - val r X A := by
  have := RankLattice.isModular (α := L)
  have ge : A ≤ C.1 := inf_eq_left.2 l |>.ge.trans C.ge
  refine (h.val_sub_eq fun t => ?_).symm
  rw [← rk_induce ge, Flag.map_apply, rk_induce_bot, Flag.map_apply]
  simp only [Between.rk_def, Between.val_inf, Flag.val_induce, inf_eq_left.2 l, inf_eq_left.2 ge]
  rw [sup_comm, sup_inf_assoc_of_le _ ge, inf_assoc, inf_eq_right.2 C.le, sup_comm]

theorem val_super (r A B) : r * val r X A + r * val r X B ≤ r * val r X (A ⊔ B) + r * val r X (A ⊓ B) := by
  have := (h.map (induce (A ⊓ B) A)).integral_le (h.map (induce B (A ⊔ B)))
    (by simp [Between.rk_def]; linarith [rk_sup_add_inf A B]) (fun t => by
      simp only [Flag.map_apply, rk_induce inf_le_left, rk_induce le_sup_right, inf_inf_distrib_left (X t)]
      linarith [rk_sup_add_inf (X t ⊓ A) (X t ⊓ B), rk_mono (le_inf_sup : X t ⊓ A ⊔ X t ⊓ B ≤ _)]) r
  rw [← h.val_sub inf_le_left, ← h.val_sub le_sup_right] at this
  linarith

theorem val_root (p : 0 < r) (A B) : val (-r⁻¹) X (A ⊔ B) + val (-r⁻¹) X (A ⊓ B) ≤ val (-r⁻¹) X A + val (-r⁻¹) X B :=
  le_of_mul_le_mul_left (by linarith [h.val_super (-r⁻¹) A B]) (inv_pos.2 p)

theorem val_end (p : 0 < r) (A B) : val r⁻¹ X A + val r⁻¹ X B ≤ val r⁻¹ X (A ⊔ B) + val r⁻¹ X (A ⊓ B) :=
  le_of_mul_le_mul_left (by linarith [h.val_super r⁻¹ A B]) (inv_pos.2 p)

theorem val_incr (k : Bdd Z) (le : X ≤ Z) (l : A ≤ B) (r) : r * (val r X B - val r X A) ≤ r * (val r Z B - val r Z A) := by
  rw [h.val_sub l, k.val_sub l]
  exact (h.map _).integral_le (k.map _) rfl (fun t => rk_mono (Flag.map_mono _ le t)) r

end Bdd
end FiniteCoverTheory.Pack
