import Gln.GaussianModel.Arakelov.Places.PowerOperators
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Scales

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes
open GaussianVarieties.Pascal (num)
open Maass.Reduction.ValuationRanks.Valuations (pol pol_comp ord SameValues ScalesPos)
open Maass.Remote (rkAt monotone_rkAt)
variable [Ground] {s : Option Nat.Primes} {v : L.Place} {y : L.Map Unit Unit} {ρ : ℚ} {E δ θ t : ℝ} {z : Z} {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι}

theorem size_pow (ne : ρ ≠ 0) (k : ℕ) : matrices.size (ρ ^ k : ℚ) = (k : ℝ) • matrices.size ρ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Rat.cast_mul, matrices.size_rat_mul (pow_ne_zero _ ne) ne, ih]; push_cast; module

variable (s ρ E) in
structure Large : Prop where
  ne : (ρ : Qbar) ≠ 0
  le : matrices.size ρ ⊔ 0 ≤ E • spot s
  eq : ∀ z, (spot s).1 z ≠ 0 → (matrices.size ρ).1 z = E * (spot s).1 z

theorem exists_large (s) (E₀ : ℝ) : ∃ ρ E, E₀ ≤ E ∧ Large s ρ E := by
  obtain ⟨ρ, c, s', ne, pos, other, e⟩ : ∃ (ρ : ℚ) (c : ℝ) (s' : _), ρ ≠ 0 ∧ 0 < c ∧ s' ≠ s ∧ matrices.size ρ = c • (spot s - spot s') := by
    obtain _ | p := s
    · exact ⟨2, _, some ⟨2, Nat.prime_two⟩, by simp, Real.log_pos one_lt_two, by simp, by simpa using! matrices.size_prime ⟨2, Nat.prime_two⟩⟩
    exact ⟨(p : ℕ)⁻¹, Real.log p, none, by simp [p.2.ne_zero], Real.log_pos (mod_cast p.2.one_lt), by simp, by
      rw [Rat.cast_inv, matrices.size_rat_inv, Rat.cast_natCast, matrices.size_prime]; simp only [spot, Option.elim]; module⟩
  obtain ⟨k, l⟩ := exists_nat_ge (E₀ / c)
  refine ⟨ρ ^ k, _, (div_le_iff₀ pos).1 l, by simp [ne], fun z => ?_, fun z m => ?_⟩ <;> rw [size_pow ne, e, smul_smul]
  · exact max_le (mul_le_mul_of_nonneg_left (sub_le_self _ (spot_nonneg s' z)) (by positivity)) (mul_nonneg (by positivity) (spot_nonneg s z))
  exact congrArg (_ * ·) (sub_eq_self.2 (by simp [spot_apply m s', other]))

theorem Resembles.large {o : Over s v} {M : Width τ} [M.Linear] (h : Resembles o δ θ 10 M (gal z ρ) y) (l : Large s ρ E) :
    (powers o).r ((-E - 10) * M.scale) y ≤ θ ∧ δ ≤ (powers o).r ((10 - E) * M.scale) y + θ := by
  rw [map_ratCast] at h
  exact ⟨h.le _ (r_num o (.pow _ M.ratio_scale) fun z m => (congrArg (M.scale * ·) (l.eq z m)).trans_le (by linarith)),
    h.ge _ (r_num o (.pow _ M.ratio_scale) fun z m => by rw [matrices.size_rat_inv]; exact (congrArg (M.scale * -·) (l.eq z m)).trans_le (by linarith))⟩

theorem exists_width (pos : 0 < t) : ∃ (M : Width τ) (_ : M.Linear), M.scale = t := ⟨_, inferInstance, (GaussianVarieties.Pascal.levels matrices).scale_width pos⟩

theorem hasMap_act (z) {y : L.Map ι κ} (m : Kbar.HasMap y) : Kbar.HasMap ((act z).onMap y) := by rw [Class.HasMap, PHom.graph_onMap _ m]; exact act_mem z m

theorem onMap_act (z w) (m : Kbar.HasMap y) : (act z).onMap ((act w).onMap y) = (act (z * w)).onMap y :=
  Lin.Map.graph_injective (by simp only [PHom.graph_onMap _ (hasMap_act w m), PHom.graph_onMap _ m, act_mul _ _ m])

theorem _root_.GaussianVarieties.Setting.Fixes.same (h : Fixes z v) : SameValues v v (act z) := fun _ _ _ _ a b => by rw [h a, h b]

theorem ae_loses (s) : ∀ᵐ v, Over s v → ∃ y : L.Map Unit Unit, Kbar.HasMap y ∧ ∃ δ > 0, ∃ᶠ t in atBot, δ ≤ pol (val v) ((act (time t)).onMap y) := by
  obtain ⟨ρ, E, big, l⟩ := exists_large s 10; obtain ⟨m⟩ := nonempty_markers s l.ne Set.countable_empty
  choose M _ scale using fun k : ℕ => exists_width (Real.exp_pos (-k))
  filter_upwards [m.often M fun k => scale k ▸ Real.exp_pos _] with v h o
  obtain ⟨n, h⟩ := h o _ (half_pos m.pos)
  refine ⟨_, m.mem n, _, half_pos m.pos, (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).frequently (h.mono fun k h => ?_)⟩
  have := ((h (time (-k)) (scale k).symm (by simp)).large l).2
  rw [← (powers o).r_at_zero]
  exact ((powers o).r_mono _ (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 big) (M k).scale_nonneg)).trans' (by dsimp only [Function.comp]; linarith)

def Pure (o : Over s v) (δ E t : ℝ) (y : L.Map Unit Unit) : Prop := (powers o).r ((-E - 10) * t) y < δ ∧ δ < (powers o).r ((10 - E) * t) y

def Measures (o : Over s v) : Prop := ∀ E₀ : ℕ, ∃ E ≥ (E₀ : ℝ), ∃ δ, ∀ q : ℚ, 0 < (q : ℝ) → ∀ z, (∃ r : ℚ, modulus z = r) →
  ∃ y, Kbar.HasMap y ∧ Pure o δ E q y ∧ Pure o δ E (modulus z * q) ((act z).onMap y)

theorem ae_measures (s) : ∀ᵐ v, ∀ o : Over s v, Measures o := by
  choose ρ E big l using fun n : ℕ => exists_large s n
  have m n := (nonempty_markers s (l n).ne Set.countable_empty).some
  choose M _ scale using fun q : {q : ℚ // 0 < (q : ℝ)} => exists_width q.2
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun q => (m n).late (M q) (scale q ▸ q.2)] with v h o n
  refine ⟨_, big n, (m n).δ / 2, fun q pos z ⟨r, e⟩ => ?_⟩
  have p := div_pos (m n).pos three_pos
  obtain ⟨k, a, b⟩ := ((h n ⟨q, pos⟩ o _ p).and (h n ⟨r * q, by simpa [← e] using mul_pos (modulus_pos z) pos⟩ o _ p)).exists
  have mod : modulus (time (Real.log q)) = q := Real.exp_log pos
  replace a := (a _ (mod.trans (scale ⟨q, pos⟩).symm) (by simp)).large (l n)
  replace b := (b (z * time (Real.log q)) (by simp only [_root_.map_mul, mod, scale, e, Rat.cast_mul]) (by simp)).large (l n)
  simp only [scale, Rat.cast_mul, ← e, ← onMap_act _ _ ((m n).mem k)] at a b
  exact ⟨_, hasMap_act (time (Real.log q)) ((m n).mem k), ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

namespace Measures
variable {o : Over s v} (h : Measures o)
include h

theorem hasScale : (powers o).HasScale Kbar := (powers o).hasScale_of_small (ι := Unit) (κ := Unit) constants_le fun ε pos => by
  obtain ⟨E, big, δ, h⟩ := h 11
  obtain ⟨q, q0, l⟩ := exists_rat_btwn (div_pos pos (show 0 < E + 10 by push_cast at big; linarith))
  obtain ⟨y, m, p, -⟩ := h q q0 1 ⟨1, by simp⟩
  obtain ⟨u, m, lies⟩ := (powers o).exists_liesIn constants_le m (p.1.trans p.2)
  push_cast at big; rw [lt_div_iff₀ (by linarith)] at l
  exact ⟨u⁻¹.1, inv_mem m, _, by nlinarith, lies.2.trans_lt (one_pos.trans_le (lies.inv.one_le (by linarith)))⟩

theorem multiplies (fix : Fixes z v) (rat : ∃ r : ℚ, modulus z = r) : (powers o).Multiplies (powers o) (act z) (modulus z) := by
  have z0 := modulus_pos z
  obtain ⟨t, t0, mul⟩ : ∃ t > 0, (powers o).Multiplies (powers o) (act z) t := by
    obtain ⟨E, big, δ, k⟩ := h 11
    push_cast at big
    obtain ⟨u, m, lies⟩ := h.hasScale (lt_add_one (E + 10))
    have same {y} (k : Kbar.HasMap y) : (powers o).r 0 ((act z).onMap y * (act z).onMap u.1) = (powers o).r 0 (y * u.1) := by
      simpa only [Maass.Reduction.ValuationRanks.Valuations.Powers.r_at_zero, PHom.onMap_comp _ k m] using! fix.same.pol_eq (k.comp m)
    refine h.hasScale.exists_multiplies fix.same m lies (by linarith) ?_ ?_ <;> by_contra! bad
    · obtain ⟨y, m', p, q⟩ := k 1 (by simp) z rat
      have inv {u : (L.Map Unit Unit)ˣ} (m : u ∈ Maass.Reduction.ValuationRanks.Valuations.autOver Kbar.toClass) : (act z).onMap u.1 * (act z).onMap u⁻¹.1 = 1 :=
        (PHom.onMap_comp _ m (inv_mem m)).symm.trans ((congrArg _ u.mul_inv).trans (PHom.onMap_one _))
      obtain ⟨w, e⟩ : ∃ w : (L.Map Unit Unit)ˣ, w.1 = (act z).onMap u.1 := ⟨⟨_, _, inv m, inv (inv_mem m)⟩, rfl⟩
      have a := (same m').trans_le (r_mul o (le_refl ((powers o).r ((-E - 10) * (1 : ℚ)) y)) lies.1 (by simp))
      rw [← e] at a bad
      have b := r_mul o a (le_refl ((powers o).r ((10 - E) * (modulus z * (1 : ℚ))) w⁻¹.1)) (zero_add _).ge
      have c := (powers o).r_add_inv_le w (-((10 - E) * (modulus z * (1 : ℚ))))
      rw [Units.mul_inv_cancel_right] at b; rw [neg_neg] at c
      specialize bad (-((10 - E) * (modulus z * (1 : ℚ)))) (by push_cast; nlinarith)
      exact (q.2.trans_le b).not_ge (add_le_of_le_of_nonpos (by simpa using p.1.le) (nonpos_of_add_le_right (c.trans bad)))
    obtain ⟨r, l⟩ := exists_rat_gt (E + 11); obtain ⟨y, m', p, q⟩ := k r (by linarith) z rat
    have a := (same m').ge.trans (r_mul o (le_refl ((powers o).r ((-E - 10) * (modulus z * r)) _)) (bad _) (add_neg_cancel _).ge)
    have b := r_mul o a lies.2 (show (10 - E) * r ≤ _ by nlinarith)
    rw [Units.mul_inv_cancel_right] at b; linarith [p.2, q.1]
  suffices t = modulus z from this ▸ mul
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨n, l⟩ := exists_nat_gt ((11 * t + 10 * modulus z) / ε); obtain ⟨E, big, δ, k⟩ := h n; obtain ⟨y, m, p, q⟩ := k 1 (by simp) z rat
  have a := ((powers o).monotone_r _).reflect_lt (q.1.trans (p.2.trans_le (mul m (lt_add_one _)).1))
  have b := ((powers o).monotone_r _).reflect_lt ((mul m (sub_one_lt _)).2.trans_lt (p.1.trans q.2))
  have E0 : 0 < E := (l.trans_le big).trans' (by positivity)
  replace l := (div_lt_iff₀ pos).1 (l.trans_le big); push_cast at a b
  exact abs_sub_le_iff.2 ⟨le_of_mul_le_mul_left (by linarith) E0, le_of_mul_le_mul_left (by linarith) E0⟩

theorem rkAt_le (fix : Fixes z v) (rat : ∃ r : ℚ, modulus z = r) (f : Mat ι κ) (x : Kbar X) {a b} (a0 : 0 ≤ a) (l : modulus z * a < b) :
    rkAt v a f X ≤ rkAt v b f (act z X) := by
  have z0 := modulus_pos z
  obtain ⟨c, p, q⟩ := exists_between (div_lt_div_of_pos_right ((lt_div_iff₀' z0).2 l) o)
  obtain ⟨d, p', q⟩ := exists_between q; obtain ⟨e, p'', q⟩ := exists_between q
  have c0 := (div_nonneg a0 o.le).trans_lt p
  exact (monotone_rkAt v f X ((div_le_iff₀' o).1 p.le)).trans <| ((numbers s).scalesPos o f X c0 p').2.trans <|
    ((h.multiplies fix rat).rOn constants_le fix.same f x (c0.trans p') p'').1.trans <|
      ((numbers s).scalesPos o f _ (mul_pos z0 (by linarith)) (mul_lt_mul_of_pos_left q z0)).1.trans (monotone_rkAt v f _ (le_of_eq (by have := o.ne'; field_simp)))

end Measures
end Arakelov.Places
