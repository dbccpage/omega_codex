import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.Defs

noncomputable section
namespace FiniteCoverTheory.Isolation
open Finset Real Filter
variable {K : Type}

namespace Scale
variable (σ : Scale K) (D : ℕ) (b : Finset K)

def level : ℕ := 48 * (D * σ.m * σ.t)

def unit : ℝ := 2 ^ (D * σ.m * σ.t)

abbrev reading : ReadingData := { ι := Fin σ.m × b, B := 2 ^ σ.t, pos := by positivity, β := fun x => 2 ^ σ.t * σ.β x.1 x.2 }

theorem cap_reading_eq_card_mul_log : (σ.reading b).cap = #b * log 2 * σ.m * σ.t := by simp [ReadingData.cap]; ring

theorem one_le_unit : 1 ≤ σ.unit D := one_le_pow₀ one_le_two

theorem pow_level : (2 : ℝ) ^ σ.level D = σ.unit D ^ 48 := pow_mul' ..

theorem rpow_level (a : ℕ) {c : ℝ} (h : 48 / c = a) : (2 : ℝ) ^ (σ.level D / c) = σ.unit D ^ a := by
  rw [unit, ← pow_mul, ← rpow_natCast, level]; push_cast; rw [← h]; ring_nf

structure Ample : Prop where
  pos : 0 < D
  m : 2 ≤ σ.m
  t : 3 ≤ σ.t
  level : σ.level D + 2 ≤ 2 ^ σ.t

namespace Ample
variable {σ D} (a : σ.Ample D)
include a

theorem sq_le : (2 ^ σ.t) ^ 2 ≤ σ.unit D := by
  rw [← pow_mul']; exact pow_le_pow_right₀ one_le_two (by gcongr; nlinarith [a.pos, a.m])

theorem t_le : 2 ^ σ.t ≤ σ.unit D := (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero).trans a.sq_le

theorem m_le : 2 ^ σ.m ≤ σ.unit D :=
  pow_le_pow_right₀ one_le_two ((Nat.le_mul_of_pos_left _ a.pos).trans (Nat.le_mul_of_pos_right _ (by linarith [a.t])))

theorem eight_le : (8 : ℝ) ≤ 2 ^ σ.t := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two a.t)

theorem two_le : 2 ≤ σ.unit D := by linarith [a.eight_le, a.t_le]

theorem t_le_level : σ.t ≤ σ.level D := by
  have := Nat.le_mul_of_pos_left σ.t (Nat.mul_pos a.pos (two_pos.trans_le a.m))
  unfold Scale.level; omega

theorem card_le_level {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ D) : Fintype.card (Fin σ.m × ι) ≤ σ.level D := by
  rw [Fintype.card_prod, Fintype.card_fin, Scale.level]
  nlinarith [Nat.mul_le_mul_left (D * σ.m) a.t, Nat.mul_le_mul_left σ.m c]

theorem card_le {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ D) : Fintype.card (Fin σ.m × ι) ≤ 2 ^ σ.t := by
  linarith [a.card_le_level c, a.level]

end Ample
end Scale

namespace HasScales
variable [Field K] [Algebra ℝ K] {k : Subfield K} {l : Filter (Scale K)} (h : HasScales k l) {D : ℕ} {b : Finset K}
include h

theorem le_t (Q : ℝ) : ∀ᶠ σ : Scale K in l, Q ≤ σ.t := (h.large ⌈Q⌉₊).mono fun _ a => Nat.ceil_le.1 a.2.1

theorem le_m (Q : ℝ) : ∀ᶠ σ : Scale K in l, Q ≤ σ.m := (h.large ⌈Q⌉₊).mono fun _ a => Nat.ceil_le.1 a.1

theorem le_mul_t (Q : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ σ : Scale K in l, Q ≤ ε * σ.t := (h.le_t (Q / ε)).mono fun _ => (div_le_iff₀' p).1

theorem log_level (p : 0 < D) (Q : ℝ) : ∀ᶠ σ : Scale K in l, Q * log (σ.level D) ≤ σ.t := by
  obtain ⟨N, hN⟩ := exists_nat_ge Q
  have t : Tendsto (fun σ : Scale K => (σ.t : ℝ)) l atTop := tendsto_atTop.2 h.le_t
  filter_upwards [h.large (3 * N), h.le_m 1, h.le_t 1, h.le_t (3 * N * (log 48 + log D)),
    t.eventually ((isLittleO_log_id_atTop.const_mul_left (3 * N)).bound one_pos)] with σ a m t c d
  rw [id, Real.norm_natCast, norm_eq_abs] at d
  refine (mul_le_mul_of_nonneg_right hN (log_natCast_nonneg _)).trans ?_
  push_cast [Scale.level] at a ⊢
  rw [log_mul, log_mul, log_mul] <;> try positivity
  linarith [a.2.2, (abs_le.1 d).2]

theorem ample (p : 0 < D) : ∀ᶠ σ : Scale K in l, σ.Ample D := by
  filter_upwards [h.large 3, h.log_level (D := 2 * D) (by omega) (log 2)⁻¹] with σ ⟨m, t, _⟩ c
  refine ⟨p, by omega, t, ?_⟩
  have : σ.level (2 * D) ≤ 2 ^ σ.t := by
    rw [inv_mul_le_iff₀' (by positivity)] at c
    exact_mod_cast le_pow_of_log_le two_pos c
  have z : 0 < D * σ.m * σ.t := by positivity
  unfold Scale.level at *; linarith

variable {ι : Type} [Fintype ι] {e : ι → K}

theorem spread_unit (i : LinearIndependent k e) (c : Fintype.card ι ≤ D) :
    ∀ᶠ σ : Scale K in l, Spread σ.t (σ.unit D ^ 12)⁻¹ fun x : Fin σ.m × ι => σ.β x.1 (e x.2) := by
  filter_upwards [h.spread i] with σ s z n le
  refine le_trans ?_ (s z n le)
  rw [Scale.unit, ← pow_mul, show D * σ.m * σ.t * 12 = 12 * σ.t * (σ.m * D) by ring]
  gcongr; norm_num

theorem exists_nearInt (i : LinearIndependent k e) (c : Fintype.card ι ≤ D) (p : 0 < D) : ∀ᶠ σ : Scale K in l, ∀ (y : ℝ) (x : Fin σ.m → ι → ℝ),
    ∃ u, |u - y| ≤ σ.unit D ^ 23 ∧ ∀ r i, NearInt ((2 ^ σ.t) ^ 4)⁻¹ (u * σ.β r (e i) - x r i) := by
  filter_upwards [h.spread_unit i c, h.ample p] with σ s a y x
  have := σ.one_le_unit D
  obtain ⟨u, le, n⟩ := s.exists_nearInt (by positivity) (a.card_le c) y fun z => x z.1 z.2
  refine ⟨u, le.trans ?_, fun r i => pow_mul' (2 : ℝ) .. ▸ n (r, i)⟩
  rw [div_inv_eq_mul, pow_add _ 11 12, Fintype.card_prod, Fintype.card_fin]
  gcongr ?_ * _
  rw [Scale.unit, ← pow_mul, show D * σ.m * σ.t * 11 = 11 * σ.t * (σ.m * D) by ring]
  gcongr; norm_num

theorem tame (i : LinearIndependent k ((↑) : b → K)) (c : #b ≤ D) (p : 0 < D) : ∀ᶠ σ : Scale K in l, (σ.reading b).Tame (σ.level D) := by
  classical
  filter_upwards [h.spread_unit (D := D) i (by simpa), h.ample p, eventually_all.2 fun x : b => h.small x] with σ s a sm x
  have := σ.one_le_unit D
  rw [rpow_neg two_pos.le, σ.rpow_level D 12 (by norm_num), abs_mul, abs_of_pos (by positivity)]
  constructor
  · refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two))
    simpa [Pi.single_apply] using s (Pi.single x 1) (by simp) fun y => by by_cases y = x <;> simp [*, one_le_pow₀]
  calc _ ≤ σ.unit D * σ.unit D := by gcongr; exacts [a.t_le, (sm _ _).trans a.m_le]
    _ ≤ _ := sq (σ.unit D) ▸ pow_le_pow_right₀ this (by norm_num)

theorem full (i : LinearIndependent k ((↑) : b → K)) (c : #b ≤ D) (p : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : Scale K in l, ∀ η ≥ ε * (σ.reading b).cap, (σ.reading b).Full (σ.level D) η := by
  have c' : Fintype.card b ≤ D := by simpa
  filter_upwards [h.spread_unit i c', h.ample p, eventually_all.2 fun x : b => h.small x, h.le_mul_t (log 8) (ε := ε * log 2) (by positivity)]
    with σ s a sm t η hη x v ⟨v₁, v₂⟩ y
  have X := σ.one_le_unit D
  rw [rpow_neg two_pos.le] at v₁
  rw [σ.rpow_level D 6 (by norm_num)] at v₁ v₂
  have av : |v / 2 ^ σ.level D| = |v| / σ.unit D ^ 48 := by rw [abs_div, abs_pow, abs_two, σ.pow_level]
  refine le_trans ?_ ((s.ncard_le (M := 4 ^ σ.level D) (h := v / 2 ^ σ.level D) (by positivity) ?_ ?_ x
    fun l => ((y l).val + 1 / 2) / 2 ^ σ.t).trans ?_)
  · refine Nat.cast_le.2 (Set.ncard_le_ncard (fun j ⟨lt, e⟩ => ⟨lt, fun l => ?_⟩) ((Set.finite_lt_nat _).subset fun _ h => h.1))
    set w := 2 ^ σ.t * σ.β l.1 l.2 * (x + v * j / 2 ^ σ.level D)
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (y l).val ⌊w⌋ (2 ^ σ.t)).1 (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← e]; rfl)
    have hz : ((y l).val : ℝ) = ⌊w⌋ - 2 ^ σ.t * z := by have := congrArg (Int.cast (R := ℝ)) hz; push_cast at this; linarith
    refine ⟨z, ?_⟩
    calc _ = |(w - ⌊w⌋ - 1 / 2) / 2 ^ σ.t| := by rw [hz]; generalize ⌊w⌋ = f; congr 1; simp only [w]; field_simp; ring
      _ ≤ 1 / 2 / 2 ^ σ.t := by
        rw [abs_div, abs_pow, abs_two]; gcongr; rw [abs_le]; constructor <;> linarith [Int.floor_le w, Int.lt_floor_add_one w]
      _ = _ := by field_simp
  · have : ∑ x : Fin σ.m × b, |σ.β x.1 x.2| ≤ σ.unit D * σ.unit D := by
      refine (sum_le_sum fun x _ => (sm _ _).trans a.m_le).trans ?_
      rw [sum_const, nsmul_eq_mul]; gcongr; exact le_trans (mod_cast a.card_le c') a.t_le
    rw [av, pow_mul']
    calc _ ≤ σ.unit D ^ 6 / σ.unit D ^ 48 * (σ.unit D ^ 10 * (σ.unit D * σ.unit D)) := by gcongr; exact a.t_le
      _ = 1 / σ.unit D ^ 30 := by field_simp
      _ ≤ _ := by gcongr; exact a.two_le.trans (le_self_pow₀ X (by norm_num))
  · rw [av, show ((4 ^ σ.level D : ℕ) : ℝ) = (σ.unit D ^ 48) ^ 2 by rw [← σ.pow_level, pow_right_comm]; norm_num]
    calc _ ≤ σ.unit D := by rw [← pow_mul', Scale.unit, mul_comm D, Fintype.card_prod, Fintype.card_fin]; gcongr; norm_num
      _ ≤ σ.unit D ^ 30 := le_self_pow₀ X (by norm_num)
      _ = (σ.unit D ^ 48) ^ 2 * ((σ.unit D ^ 6)⁻¹ / σ.unit D ^ 48 * (σ.unit D ^ 12)⁻¹) := by field_simp
      _ ≤ _ := by gcongr
  · push_cast; gcongr
    rw [← log_le_iff_le_exp (by positivity), log_pow, log_div (by positivity) (by positivity), log_pow]
    simp only [σ.cap_reading_eq_card_mul_log, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hη ⊢
    linarith [mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ σ.m * #b by positivity)]

theorem sharp (b : Finset K) {η : ℝ} (p : 0 < η) : ∀ᶠ σ : Scale K in l, ∀ S g, (σ.reading b).Sharp (η * σ.m * σ.t) S g := by
  filter_upwards [h.le_mul_t #b p] with σ t S g
  refine ⟨1, zero_le_one, ?_, fun _ _ _ => (abs_sub_round _).trans (by norm_num)⟩
  simp; linarith [mul_le_mul_of_nonneg_left t σ.m.cast_nonneg]

end HasScales
end FiniteCoverTheory.Isolation
