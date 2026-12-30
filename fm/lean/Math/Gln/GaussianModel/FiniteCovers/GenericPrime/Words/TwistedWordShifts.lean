import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.LeadingDigits
import Gln.GaussianModel.FiniteCovers.GenericPrime.Twist

noncomputable section
namespace FiniteCoverTheory.Generic.WordFamilyBounds
open Entropy Isolation Isolation.Basics Real Set Matrix
variable {D n N t m m' d : ℕ} {δ ε g g' : ℝ} {c c₀ v v₀ : Fin D → ℝ}

theorem markVar_eq (t m : ℕ) (c : Fin D → ℝ) : markVar (n := n) t m c = fun x => digit (2 ^ t) (m * (c ⬝ᵥ x.vec)) := by
  ext; simp [digit, markVar]

def slide (v : Fin D → ℝ) : Equiv.Perm (Box D n × Fin N) := .prodCongrLeft fun u => .addRight fun i => round (2 ^ n * ((u.1 : ℝ) • v) i)

theorem slide_apply (v : Fin D → ℝ) (x : Box D n × Fin N) : slide v x = (x.1.move ((x.2.1 : ℝ) • v), x.2) := rfl

theorem given_testVar_le (m : ℕ) (v : Fin D → ℝ) : given id (testVar (n := n) (N := N) m v) ≤ logb 2 (N / m + 1) := by
  grw [given_le_of_carry (fun x => x.2.1 / m) fun x y a b => (slide v).injective ?_,
    ent_le_of_mem (s := .Iic (N / m)) fun x : Box D n × Fin N => Finset.mem_Iic.2 (Nat.div_le_div_right x.2.2.le)]
  · rw [Nat.card_Iic, Nat.cast_succ]; exact logb_le_logb_of_le one_lt_two (by positivity) (by grw [Nat.cast_div_le])
  · obtain ⟨a, e⟩ := Prod.ext_iff.1 a
    exact Prod.ext a (Fin.ext (Nat.ext_div_mod b e))

variable [NeZero N]

theorem le_given_testVar (p : 0 < m) (v : Fin D → ℝ) : logb 2 (N / m) ≤ given id (testVar (n := n) (N := N) m v) := by
  have := NeZero.pos N
  grw [given_id, ent_le_of_mem (s := .univ ×ˢ .range m) (k := testVar m v) (by simp [testVar, Nat.mod_lt _ p])]
  rw [Finset.card_product, Finset.card_univ, Finset.card_range, Fintype.card_prod, Fintype.card_fin, ← logb_div (by positivity) (by positivity),
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

theorem given_testVar_near (p : 0 < m) (v : Fin D → ℝ) {t K : ℝ} (pos : 0 ≤ t) (h : |logb 2 N - logb 2 m - t| ≤ K) :
    |given id (testVar (n := n) (N := N) m v) - t| ≤ K + 1 := by
  have := NeZero.pos N
  rw [← logb_div (by positivity) (by positivity), abs_le] at h
  have a : (N / m : ℝ) ≤ 2 ^ (t + K) := (logb_le_iff_le_rpow one_lt_two (by positivity)).1 (by linarith)
  have b : logb 2 (N / m + 1) ≤ t + K + 1 := (logb_le_iff_le_rpow one_lt_two (by positivity)).2 <| by
    rw [rpow_add_one two_ne_zero]; linarith [one_le_rpow one_le_two (by linarith : 0 ≤ t + K)]
  exact abs_le.2 ⟨by linarith [le_given_testVar (n := n) (N := N) p v], by linarith [given_testVar_le (n := n) (N := N) m v]⟩

def Shifts (n N : ℕ) (δ : ℝ) (c v : Fin D → ℝ) (g : ℝ) : Prop :=
  Slight δ fun x : Box D n × Fin N => c ⬝ᵥ (slide v x).1.vec - c ⬝ᵥ x.1.vec - x.2.1 * g

theorem shifts_of_crosses (h : Crosses n c v g) {s : ℝ} (l : N * |s| ≤ 2 ^ (n / 2 : ℝ)) : Shifts n N (17 * 2 ^ (-(n / 8 : ℝ))) c (s • v) (s * g) := by
  have := h.prob_crossing_le (u := ⟨Fin N, fun u => u.1 * s⟩) fun (u : Fin N) => by dsimp only; grw [← l, abs_mul, Nat.abs_cast, u.2.le]
  refine (Slight.of_rare (δ := 2 ^ (-(n / 2 : ℝ))) this (by positivity) fun x e => ⟨0, ?_⟩).mono ?_ fun _ => rfl
  · simpa [slide_apply, Push.var, mul_smul, sub_sub, mul_assoc] using e
  · obtain ⟨q, one, pow⟩ := exists_root n
    simp only [rpow_neg zero_le_two, pow, mul_pow, inv_pow]
    grw [← le_self_pow₀ one (n := 4) (by simp), ← le_self_pow₀ one (n := 2) (by simp)]; linarith

namespace Shifts

theorem mul (h : Shifts n N δ c v g) (m : ℕ) {η : ℝ} (near : NearInt η (m * g - g')) (l : m * δ + N * η ≤ ε) : Shifts n N ε ((m : ℝ) • c) v g' := by
  have p : 0 ≤ η := let ⟨_, l⟩ := near; (abs_nonneg _).trans l
  refine ((Slight.mul h m).add (.of_near fun x => Chars.near_mono (Chars.near_mul near x.2.1) ?_ rfl)).mono l fun x => ?_
  · grw [Int.cast_natCast, Nat.abs_cast, x.2.2.le]
  · simp only [smul_dotProduct, smul_eq_mul, Int.cast_natCast]; ring

omit [NeZero N] in
theorem silent (h : Shifts n N δ c v 0) (l : 2 ^ t * (m * δ) ≤ 1) (m') : given (fun x : Box D n × Fin N => markVar t m c x.1) (testVar m' v) ≤ 16 := by
  refine (Slight.given_le (X := fun x : Box D n × Fin N => m * (c ⬝ᵥ x.1.vec)) (w := testVar m' v) (fun w => m * (c ⬝ᵥ w.1.vec))
    ((Slight.mul h m).neg.mono le_rfl fun _ => by simp only [testVar, slide_apply]; ring) (2 ^ t)).trans' (by simp [digit, markVar]) |>.trans ?_
  push_cast; linarith

theorem audible (h : Shifts n N δ c v (d : ℝ)⁻¹) (p : 0 < d) (l : d * (m * δ) ≤ 1) (long : d ≤ 2 * 2 ^ t) (a : d.Coprime m) (b : d.Coprime m') :
    given id (testVar (n := n) (N := N) m' v) ≤
      given (fun x : Box D n × Fin N => markVar t m c x.1) (testVar m' v) + given id (testVar (n := n) (N := N) (d * m') v) + 32 := by
  let w (x : Box D n × Fin N) := (markVar t m c x.1, testVar m' v x)
  have A := Slight.given_le (X := fun x : Box D n × Fin N => m * x.2.1 / d) (w := w) (fun w => m * (c ⬝ᵥ w.2.1.vec) - w.1.val / (2 ^ t : ℕ))
    (((Slight.mul h m).add (.of_near fun x => near_digit (2 ^ t) (m * (c ⬝ᵥ x.1.vec)))).neg.mono le_rfl fun _ => by
      simp only [w, testVar, slide_apply, markVar_eq]; ring) d
  have e (u : ℕ) : digit d (m * u / d) = (m * u : ℕ) := by rw [digit, mul_div_cancel₀ _ (by positivity), ← Nat.cast_mul, Int.floor_natCast, Int.cast_natCast]
  simp only [e] at A
  have B : given id (fun x => (((m * x.2.1 : ℕ) : ZMod d), w x)) ≤ given id (testVar (n := n) (N := N) (d * m') v) :=
    given_mono (fun _ _ _ => id) fun x y e => by
      simp only [w, testVar, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff] at e ⊢
      exact ⟨e.2.2.1, (Nat.modEq_and_modEq_iff_modEq_mul b).1 ⟨e.1.cancel_left_of_coprime a, e.2.2.2⟩⟩
  have : d * ((2 ^ t : ℕ) : ℝ)⁻¹ ≤ 2 := (mul_inv_le_iff₀ (by positivity)).2 (mod_cast long)
  linarith [given_le_add_given id (testVar m' v) fun x : Box D n × Fin N => markVar t m c x.1,
    given_le_add_given id w fun x => ((m * x.2.1 : ℕ) : ZMod d)]

theorem gates (h : Shifts n N δ c v g) (h₀ : Shifts n N δ c₀ v₀ g) {γ : Equiv.Perm (Box D n)} (near : Slight δ fun x => c₀ ⬝ᵥ (γ x).vec - c ⬝ᵥ x.vec) :
    ∃ σ : Equiv.Perm (Box D n × Fin N), (∀ m x y, testVar m v₀ (σ x) = testVar m v₀ (σ y) ↔ testVar m v x = testVar m v y) ∧
      ∀ t m : ℕ, 2 ^ t * (m * δ) ≤ 1 → gap (fun x => markVar t m c₀ (σ x).1) (fun x => markVar t m c x.1) ≤ 80 := by
  obtain ⟨σ, e, u⟩ : ∃ σ : Equiv.Perm (Box D n × Fin N), (∀ x, (slide v₀ (σ x)).1 = γ (slide v x).1) ∧ ∀ x, (σ x).2 = x.2 :=
    ⟨((slide v).trans (γ.prodCongr (.refl _))).trans (slide v₀).symm, by simp, fun _ => rfl⟩
  have test (m v) (x : Box D n × Fin N) : testVar m v x = ((slide v x).1, x.2.1 % m) := rfl
  refine ⟨σ, by simp [test, e, u], fun t m l => ?_⟩
  have s := ((Slight.add h ((near.comp uniform_fst).comp (uniform_equiv (slide v)))).add (Slight.comp h₀ (uniform_equiv σ)).neg).mul m
  simp only [e, u] at s
  have a := Slight.given_digit (d := 1) (X := fun x => m * (c₀ ⬝ᵥ (σ x).1.vec)) (Y := fun x => m * (c ⬝ᵥ x.1.vec))
    (s.mono le_rfl fun _ => by ring) (2 ^ t) (2 ^ t)
  have b := Slight.given_digit (d := 1) (Y := fun x => m * (c₀ ⬝ᵥ (σ x).1.vec)) (X := fun x => m * (c ⬝ᵥ x.1.vec))
    (s.neg.mono le_rfl fun _ => by ring) (2 ^ t) (2 ^ t)
  have : ((2 ^ t : ℕ) : ℝ) * (m * (δ + δ + δ) + (1 : ℕ) / (2 ^ t : ℕ)) ≤ 4 := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]; push_cast; linarith
  simp only [markVar_eq, gap]; linarith

end Shifts

theorem given_next {t' : ℕ} (l : 2 ^ t' * d ≤ 2 * 2 ^ t) (m : ℕ) (c : Fin D → ℝ) : given (markVar (n := n) t' m ((d : ℝ) • c)) (markVar t m c) ≤ 24 := by
  have : ((2 ^ t' : ℕ) : ℝ) * (d / (2 ^ t : ℕ)) ≤ 2 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; exact_mod_cast l
  rw [markVar_eq, markVar_eq]
  exact (Slight.given_digit (d := d) (δ := 0) (.of_near fun _ => ⟨0, by simp [mul_left_comm]⟩) ..).trans (by linarith)

end FiniteCoverTheory.Generic.WordFamilyBounds
