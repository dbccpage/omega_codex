import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.IndependentReading
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.ReadingShiftCount

noncomputable section
namespace FiniteCoverTheory.Isolation
open Finset Real Filter
variable {K : Type} {D : ℕ}

namespace Many
variable {ι : Type} [Fintype ι] {ε ε' A : ℝ} {t : ℕ} {s : ι → ℝ}

theorem near_of {x y : ℝ} (h : NearInt ε x) (e : |y - x| + ε ≤ ε') : NearInt ε' y := h.imp fun m _ => by linarith [abs_sub_le y x m]

theorem near_sum {c : ι → ℤ} (h : ∀ i, NearInt ε (s i)) (le : ∀ i, |(c i : ℝ)| ≤ A) : NearInt (Fintype.card ι * (A * ε)) (∑ i, c i * s i) := by
  choose m hm using h
  refine ⟨∑ i, c i * m i, ?_⟩
  push_cast [← sum_sub_distrib, ← mul_sub]
  calc _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : ι, A * ε := sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul (le i) (hm i) (abs_nonneg _) ((abs_nonneg _).trans (le i))
    _ = _ := by simp

theorem near_of_floor {B : ℕ} (p : 0 < B) {x y : ℝ} (h : (⌊B * y⌋ : ZMod B) = ⌊B * x⌋) : NearInt (B : ℝ)⁻¹ (x - y) := by
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 h
  have hz : (⌊B * x⌋ - ⌊B * y⌋ : ℝ) = B * z := mod_cast hz
  refine ⟨z, ?_⟩
  rw [← one_div, le_div_iff₀ (mod_cast p), ← Nat.abs_cast B, ← abs_mul, abs_le]
  constructor <;> linarith [Int.floor_le (B * x), Int.lt_floor_add_one (B * x), Int.floor_le (B * y), Int.lt_floor_add_one (B * y)]

theorem near_long (c : Fintype.card ι ≤ 2 ^ t) (h : ∀ i, NearInt ((2 ^ t) ^ 4)⁻¹ (s i)) (x : ι → Fin (2 ^ t)) :
    NearInt ((2 ^ t) ^ 2)⁻¹ (∑ i, (x i : ℕ) * s i) := by
  refine near_of (near_sum (c := fun i => (x i : ℕ)) (A := 2 ^ t) h fun i => by simp; exact_mod_cast (x i).2.le) ?_
  simp only [Int.cast_natCast, sub_self, abs_zero, zero_add]
  calc _ ≤ (2 : ℝ) ^ t * (2 ^ t * ((2 ^ t) ^ 4)⁻¹) := by gcongr; exact_mod_cast c
    _ = _ := by field_simp

theorem abs_long_le {σ : Scale K} (a : σ.Ample D) (c : Fintype.card ι ≤ 2 ^ σ.t) {N : ℕ} (h : ∀ i, |s i| ≤ σ.unit D ^ N) (x : ι → Fin (2 ^ σ.t)) :
    |(Push.long σ.t s).u x| ≤ σ.unit D ^ (N + 1) := by
  have := σ.one_le_unit D
  calc _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : ι, 2 ^ σ.t * σ.unit D ^ N := by simp only [abs_mul, Nat.abs_cast]; gcongr with i; exacts [mod_cast (x i).2.le, h i]
    _ ≤ (2 ^ σ.t) ^ 2 * σ.unit D ^ N := by rw [sum_const, nsmul_eq_mul, sq, mul_assoc]; gcongr; exact_mod_cast c
    _ ≤ _ := by rw [pow_succ' _ N]; gcongr; exact a.sq_le

theorem tiny {σ : Scale K} (a : σ.Ample D) {u z : ℝ} {Q : ℕ} (hu : |u| ≤ σ.unit D ^ 52) (hQ : 53 * D ≤ Q) (hz : |z| ≤ (2 ^ (Q * σ.m * σ.t))⁻¹) :
    |u * z| ≤ ((2 ^ σ.t) ^ 2)⁻¹ := by
  have := σ.one_le_unit D
  have : |z| ≤ (σ.unit D ^ 53)⁻¹ := hz.trans (by simp only [Scale.unit, ← pow_mul', ← mul_assoc]; gcongr; norm_num)
  calc _ ≤ σ.unit D ^ 52 * (σ.unit D ^ 53)⁻¹ := by rw [abs_mul]; gcongr
    _ = (σ.unit D)⁻¹ := by field_simp
    _ ≤ _ := by gcongr; exact a.sq_le

end Many
open Many

def Scale.Kills (σ : Scale K) (b : Finset K) (u : ℝ) : Prop := ∀ r (x : b), NearInt ((2 ^ σ.t) ^ 2)⁻¹ (u * σ.β r x)

theorem Scale.kills_long {σ : Scale K} {b : Finset K} {ι : Type} [Fintype ι] {s : ι → ℝ} (c : Fintype.card ι ≤ 2 ^ σ.t)
    (h : ∀ i r (x : b), NearInt ((2 ^ σ.t) ^ 4)⁻¹ (s i * σ.β r x - 0)) (x : ι → Fin (2 ^ σ.t)) : σ.Kills b ((Push.long σ.t s).u x) := fun r y => by
  simpa only [Push.long, sum_mul, mul_assoc, sub_zero] using near_long c (h · r y) x

namespace HasScales
variable [Field K] [Algebra ℝ K] {k : Subfield K} {l : Filter (Scale K)} (h : HasScales k l) {b U : Finset K} {g : ℝ} (p : 0 < D)
include h p

theorem multiple {y : K} (mem : g • y ∈ Submodule.span k (b : Set K)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ σ : Scale K in l, ∃ q : ℕ, 0 < q ∧ q * 6 ≤ exp (ε * σ.t) ∧
    ∀ r u, |u| ≤ σ.unit D ^ 51 → (∀ x ∈ b, NearInt (2 * ((2 ^ σ.t) ^ 2)⁻¹) (u * σ.β r x)) → NearInt (2 ^ σ.t)⁻¹ (q * u * g * σ.β r y) := by
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max ((53 * D : ℕ) : ℝ) (2 * log 2 / ε))
  rw [max_le_iff, Nat.cast_le, div_le_iff₀ hε] at hQ
  have Q2 : 2 ≤ Q := by omega
  filter_upwards [h.relation (x := g • y) (e := ((↑) : b → K)) (by simpa) Q, h.smul g y Q, h.ample p, h.le_mul_t (2 * log 6) hε, h.le_t ((4 * #b) ^ 2)]
    with σ ⟨q, c, q0, qQ, cQ, rel⟩ sm a t₁ t₂
  refine ⟨q, q0, ?_, fun r u hu n => ?_⟩
  · have := log_le_log (by positivity) (show (q : ℝ) ^ Q ≤ 2 ^ σ.t from mod_cast qQ)
    rw [log_pow, log_pow] at this
    have : 2 * log q ≤ ε * σ.t := le_of_mul_le_mul_left (a := (Q : ℝ)) (by linarith [mul_le_mul_of_nonneg_left hQ.2 σ.t.cast_nonneg]) (by positivity)
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity)]; linarith
  have X := σ.one_le_unit D
  have qu : |q * u| ≤ σ.unit D ^ 52 := by
    rw [abs_mul, Nat.abs_cast, pow_succ']; gcongr; exact le_trans (mod_cast (Nat.le_self_pow (by omega) q).trans qQ) a.t_le
  have e₂ := abs_le.1 (tiny a qu hQ.1 (sm r))
  have e₁ := abs_le.1 (tiny a (hu.trans (pow_le_pow_right₀ X (by norm_num))) hQ.1 (rel r))
  refine near_of (near_sum (c := c) (A := √(2 ^ σ.t)) (fun x : b => n x x.2) fun i => abs_le_sqrt ?_) ?_
  · obtain z | z := eq_or_ne (c i) 0
    · simp [z]
    rw [← sq_abs]; exact_mod_cast (pow_le_pow_right₀ (Int.one_le_abs z) Q2).trans (cQ i)
  have s : 4 * #b ≤ √(2 ^ σ.t) := le_sqrt_of_sq_le (t₂.trans (mod_cast σ.t.lt_two_pow_self.le))
  have s : 2 + 2 * #b * √(2 ^ σ.t) ≤ 2 ^ σ.t := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 ^ σ.t by positivity), sqrt_nonneg (2 ^ σ.t), a.eight_le]
  have s := mul_le_mul_of_nonneg_right s (show (0 : ℝ) ≤ ((2 ^ σ.t) ^ 2)⁻¹ by positivity)
  rw [show (2 ^ σ.t * ((2 ^ σ.t) ^ 2)⁻¹ : ℝ) = (2 ^ σ.t)⁻¹ by field_simp] at s
  simp only [mul_left_comm _ u, ← mul_sum, Fintype.card_coe, ← le_sub_iff_add_le]
  rw [abs_le]; constructor <;> linarith

theorem silent {W : Finset K} (mem : ∀ y : b, g • y.1 ∈ Submodule.span k (U ∪ W : Set K)) {η : ℝ} (hη : 2 * #W * log 2 < η) :
    ∀ᶠ σ : Scale K in l, ∀ S, (∀ u ∈ S, |u| ≤ σ.unit D ^ 50 ∧ σ.Kills U u) → (σ.reading b).Silent (η * σ.m * σ.t) S g := by
  classical
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt (sub_pos.2 hη) #b
  filter_upwards [h.sharp b (lt_of_le_of_lt (by positivity) hη), h.ample p,
    eventually_all.2 fun y : b => h.multiple p (coe_union U W ▸ mem y) hε] with σ sh a mul S hS
  choose q q0 le near using mul
  refine ⟨sh S g, (Nat.cast_le.2 (ncard_shift_le (σ.reading b) (q := fun x => q x.2)
    (fun u (x : Fin σ.m × W) => (⌊((2 ^ σ.t) ^ 2 : ℕ) * (u * σ.β x.1 x.2)⌋ : ZMod ((2 ^ σ.t) ^ 2))) (fun _ => q0 _) ?_)).trans ?_⟩
  · rintro u hu v hv e ⟨r, y⟩
    obtain ⟨z, hz⟩ := near y r (u - v) (by rw [pow_succ]; nlinarith [abs_sub u v, (hS u hu).1, (hS v hv).1, a.two_le, abs_nonneg u]) fun x hx => by
      rw [sub_mul]
      obtain hx | hx := mem_union.1 hx
      · obtain ⟨i, hi⟩ := (hS u hu).2 r ⟨x, hx⟩
        obtain ⟨j, hj⟩ := (hS v hv).2 r ⟨x, hx⟩
        exact ⟨i - j, by rw [abs_le] at *; push_cast; constructor <;> linarith⟩
      exact near_of (near_of_floor (by positivity) (congrFun e (r, ⟨x, hx⟩))) (by simp [two_mul])
    refine ⟨z, le_trans (le_of_eq ?_) ((le_div_iff₀ (by positivity)).1 (hz.trans_eq (one_div _).symm))⟩
    rw [← abs_of_pos (show (0 : ℝ) < 2 ^ σ.t by positivity), ← abs_mul]; congr 1; simp; ring
  calc _ ≤ ((exp (log 2) ^ σ.t) ^ 2) ^ (σ.m * #W) * ∏ _x : Fin σ.m × b, exp (ε * σ.t) := by
        push_cast; gcongr with x; exacts [by simp [exp_log], le _]
    _ ≤ _ := by
      simp only [prod_const, ← exp_nat_mul, ← exp_add, exp_le_exp, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      push_cast; linarith [mul_le_mul_of_nonneg_left lt.le (show (0 : ℝ) ≤ σ.m * σ.t by positivity)]

theorem sweep (i : LinearIndependent k ((↑) : U → K)) (c : #U ≤ D) {E : ℕ} (le : D ≤ E) : ∀ᶠ σ : Scale K in l, ∃ s : Fin ((σ.level E - σ.level D) / σ.t + 2) → ℝ,
    (∀ i, |s i - 2 ^ (σ.level D + i * σ.t) / 2 ^ σ.t| ≤ 2 ^ (σ.level D / 2 : ℝ)) ∧
      ∀ x, |(Push.long σ.t s).u x| ≤ σ.unit E ^ 50 ∧ σ.Kills U ((Push.long σ.t s).u x) := by
  filter_upwards [h.exists_nearInt i (by simpa) p, h.ample (p.trans_le le)] with σ ex a
  choose s hs near using fun y => ex y fun _ _ => 0
  have c : Fintype.card (Fin ((σ.level E - σ.level D) / σ.t + 2)) ≤ 2 ^ σ.t := by
    have := Nat.div_le_self (σ.level E - σ.level D) σ.t
    have := a.level
    rw [Fintype.card_fin]; omega
  have X := σ.one_le_unit D
  refine ⟨fun i => s _, fun i => (hs _).trans ?_, fun x => ⟨abs_long_le a c (fun i => ?_) x, Scale.kills_long c (fun _ => near _) x⟩⟩
  · rw [σ.rpow_level D 24 (by norm_num)]; exact pow_le_pow_right₀ X (by norm_num)
  have lv : σ.level D ≤ σ.level E := by unfold Scale.level; gcongr
  have y : |(2 ^ (σ.level D + i * σ.t) / 2 ^ σ.t : ℝ)| ≤ σ.unit E ^ 48 := by
    rw [abs_of_pos (by positivity), ← σ.pow_level, div_le_iff₀ (by positivity), ← pow_add]
    refine pow_le_pow_right₀ one_le_two ?_
    linarith [Nat.div_mul_le_self (σ.level E - σ.level D) σ.t, Nat.mul_le_mul_right σ.t (Nat.le_of_lt_succ i.2), Nat.sub_add_cancel lv]
  have : σ.unit D ^ 23 ≤ σ.unit E ^ 48 := (pow_le_pow_right₀ X (n := 48) (by norm_num)).trans (by simp only [← σ.pow_level]; gcongr; norm_num)
  generalize (2 ^ (σ.level D + i * σ.t) / 2 ^ σ.t : ℝ) = z at y
  rw [pow_succ]; nlinarith [abs_sub_abs_le_abs_sub (s z) z, hs z, a.two_le, abs_nonneg z]

theorem audible {c : Finset K} (sub : c ⊆ b) (i : LinearIndependent k (Sum.elim ((↑) : U → K) fun y : c => g • y.1)) (le : #U + #c ≤ D) :
    ∀ᶠ σ : Scale K in l, ∃ s : Fin σ.m × c → ℝ, (∀ i, |s i| ≤ σ.unit D ^ 23) ∧ (∀ x, σ.Kills U ((Push.long σ.t s).u x)) ∧
      Function.Injective fun x => (σ.reading b).shift ((Push.long σ.t s).u x * g) := by
  classical
  filter_upwards [h.exists_nearInt i (by simpa) p, h.ample p, eventually_all.2 fun y : c => h.smul g y (53 * D)] with σ ex a sm
  choose s hs near using fun i : Fin σ.m × c => ex 0 fun r => Sum.elim (fun _ => 0) fun y => if i = (r, y) then (2 ^ σ.t)⁻¹ else 0
  simp only [sub_zero] at hs
  have N := a.card_le (ι := c) (by simp; omega)
  refine ⟨s, hs, Scale.kills_long N fun i r x => near i r (.inl x), ?_⟩
  suffices e : ∀ (x : Fin σ.m × c → Fin (2 ^ σ.t)) r (y : c), (σ.reading b).shift ((Push.long σ.t s).u x * g) (r, ⟨y, sub y.2⟩) = (x (r, y) : ℕ) by
    intro (x : _ → Fin _) (x' : _ → Fin _) eq
    refine funext fun ⟨r, y⟩ => Fin.ext ?_
    have := congrArg ZMod.val ((e x r y).symm.trans ((congrFun eq _).trans (e x' r y)))
    rwa [ZMod.val_natCast_of_lt (x _).2, ZMod.val_natCast_of_lt (x' _).2] at this
  intro x r y
  obtain ⟨z, hz⟩ := near_long N (fun i => near i r (.inr y)) x
  have e := tiny a ((abs_long_le a N hs x).trans (pow_le_pow_right₀ (σ.one_le_unit D) (by norm_num))) le_rfl (sm y r)
  simp only [Sum.elim_inr, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_assoc, ← sum_mul] at hz
  change |(Push.long σ.t s).u x * _ - _ - _| ≤ _ at hz
  generalize (Push.long σ.t s).u x = u at e hz
  suffices round (2 ^ σ.t * σ.β r y * (u * g)) = (x (r, y) : ℕ) + (2 ^ σ.t : ℕ) * z by
    rw [ReadingData.shift, this, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  have T := a.eight_le
  have w : |u * g * σ.β r y - (x (r, y) : ℕ) * (2 ^ σ.t)⁻¹ - z| ≤ 2 * ((2 ^ σ.t) ^ 2)⁻¹ := by rw [abs_le] at *; constructor <;> linarith
  have : |2 ^ σ.t * σ.β r y * (u * g) - (x (r, y) : ℕ) - 2 ^ σ.t * z| ≤ 2 / 8 :=
    calc _ = |2 ^ σ.t * (u * g * σ.β r y - (x (r, y) : ℕ) * (2 ^ σ.t)⁻¹ - z)| := by congr 1; field_simp
      _ ≤ 2 ^ σ.t * (2 * ((2 ^ σ.t) ^ 2)⁻¹) := by rw [abs_mul, abs_pow, abs_two]; gcongr
      _ = 2 / 2 ^ σ.t := by field_simp
      _ ≤ _ := by gcongr
  rw [round_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith [abs_le.1 this]

end HasScales
end FiniteCoverTheory.Isolation
