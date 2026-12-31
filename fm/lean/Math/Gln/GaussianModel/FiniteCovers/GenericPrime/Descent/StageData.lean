import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.AverageTest
import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.Crossing

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Isolation Entropy Filter Real Matrix
open Set hiding pair_comm
open scoped BigOperators
variable {Z : Flow}

theorem near_mono {F : Coef Z} {n' n y z} (h : F.Near n y z) (l : n' ≤ n) : F.Near n' y z := fun i j =>
  have : ((2 : ℝ) ^ (15 * n))⁻¹ ≤ (2 ^ (15 * n'))⁻¹ := by gcongr; exact one_le_two
  ⟨(h i j).1.trans this, (h i j).2.trans this⟩

theorem abs_form_sub_le {F : Coef Z} {n y y' z} (h : F.Near n y z) (k : F.Near n y' z) (l : 2 * F.D * ‖F.ev‖ ≤ 2 ^ n) (j) :
    |F.form y j - F.form y' j| ≤ (2 ^ n)⁻¹ ^ 2 := by
  rw [Coef.form, Coef.form, vecMul, vecMul, ← dotProduct_sub]
  refine (Basics.abs_dot_le (norm_le_pi_norm F.ev) fun i => (abs_sub_le _ _ _).trans (add_le_add (h i j).2 ((abs_sub_comm ..).trans_le (k i j).2))).trans ?_
  have := l.trans (le_self_pow₀ (one_le_pow₀ one_le_two) (n := 13) (by simp))
  rw [pow_mul']; field_simp; linarith

variable [Linear Z]

theorem exists_dir (F : Coef Z) : ∃ C : ℝ, ∀ ⦃i n ξ X κ z y⦄, 0 ≤ ξ → Close X (F.pt i) ξ z → F.Near n y z → (2 ^ (15 * n))⁻¹ ≤ X⁻¹ → C * X⁻¹ ≤ κ → κ ≤ 1 →
    2⁻¹ ≤ F.dir y i ∧ ∀ j ≠ i, |F.dir y j| ≤ κ * F.dir y i := by
  obtain ⟨C, p, lip⟩ := Cheapness.lipschitz F
  refine ⟨2 * F.D * (1 + C) * ‖F.v‖, fun i n ξ X κ z y pos close near fine small one => ?_⟩
  have X0 : 0 ≤ X⁻¹ := le_trans (by positivity) fine
  obtain ⟨l, l1, e⟩ : ∃ l ≥ (1 : ℝ), F.M z = l • F.M (Z.phase z) :=
    ⟨exp (F.a * Z.pos z / 2), one_le_exp (by have := pos.trans close.2.1.le; positivity), by
      rw [← Matrix.one_mul (F.M (Z.phase z)), ← Matrix.smul_mul, ← F.M_real, ← map_mul, Z.real_mul_phase]⟩
  have k (j) : |F.dir y j - l * (Pi.single i 1 : Fin F.D → ℝ) j| ≤ l * κ / 2 := by
    rw [← F.basis, Coef.dir, mulVec, mulVec, ← smul_eq_mul l, ← smul_dotProduct, ← sub_dotProduct]
    refine (Basics.abs_dot_le (a := l * ((1 + C) * X⁻¹)) (fun k => ?_) (norm_le_pi_norm F.v)).trans (by nlinarith)
    have a := (near j k).1.trans (fine.trans (le_mul_of_one_le_left X0 l1))
    have b := (lip 0 (Z.phase z) (Z.phase (F.pt i)) (by simp) (by simp) j k).1
    grw [close.1] at b
    rw [show Z.phase (F.pt i) = F.pt i by simpa [F.pos_pt] using Z.real_mul_phase (F.pt i), mul_zero, exp_zero, mul_one] at b
    simp only [e, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_le] at a b ⊢
    constructor <;> nlinarith
  have a := (abs_le.1 (k i)).1
  rw [Pi.single_eq_same] at a
  have h : l / 2 ≤ F.dir y i := by nlinarith
  have κ0 : 0 ≤ κ := le_trans (by positivity) small
  exact ⟨by linarith, fun j n => le_trans (by simpa [n] using k j) (by nlinarith : l * κ / 2 ≤ _)⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {P : Plane L Z} (S : Scene P) {n : ℕ}

def marks (M : Model S.G (Box S.D n)) (b t : ℕ) (z : Z) : L.SubspaceFlag := mark M b t fun ω => ↑(S.form z ⬝ᵥ ω.vec)

omit [Linear Z] in
theorem off {ι : Type} [Finite ι] {X : L.Sub ι} (h : On S.G.sites X) : On P.sitesᶜ X := On.mono h S.disjoint.subset_compl_right

theorem constW_marks (M : Model S.G (Box S.D n)) (b t z) : (marks S M b t z).In P.ConstW :=
  in_truncation (In.smul (fun s => ⟨M.const_lead _ _ s, off S (M.on_lead _ _ s)⟩) isLat_constW _) isLat_constW _

def coherence (c : Comb) (t : ℕ) [NeZero n] (M : Model S.G (Box S.D n)) : ℝ := (fine c n (cellIn_round S n (constW_marks S M c.b t))).var

theorem d2_fine_marks [NeZero n] (M : Model S.G (Box S.D n)) {c : Comb} (t) {τ : Aut L} (a : P.Const (Aut.graph τ)) (o : On P.sitesᶜ (Aut.graph τ)) (l : c.b ≤ n)
    (z) : d2 ((fine c n (cellIn_round S n fun z => constW_aut a o (constW_marks S M c.b t z))).m z) (τ • marks S M c.b t (S.round n z)) ≤ toleranceBound n := by
  refine le_trans ?_ (d2_fine c n (cellIn_round S n fun z => constW_aut a o (constW_marks S M c.b t z)) l z)
  rw [clip_aut_smul, marks, clip_mark_eq_self]

structure Step (K : ℕ) (c : Comb) (n' n t U : ℕ) (d : ℝ) : Prop where
  bounded : c.Bounded n'
  large : K ≤ n'
  two_le : 2 * n' ≤ n
  short : 4 * U ≤ n'
  le : 2 ^ t * (n : ℝ) ^ K ≤ 2 ^ U
  mem : d ∈ Icc (0 : ℝ) n
  sweep : ∃ A, (∀ N, IsRangeCovering A n' N) ∧ FewDeviatingPrimes P.toLocal S.f (.lead (2 ^ U)) (4 * d + exp (-U)) A n K

namespace Step
variable {S} {K n' t U : ℕ} {c : Comb} {d : ℝ} (h : Step S K c n' n t U d)
include h
omit [Linear Z]

theorem level_le : n' ≤ n := by linarith [h.two_le]

theorem b_le : c.b ≤ n' := by have := h.bounded.b; norm_cast at this; omega

theorem bounded' : c.Bounded n := h.bounded.mono (mod_cast h.level_le)

theorem one_le : (1 : ℝ) ≤ n := by linarith [h.bounded'.large]

theorem sizes (l : 400 * (S.D + 1) ≤ K) : Sizes S.D n' n t U (n ^ 4) := by
  have k := l.trans (h.large.trans h.level_le)
  refine ⟨h.two_le, h.short, ?_, le_trans (by rw [← pow_mul]; gcongr; exacts [h.one_le, by omega]) h.le⟩
  norm_cast
  calc _ ≤ 100 * (S.D + 1) * (n + n) ^ 2 := by gcongr; omega
    _ = 400 * (S.D + 1) * n ^ 2 := by ring
    _ ≤ n ^ 2 * n ^ 2 := by gcongr; exact k.trans (Nat.le_self_pow two_ne_zero n)
    _ = _ := by ring

theorem pos_le {C k : ℕ} {x : ℝ} (l : C * S.a * k ≤ K) (m : x ≤ k * log n) : C * S.a * x ≤ n' := by
  have := h.one_le
  have a := log_le_log (by positivity) ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans h.le)
  rw [log_pow, log_pow] at a
  grw [m, ← mul_assoc, show (C * S.a * k : ℝ) ≤ K from mod_cast l, a, log_le_self two_pos.le]
  exact_mod_cast by linarith [h.short]
end Step

theorem eventually_crosses (k : ℕ) : ∀ᶠ K in atTop, ∀ {c n' n t U d}, Step S K c n' n t U d → ∀ {z θ i j}, n' ≤ i → i ≤ j → |Z.pos z| ≤ k * log n →
    |Z.pos (z * θ)| ≤ k * log n → S.Near i (S.round j (z * θ)) (z * θ) ∧ Crosses i (S.form (S.round j z)) (S.dir (S.round j (z * θ))) (S.f θ) := by
  obtain ⟨C, cross⟩ := S.exists_crosses
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (C * S.a * k), eventually_ge_atTop (1 * S.a * k)] with K k₁ k₂ k₃ c n' n t U d h z θ i j a b p q
  have near {z : Z} (p : |Z.pos z| ≤ k * log n) : S.Near i (S.round j z) z :=
    near_mono ((S.isRounding j).near (by simpa using (h.pos_le k₃ p).trans (Nat.cast_le.2 (a.trans b)))) b
  exact ⟨near q, cross i (k₁.trans (h.large.trans a)) ((h.pos_le k₂ p).trans (Nat.cast_le.2 a)) ((h.pos_le k₂ q).trans (Nat.cast_le.2 a)) (near p) (near q)⟩

theorem finite_le (x : ℝ) : {q : Nat.Primes | (q : ℝ) ≤ x}.Finite :=
  ((finite_Iic ⌊x⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset fun _ h => Nat.le_floor h

theorem exists_finset_sum_log_div_le {A : Set Nat.Primes} {u N : ℝ} (u1 : 1 ≤ u) (h : {q ∈ A | (q : ℝ) ≤ u ^ 8}.ncard ≤ N * (u ^ 8) ^ (1 / 4 : ℝ)) :
    ∃ E : Finset Nat.Primes, (∀ p ∈ A, log p ∈ Icc (4 * log u) (8 * log u) → p ∈ E) ∧ ∑ p ∈ E, log p / p ≤ 8 * N / u := by
  classical
  have k (p : Nat.Primes) : log p ∈ Icc (4 * log u) (8 * log u) ↔ u ^ 4 ≤ p ∧ p ≤ u ^ 8 := by
    have : (0 : ℝ) < p := Nat.cast_pos.2 p.2.pos
    rw [← log_le_log_iff (x := u ^ 4) (by positivity) this, ← log_le_log_iff (y := u ^ 8) this (by positivity)]; simp
  have f : {q ∈ A | (q : ℝ) ≤ u ^ 8}.Finite := (finite_le _).subset fun _ k => k.2
  refine ⟨{p ∈ f.toFinset | log p ∈ Icc (4 * log u) (8 * log u)}, fun p l m => Finset.mem_filter.2 ⟨f.mem_toFinset.2 ⟨l, ((k p).1 m).2⟩, m⟩,
    (Finset.sum_le_card_nsmul _ _ (8 * u / u ^ 4) fun p m => ?_).trans ?_⟩
  · have m := (Finset.mem_filter.1 m).2
    exact div_le_div₀ (by positivity) (by linarith [m.2, log_le_self (zero_le_one.trans u1)]) (by positivity) ((k p).1 m).1
  rw [ncard_eq_toFinset_card _ f, show (u ^ 8) ^ (1 / 4 : ℝ) = u ^ 2 by rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num] at h
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Finset.card_filter_le ..)).trans h) (by positivity)).trans_eq (by field_simp)

end FiniteCoverTheory.Generic.Descent
