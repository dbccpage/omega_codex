import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.QuasiPeriods
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.QuasiPeriodicZeros

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

def FlatForm (s : Fin 4 → ℂ → ℂ) (P η : Fin 2 → ℂ) (i : Fin 4) (x : Fin 2 → ℂ) : ℂ :=
  exp (-(1 / 2) * ((x 0 * η 0 + x 1 * η 1) * (x 0 * P 0 + x 1 * P 1))) * s i (x 0 * P 0 + x 1 * P 1)
def AddL (σ : ℂ →+* ℂ) {A : Type} [AddCommGroup A] (s : Fin 4 → A → ℂ) : Prop :=
  ∀ i j, ∃ c : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℂ, (∀ p, σ (c p) = c p) ∧
    ∀ z w, s i (z + w) * s j (z - w) = ∑ p, c p * (s p.1 z * s p.2.1 z * (s p.2.2.1 w * s p.2.2.2 w))

theorem AddL.flat {σ} (a : AddL σ s) : AddL σ (FlatForm s P η) := fun i j => by
  obtain ⟨c, hc, e⟩ := a i j
  refine ⟨c, hc, fun x y => ?_⟩
  simp only [FlatForm, Pi.add_apply, Pi.sub_apply]
  set z := x 0 * P 0 + x 1 * P 1
  set w := y 0 * P 0 + y 1 * P 1
  set u := x 0 * η 0 + x 1 * η 1
  set v := y 0 * η 0 + y 1 * η 1
  rw [show (x 0 + y 0) * P 0 + (x 1 + y 1) * P 1 = z + w by simp only [z, w]; ring,
    show (x 0 - y 0) * P 0 + (x 1 - y 1) * P 1 = z - w by simp only [z, w]; ring,
    show (x 0 + y 0) * η 0 + (x 1 + y 1) * η 1 = u + v by simp only [u, v]; ring,
    show (x 0 - y 0) * η 0 + (x 1 - y 1) * η 1 = u - v by simp only [u, v]; ring, mul_mul_mul_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : exp (-(1 / 2) * ((u + v) * (z + w))) * exp (-(1 / 2) * ((u - v) * (z - w))) =
      exp (-(1 / 2) * (u * z)) ^ 2 * exp (-(1 / 2) * (v * w)) ^ 2 := by
    simp only [pow_two, ← exp_add]; congr 1; ring
  rw [this]; ring

section
variable {σ : ℂ →+* ℂ} {A : Type} [AddCommGroup A] {Y : Fin 4 → A → ℂ}
def FlatFormRelation (σ : ℂ →+* ℂ) (Y : Fin 4 → A → ℂ) (c : ℂ) (x u : A) : Prop := ∀ i, σ (Y i x) = c * Y i u

theorem AddL.two (a : AddL σ Y) {c c' x u y v} (r : FlatFormRelation σ Y c x u) (r' : FlatFormRelation σ Y c' y v) (i j) :
    σ (Y i (x + y)) * σ (Y j (x - y)) = c ^ 2 * c' ^ 2 * (Y i (u + v) * Y j (u - v)) := by
  obtain ⟨k, hk, e⟩ := a i j
  rw [← map_mul, e, e, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, hk, r _, r' _]; ring

theorem FlatFormRelation.ne (nz : ∀ x, ∃ i, Y i x ≠ 0) {c x u} (r : FlatFormRelation σ Y c x u) : c ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi⟩ := nz x
  simpa [hi] using r i

def AddL.grp (a : AddL σ Y) (nz : ∀ x, ∃ i, Y i x ≠ 0) (z : FlatFormRelation σ Y 1 0 0) : AddSubgroup (A × A) :=
  AddSubgroup.ofSub {p | ∃ c, FlatFormRelation σ Y c p.1 p.2} ⟨0, 1, z⟩ fun x ⟨c, r⟩ y ⟨c', r'⟩ => by
    obtain ⟨i, hi⟩ := nz (x.1 + y.1)
    have : σ (Y i (x.1 + y.1)) ≠ 0 := by simpa using hi
    refine ⟨c ^ 2 * c' ^ 2 * Y i (x.2 + y.2) / σ (Y i (x.1 + y.1)), fun j => ?_⟩
    have e := a.two r r' i j
    simp only [← sub_eq_add_neg, Prod.fst_sub, Prod.snd_sub]
    field_simp; linear_combination e

theorem AddL.pow (a : AddL σ Y) (nz : ∀ x, ∃ i, Y i x ≠ 0) (z : FlatFormRelation σ Y 1 0 0) {c x u} (r : FlatFormRelation σ Y c x u) (k : ℕ) :
    FlatFormRelation σ Y (c ^ k ^ 2) (k • x) (k • u) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using z
  | one => simpa using r
  | more k h0 h1 =>
    intro i
    obtain ⟨j, hj⟩ := nz (k • u)
    have e := a.two h1 r i j
    rw [← succ_nsmul, ← succ_nsmul, succ_nsmul x k, succ_nsmul u k, add_sub_cancel_right, add_sub_cancel_right, h0 j] at e
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (k ^ 2) (r.ne nz)) hj) ?_
    rw [e]; ring
end

namespace IsSig
variable (h : IsSig t s P η)
include h

theorem lflip0 {ω e : ℂ} {δ : Fin 4 → ℂ} (q : ∀ i, IsQuasiPeriod (s i) ω e (δ i)) (sq : ∀ i, δ i ^ 2 = 1) (r : δ 0 * δ 1 = δ 2 * δ 3)
    (n : s 0 (ω / 2) ≠ 0) (e12 : δ 1 = δ 2) (z) : ∃ w c, c ≠ 0 ∧ s 1 w = c * s 1 z ∧ s 2 w = c * s 2 z ∧ s 3 w = -c * s 3 z := by
  have v : ∀ i, s i (ω / 2) = δ i * s i (-(ω / 2)) := fun i => by
    have := q i (-(ω / 2)); rw [show -(ω / 2) + ω = ω / 2 by ring] at this; simpa using this
  have d0 : δ 0 = -1 := mul_right_cancel₀ n (by have := v 0; rw [h.odd] at this; linear_combination this)
  have d3 : δ 3 = -1 := by rw [d0, e12] at r; linear_combination -δ 2 * r - (δ 3 + 1) * sq 2
  have d1 : δ 1 = 1 := by
    rcases sq_eq_one_iff.1 (sq 1) with d | d
    · exact d
    have a := v 1; have b := v 2
    rw [show s 1 (-(ω / 2)) = s 1 (ω / 2) from h.even 0 _, d] at a
    rw [show s 2 (-(ω / 2)) = s 2 (ω / 2) from h.even 1 _, ← e12, d] at b
    refine absurd (pow_eq_zero_iff two_ne_zero |>.1 ?_) n
    linear_combination s 1 (ω / 2) / 2 * a - s 2 (ω / 2) / 2 * b - h.sigma_one_sq_sub_sigma_two_sq (ω / 2)
  refine ⟨z + ω, exp (e * (z + ω / 2)), exp_ne_zero _, ?_, ?_, ?_⟩ <;> simp [q _ z, d1, ← e12, d3]

theorem lflip (z) : ∃ w c, c ≠ 0 ∧ s 1 w = c * s 1 z ∧ s 2 w = c * s 2 z ∧ s 3 w = -c * s 3 z := by
  have n : ∀ a b : ℝ, (a = 1 / 2 ∨ b = 1 / 2) → s 0 (a * P 0 + b * P 1) ≠ 0 := fun a b o e => by
    obtain ⟨m, n, rfl, rfl⟩ := h.zeroR e
    rcases o with o | o
    · have : 2 * m = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
      omega
    · have : 2 * n = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
      omega
  by_cases a : h.ε 1 0 = h.ε 2 0
  · exact h.lflip0 (fun i => h.isQuasiPeriod_coordinate i 0) (fun i => h.ε_sq i 0) (h.ε_rel 0)
      (by convert n (1 / 2) 0 (.inl rfl) using 2; push_cast; ring) a z
  by_cases b : h.ε 1 1 = h.ε 2 1
  · exact h.lflip0 (fun i => h.isQuasiPeriod_coordinate i 1) (fun i => h.ε_sq i 1) (h.ε_rel 1)
      (by convert n 0 (1 / 2) (.inr rfl) using 2; push_cast; ring) b z
  have a' := (sq_eq_sq_iff_eq_or_eq_neg.1 ((h.ε_sq 1 0).trans (h.ε_sq 2 0).symm)).resolve_left a
  have b' := (sq_eq_sq_iff_eq_or_eq_neg.1 ((h.ε_sq 1 1).trans (h.ε_sq 2 1).symm)).resolve_left b
  refine h.lflip0 (fun i => h.sigma_quasiPeriod_int i 1 1) (fun i => by simp [mul_pow, h.ε_sq]) ?_
    (by convert n (1 / 2) (1 / 2) (.inr rfl) using 2; push_cast; ring) (by simp [a', b']) z
  simp only [zpow_one, mul_one]
  linear_combination (h.ε 0 1 * h.ε 1 1) * h.ε_rel 0 + (h.ε 2 0 * h.ε 3 0) * h.ε_rel 1

theorem lsurj (v : Fin 4 → ℂ) (a : v 1 ^ 2 - v 2 ^ 2 = v 0 ^ 2) (b : v 1 ^ 2 - v 3 ^ 2 = t * v 0 ^ 2) :
    ∃ z c, ∀ i, v i = c * s i z := by
  have fin : ∀ z c, v 1 = c * s 1 z → v 2 = c * s 2 z → v 3 = c * s 3 z → ∃ z c, ∀ i, v i = c * s i z := fun z c e1 e2 e3 => by
    have : v 0 ^ 2 = (c * s 0 z) ^ 2 := by rw [← a, e1, e2]; linear_combination c ^ 2 * h.sigma_one_sq_sub_sigma_two_sq z
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e
    · exact ⟨z, c, fun i => by fin_cases i <;> assumption⟩
    · refine ⟨-z, c, Fin.cases (by rw [h.odd, e]; ring) fun i => ?_⟩
      rw [h.even]; fin_cases i <;> assumption
  obtain ⟨z, hz⟩ := h.ex_zero ![0, v 2, -v 1, 0]
  simp [Fin.sum_univ_four] at hz
  obtain ⟨c, e1, e2⟩ : ∃ c, v 1 = c * s 1 z ∧ v 2 = c * s 2 z := by
    by_cases e : s 1 z = 0
    · have : s 2 z ≠ 0 := fun e' => h.sigma_one_ne_zero_of_sigma_zero_eq_zero z (by simpa [e, e'] using (h.sigma_one_sq_sub_sigma_two_sq z).symm) e
      exact ⟨v 2 / s 2 z, by field_simp; linear_combination -hz, by field_simp⟩
    · exact ⟨v 1 / s 1 z, by field_simp, by field_simp; linear_combination hz⟩
  have : v 3 ^ 2 = (c * s 3 z) ^ 2 := by
    rw [e1, e2] at a; rw [e1] at b
    linear_combination -b + t * a + c ^ 2 * h.sigma_one_sq_sub_sigma_three_sq z - t * c ^ 2 * h.sigma_one_sq_sub_sigma_two_sq z
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e
  · exact fin z c e1 e2 e
  · obtain ⟨w, k, k0, f1, f2, f3⟩ := h.lflip z
    exact fin w (c / k) (by rw [e1, f1]; field_simp) (by rw [e2, f2]; field_simp) (by rw [e, f3]; field_simp)

theorem sub_apply_eq_zero_of_proportional {σ} (a : AddL σ s) {z w c} (e : ∀ i, s i z = c * s i w) : s 0 (z - w) = 0 := by
  obtain ⟨i, hi⟩ := h.exists_sigma_ne_zero (z + w)
  obtain ⟨k, -, f⟩ := a i 0
  have g := f w w
  rw [sub_self, h.sigma_zero_apply_zero, mul_zero] at g
  refine (mul_eq_zero.1 ?_).resolve_left hi
  rw [f, ← mul_zero (c ^ 2), g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [e, e]; ring

theorem exists_kleinForm_ne_zero (x) : ∃ i, FlatForm s P η i x ≠ 0 := (h.exists_sigma_ne_zero _).imp fun _ e => mul_ne_zero (exp_ne_zero _) e
theorem kleinForm_add_two_period (i x) (m : Fin 2 → ℤ) :
    FlatForm s P η i (x + 2 • zc m) = exp (2 * Real.pi * I * (x 1 * m 0 - x 0 * m 1)) * FlatForm s P η i x := by
  have := h.per2 i (2 * m 0) (2 * m 1) (by simp) (by simp) (x 0 * P 0 + x 1 * P 1)
  have k : ∀ j, (x + 2 • zc m) j = x j + 2 * m j := fun j => by simp [zc]
  simp only [FlatForm, k]
  push_cast at this
  rw [show (x 0 + 2 * m 0) * P 0 + (x 1 + 2 * m 1) * P 1 = x 0 * P 0 + x 1 * P 1 + (2 * m 0 * P 0 + 2 * m 1 * P 1) by ring, this,
    one_mul, ← mul_assoc (exp _), ← mul_assoc (exp _), ← exp_add, ← exp_add]
  congr 2
  linear_combination (x 1 * m 0 - x 0 * m 1) * h.leg

theorem exists_galois_matrix_torsion {σ} (a : AddL σ s) (ht : σ t = t) (N : ℕ) (hN : N ≠ 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, ∀ m, FlatFormRelation σ (FlatForm s P η) 1 (rq N m) (rq N (U *ᵥ m)) := by
  have z : FlatFormRelation σ (FlatForm s P η) 1 0 0 := Fin.cases (by simp [FlatForm, h.sigma_zero_apply_zero]) fun i => by simp [FlatForm, h.one.2]
  have b : AddL σ (FlatForm s P η) := a.flat
  let G := b.grp h.exists_kleinForm_ne_zero z
  set M := 4 * N ^ 2 with hM
  have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have M0 : (M : ℂ) ≠ 0 := by simp [hM, hN]
  have ex : ∀ k : Fin 2, ∃ u : Fin 2 → ℤ, (rq M (Pi.single k 1), rq M u) ∈ G := fun k => by
    obtain ⟨w, c, e⟩ := h.lsurj (fun i => σ (s i (rq M (Pi.single k 1) 0 * P 0 + rq M (Pi.single k 1) 1 * P 1)))
      (by simpa using congrArg σ (h.sigma_one_sq_sub_sigma_two_sq _)) (by simpa [ht] using congrArg σ (h.sigma_one_sq_sub_sigma_three_sq _))
    obtain ⟨x, y, rfl⟩ := h.periods_span_real w
    have m1 : (rq M (Pi.single k 1), ![(x : ℂ), y]) ∈ G := ⟨_ * c / _, fun i => by
      simp only [FlatForm, map_mul, e, cons_val_zero, cons_val_one]
      rw [← mul_assoc, ← mul_assoc (_ * c / _), div_mul_cancel₀ _ (exp_ne_zero _)]⟩
    obtain ⟨c', r⟩ := G.nsmul_mem m1 M
    have r0 := r 0
    have l : FlatForm s P η 0 (M • rq M (Pi.single k 1)) = 0 := by
      have := h.isQuasiPeriod_coordinate 0 k 0
      rw [h.sigma_zero_apply_zero, zero_add, mul_zero] at this
      fin_cases k <;> simpa [FlatForm, rq, M0] using this
    simp only [Prod.smul_fst, Prod.smul_snd, l, map_zero] at r0
    obtain ⟨m, n, e1, e2⟩ := h.zeroR (a := M * x) (b := M * y) (by simpa [FlatForm, r.ne h.exists_kleinForm_ne_zero, mul_assoc] using r0)
    refine ⟨![m, n], ?_⟩
    convert m1 using 2
    have e1' : (m : ℂ) = M * x := by exact_mod_cast e1.symm
    have e2' : (n : ℂ) = M * y := by exact_mod_cast e2.symm
    ext i; fin_cases i <;> simp [rq, e1', e2', M0]
  choose u hu using ex
  refine ⟨(Matrix.of u)ᵀ, fun m => ?_⟩
  generalize hm' : (Matrix.of u)ᵀ *ᵥ m = m'
  obtain ⟨c, r⟩ : (rq M m, rq M m') ∈ G := by
    convert G.add_mem (G.zsmul_mem (hu 0) (m 0)) (G.zsmul_mem (hu 1) (m 1)) using 1
    subst hm'
    ext i <;> fin_cases i <;> simp [rq, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have p0 : ∀ m i, FlatForm s P η i ((2 * M) • rq M m) = FlatForm s P η i 0 := fun m i => by
    rw [show (2 * M) • rq M m = 0 + 2 • zc m by ext i; simp [rq, zc]; field_simp, h.kleinForm_add_two_period]; simp
  have p1 : ∀ m i, FlatForm s P η i ((2 * M + 1) • rq M m) = FlatForm s P η i (rq M m) := fun m i => by
    rw [show (2 * M + 1) • rq M m = rq M m + 2 • zc m by ext i; simp [rq, zc]; field_simp; ring, h.kleinForm_add_two_period,
      show rq M m 1 * m 0 - rq M m 0 * m 1 = 0 by simp [rq]; ring]; simp
  have c0 : c ^ (2 * M) ^ 2 = 1 := by
    have := b.pow h.exists_kleinForm_ne_zero z r (2 * M) 1
    rw [p0, p0] at this
    simpa [FlatForm, h.sigma_one_apply_zero] using this.symm
  have c1 : c ^ (4 * M) = 1 := by
    obtain ⟨i, hi⟩ := h.exists_kleinForm_ne_zero (rq M m')
    have := b.pow h.exists_kleinForm_ne_zero z r (2 * M + 1) i
    rw [p1, p1, r i, show (2 * M + 1) ^ 2 = (2 * M) ^ 2 + 4 * M + 1 by ring, pow_succ, pow_add, c0, one_mul, mul_assoc] at this
    exact (mul_right_cancel₀ (mul_ne_zero (r.ne h.exists_kleinForm_ne_zero) hi) (by rw [one_mul]; exact this)).symm
  have := b.pow h.exists_kleinForm_ne_zero z r (4 * N)
  have k : ∀ m : Fin 2 → ℤ, (4 * N) • rq M m = rq N m := fun m => by ext i; simp [rq, hM]; field_simp
  rwa [k, k, show (4 * N) ^ 2 = 4 * M by rw [hM]; ring, c1] at this

theorem exists_galois_matrix_weil_pairing {σ} (a : AddL σ s) (ht : σ t = t) (N : ℕ) (hN : N ≠ 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, (∀ m i, σ (FlatForm s P η i (rq N m)) = FlatForm s P η i (rq N (U *ᵥ m))) ∧ ∀ m m' : Fin 2 → ℤ,
      σ (exp (2 * Real.pi * I * (rq N m 1 * m' 0 - rq N m 0 * m' 1))) =
        exp (2 * Real.pi * I * (rq N (U *ᵥ m) 1 * (U *ᵥ m') 0 - rq N (U *ᵥ m) 0 * (U *ᵥ m') 1)) := by
  obtain ⟨U, e⟩ := h.exists_galois_matrix_torsion a ht N hN
  simp only [FlatFormRelation, one_mul] at e
  refine ⟨U, e, fun m m' => ?_⟩
  have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have k : ∀ m m' : Fin 2 → ℤ, rq N (m + (2 * N) • m') = rq N m + 2 • zc m' := fun m m' => by
    ext i; simp [rq, zc]; field_simp
  obtain ⟨i, hi⟩ := h.exists_kleinForm_ne_zero (rq N (U *ᵥ m))
  have := e (m + (2 * N) • m') i
  rw [mulVec_add, mulVec_smul, k, k, h.kleinForm_add_two_period, h.kleinForm_add_two_period, map_mul, e] at this
  exact mul_right_cancel₀ hi this
end IsSig

end MumfordTateTateForms.LG
