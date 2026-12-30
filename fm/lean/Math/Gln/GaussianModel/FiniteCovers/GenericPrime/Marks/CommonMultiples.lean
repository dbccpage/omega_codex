import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.WordsUpToCarry

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open Entropy Cost Real
open scoped ComplexConjugate
variable {Ω : Type} [Fintype Ω] {a N N' q : ℕ} {g : GaussianInt} {b δ K : ℝ}

def corner (a : ℕ) (x : ℝ) : Arr a := Pi.single (Fin.last a, Fin.last a) (x : ℂ)

@[simp] theorem sigma_corner (x) : sigma (corner a x) = x := by simp [sigma_eq_re, corner]

theorem mul_conj_eq (n : g.norm = q) : (g : ℂ) * conj (g : ℂ) = q := by
  rw [Complex.mul_conj, ← GaussianInt.intCast_complex_norm, n]; simp

theorem norm_sq_eq (n : g.norm = q) : ‖(g : ℂ)‖ ^ 2 = q := by
  rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, n]; simp

theorem one_le_norm (n : g.norm = q) (p : 0 < q) : 1 ≤ ‖(g : ℂ)‖ :=
  (one_le_sq_iff₀ (norm_nonneg _)).1 (by rw [norm_sq_eq n]; exact_mod_cast p)

theorem norm_monom_le_pow (n : g.norm = q) (p : 0 < q) : ‖(monom g : Arr a)‖ ≤ (q : ℝ) ^ a := by
  simpa only [pow_mul, norm_sq_eq n] using norm_monom_le (a := a) le_rfl (one_le_norm n p)

theorem monom_mul_corner (n : g.norm = q) (p : 0 < q) (m : ℤ) : monom g * corner a (m / (q : ℝ) ^ a) ∈ lattice a := by
  refine mem_lattice_iff.2 fun k => ?_
  obtain rfl | ne := eq_or_ne k (Fin.last a, Fin.last a)
  · have : (q : ℂ) ≠ 0 := by simpa using p.ne'
    exact ⟨m, by simp [corner, monom, ← mul_pow, mul_conj_eq n]; field_simp⟩
  · exact ⟨0, by simp [corner, ne]⟩

theorem exists_cofactor (n : g.norm = q) (p : 0 < q) : ∃ m ∈ lattice a, ‖m‖ ≤ (q : ℝ) ^ a ∧ ∀ ω, m * (monom g * ω) = (q : ℝ) ^ a • ω := by
  refine ⟨fun k => monom g (k.1.rev, k.2.rev), mem_lattice_iff.2 fun k => mem_lattice_iff.1 (monom_mem g) _,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (norm_le_pi_norm _ _).trans (norm_monom_le_pow n p), fun ω => funext fun k => ?_⟩
  have e (z : ℂ) (i : Fin (a + 1)) : z ^ i.rev.1 * z ^ i.1 = z ^ a := by rw [← pow_add, Fin.val_rev]; congr 1; omega
  simp only [Pi.mul_apply, Pi.smul_apply, monom]
  rw [← mul_assoc, mul_mul_mul_comm, e, e, ← mul_pow, mul_conj_eq n]; simp

theorem gap_link (n : g.norm = q) (p : 0 < q) (pN : 0 < N) (pN' : 0 < N') (one : 1 ≤ K) (l : N' * (q : ℝ) ^ a ≤ K * N)
    (l' : N ≤ K * (N' * (q : ℝ) ^ a)) (small : (q : ℝ) ^ a * δ ≤ (N : ℝ)⁻¹) {y y' : Ω → ℝ} {X V : Ω → Arr a}
    (keeps : ent (fun s => word N (y' s - y s)) ≤ b) (tight : Tight b δ fun s => X s - V s - corner a (⌊(q : ℝ) ^ a * y s⌋ / (q : ℝ) ^ a)) :
    gap (fun s => (word N (y' s - sigma (X s)), words N (monom g * X s)))
      (fun s => (word N' ((q : ℝ) ^ a * y s), word N (sigma (V s)), words N (monom g * V s))) ≤ 4 * b + 5 * carryEntropy a (K * (8 * (a + 1) ^ 2)) := by
  obtain ⟨m, mem, le, cancel⟩ := exists_cofactor (a := a) n p
  have cor := monom_mul_corner (a := a) n p
  have nm := norm_monom_le_pow (a := a) n p
  have times {δ x} (h : Close δ x) := h.mul (q ^ a)
  have Q1 : (1 : ℝ) ≤ q ^ a := one_le_pow₀ (by exact_mod_cast p)
  have A1 : (1 : ℝ) ≤ (a + 1) ^ 2 := one_le_pow₀ (by simp)
  push_cast at times
  generalize (q : ℝ) ^ a = Q at *
  have Qp : 0 < Q := by linarith
  have up : 0 < (N : ℝ)⁻¹ := by positivity
  have sm : δ ≤ (N : ℝ)⁻¹ := by nlinarith
  have KA : K ≤ K * (a + 1) ^ 2 ∧ (a + 1) ^ 2 ≤ K * (a + 1) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have Bp : 0 ≤ K * (8 * (a + 1) ^ 2) := by positivity
  have fin {x} (h : x ≤ K * (8 * (a + 1) ^ 2)) : x * (N : ℝ)⁻¹ ≤ K * (8 * (a + 1) ^ 2) / N := mul_le_mul_of_nonneg_right h up.le
  let low (s) := Int.fract (Q * y s) / Q
  have base {α : Type} (k : Ω → α) : Near k (b + b) fun s s' => IsCloseArray (2 * (N : ℝ)⁻¹) (monom g * (X s - X s' - (V s - V s'))) ∧
      Close (3 * (a + 1) ^ 2 * (N : ℝ)⁻¹) (y' s - sigma (X s) - (y' s' - sigma (X s')) + (sigma (V s) - sigma (V s')) - (low s - low s')) := by
    refine ((near_ent k keeps).and (tight.near k)).impl fun s s' ⟨e, c⟩ => ⟨?_, ?_⟩
    · exact ((c.mul (monom_mem g) nm).add (.of_mem (sub_mem (cor ⌊Q * y s⌋) (cor ⌊Q * y s'⌋)))).congr (by ring) (by linarith)
    · exact ((close_of_word pN e).add c.sigma.neg).congr (by simp only [map_sub, sigma_corner, low, Int.fract]; field_simp; ring) (by nlinarith)
  have lows {s s'} (e : word N' (Q * y s) = word N' (Q * y s')) : Close (K * (N : ℝ)⁻¹) (low s - low s') := .of_abs (by
    rw [← sub_div, abs_div, abs_of_pos Qp, div_le_iff₀ Qp]
    exact (abs_fract_sub_le pN' e).trans (by field_simp; linarith))
  refine (add_le_add (b := 0 + (b + b) + carryEntropy a _ + carryEntropy a _) (d := 0 + (b + b) + carryEntropy a _ + carryEntropy a _ + carryEntropy a _)
    ((near_words (near_word a ((Near.refl _).and (base _)) N (fun s => y' s - sigma (X s)) Bp ?_) N (fun s => monom g * X s) Bp ?_).given_le
      fun _ _ h => Prod.ext h.1.2 h.2)
    ((near_word a (near_word a (near_words ((Near.refl _).and (base _)) N (fun s => monom g * V s) Bp ?_) N' (fun s => Q * y s) Bp ?_) N
      (fun s => sigma (V s)) Bp ?_).given_le fun _ _ h => Prod.ext h.1.2 (Prod.ext h.2 h.1.1.2))).trans (by linarith)
  all_goals simp only [Prod.mk.injEq]
  · rintro s s' ⟨⟨e, e', -⟩, -, c⟩
    exact ((c.add (close_of_word pN e').neg).add (lows e)).congr (by ring) (le_of_eq_of_le (by ring) (fin (x := 3 * (a + 1) ^ 2 + 1 + K) (by linarith)))
  · rintro s s' ⟨⟨⟨-, -, e⟩, c, -⟩, -⟩
    exact (c.add (close_of_words pN e)).congr (by ring) (le_of_eq_of_le (by ring) (fin (x := 4) (by linarith)))
  · rintro s s' ⟨⟨-, e⟩, c, -⟩
    exact (c.neg.add (close_of_words pN e)).congr (by ring) (le_of_eq_of_le (by ring) (fin (x := 4) (by linarith)))
  · rintro s s' ⟨⟨⟨e, -⟩, -, c⟩, e'⟩
    have v := ((close_of_words pN e').mul mem le).sigma
    rw [← mul_sub, cancel] at v
    refine (((times (c.neg.add (close_of_word pN e))).add v).add (.int (⌊Q * y s⌋ - ⌊Q * y s'⌋))).congr
      (by simp only [map_smul, map_sub, smul_eq_mul, low, Int.fract]; push_cast; field_simp; ring) ?_
    calc _ = Q / N * (5 * (a + 1) ^ 2 + 1) := by ring
      _ ≤ K / N' * (8 * (a + 1) ^ 2) := mul_le_mul (by field_simp; linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  · rintro s s' ⟨⟨⟨⟨e, -⟩, -, c⟩, -⟩, e'⟩
    exact ((c.add (close_of_word pN e).neg).add (lows e')).congr (by ring) (le_of_eq_of_le (by ring) (fin (x := 3 * (a + 1) ^ 2 + 1 + K) (by linarith)))

end FiniteCoverTheory.Generic.Marks
