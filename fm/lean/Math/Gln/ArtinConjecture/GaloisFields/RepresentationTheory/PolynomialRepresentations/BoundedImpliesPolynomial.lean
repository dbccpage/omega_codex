import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
set_option autoImplicit false
open Polynomial Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.z6pol

variable {N : ℕ}

def ev (A : Matrix (Fin N) (Fin N) ℂ) : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ :=
  MvPolynomial.eval fun p => A p.1 p.2

def genericMatrix₃ (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

theorem gX_map_ev (A : Matrix (Fin N) (Fin N) ℂ) : (genericMatrix₃ N).map (ev A) = A := by
  ext i j; simp [genericMatrix₃, ev]

theorem ev_det (A : Matrix (Fin N) (Fin N) ℂ) : ev A (genericMatrix₃ N).det = A.det := by
  rw [RingHom.map_det]; exact congrArg Matrix.det (gX_map_ev A)

def shiftP (Q : MvPolynomial (Fin N × Fin N) ℂ) : (MvPolynomial (Fin N × Fin N) ℂ)[X] :=
  MvPolynomial.aeval (fun p : Fin N × Fin N =>
    Polynomial.C (MvPolynomial.X p) + if p.1 = p.2 then Polynomial.X else 0) Q

theorem eval_shiftP (Q : MvPolynomial (Fin N × Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (t : ℂ) :
    ((shiftP Q).map (ev A)).eval t = ev (A + Matrix.scalar (Fin N) t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [shiftP, ev]
  | add p q hp hq => simp only [shiftP, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [shiftP, map_mul, MvPolynomial.aeval_X, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    congr 1
    by_cases h : i.1 = i.2
    · simp [ev, h, Matrix.scalar_apply, Matrix.diagonal_apply]
    · simp [ev, h, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem shiftP_zero (Q : MvPolynomial (Fin N × Fin N) ℂ) : (shiftP Q).coeff 0 = Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [shiftP]
  | add p q hp hq => simp only [shiftP, map_add, Polynomial.coeff_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [shiftP, map_mul, MvPolynomial.aeval_X, Polynomial.mul_coeff_zero] at hp ⊢
    rw [hp]
    by_cases h : i.1 = i.2 <;> simp [h]

theorem dvd_of_bound (p q : ℂ[X]) (hp : p ≠ 0) (k : ℕ)
    (h : ∀ t0 : ℂ, ∃ C : ℝ, ∀ t : ℂ, ‖t - t0‖ < 1 → p.eval t ≠ 0 → ‖q.eval t‖ ≤ C * ‖p.eval t‖ ^ k) :
    p ^ k ∣ q := by
  classical
  by_cases hq : q = 0
  · simp [hq]
  rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hp) hq, Multiset.le_iff_count]
  intro t0
  rw [Polynomial.roots_pow, Multiset.count_nsmul, count_roots, count_roots]
  by_contra hlt0
  have hlt := not_le.1 hlt0
  obtain ⟨u, hu, hu'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp t0
  obtain ⟨w, hw, hw'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq t0
  set e := rootMultiplicity t0 p
  set j := rootMultiplicity t0 q
  have hu0 : u.eval t0 ≠ 0 := fun h0 => hu' (dvd_iff_isRoot.2 h0)
  have hw0 : w.eval t0 ≠ 0 := fun h0 => hw' (dvd_iff_isRoot.2 h0)
  obtain ⟨C, hC⟩ := h t0
  have hpos : 0 < k * e - j := by omega
  let φ : ℂ → ℝ := fun t => ‖w.eval t‖ - C * ‖t - t0‖ ^ (k * e - j) * ‖u.eval t‖ ^ k
  have hφc : Continuous φ := by fun_prop
  have hφ0 : 0 < φ t0 := by
    simp only [φ, sub_self, norm_zero, zero_pow hpos.ne', mul_zero, zero_mul, sub_zero]
    exact norm_pos_iff.2 hw0
  have ev1 : ∀ᶠ t in 𝓝 t0, 0 < φ t := hφc.continuousAt.eventually (lt_mem_nhds hφ0)
  have ev2 : ∀ᶠ t in 𝓝 t0, u.eval t ≠ 0 :=
    (Polynomial.continuous u).continuousAt.eventually (isOpen_ne.mem_nhds hu0)
  have ev3 : ∀ᶠ t in 𝓝 t0, ‖t - t0‖ < 1 := by
    have : Continuous fun t : ℂ => ‖t - t0‖ := by fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
    (((ev1.and ev2).and ev3).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
      (f := 𝓝[≠] t0)
  have hs : 0 < ‖t - t0‖ := norm_pos_iff.2 (sub_ne_zero.2 h4)
  have hpt : p.eval t ≠ 0 := by
    rw [hu, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h4)) h2
  have := hC t h3 hpt
  rw [hu, hw, eval_mul, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_mul,
    norm_pow, norm_pow, mul_pow, ← pow_mul] at this
  have hke : ‖t - t0‖ ^ (e * k) = ‖t - t0‖ ^ j * ‖t - t0‖ ^ (k * e - j) := by
    rw [← pow_add]; congr 1; rw [mul_comm]; omega
  rw [hke] at this
  have hsj : 0 < ‖t - t0‖ ^ j := pow_pos hs j
  have : ‖w.eval t‖ ≤ C * ‖t - t0‖ ^ (k * e - j) * ‖u.eval t‖ ^ k := by
    refine le_of_mul_le_mul_left ?_ hsj
    calc ‖t - t0‖ ^ j * ‖w.eval t‖ ≤ C * (‖t - t0‖ ^ j * ‖t - t0‖ ^ (k * e - j) * ‖u.eval t‖ ^ k) := this
      _ = _ := by ring
  simp only [φ] at h1
  linarith

def genericCharpolyOfNeg (N : ℕ) : (MvPolynomial (Fin N × Fin N) ℂ)[X] := (-(genericMatrix₃ N)).charpoly

theorem cP_map_ev_eq_charpoly_neg (A : Matrix (Fin N) (Fin N) ℂ) : (genericCharpolyOfNeg N).map (ev A) = (-A).charpoly := by
  rw [genericCharpolyOfNeg, ← Matrix.charpoly_map]
  congr 1
  ext i j; simp [genericMatrix₃, ev]

theorem eval_charpoly_neg (A : Matrix (Fin N) (Fin N) ℂ) (t : ℂ) :
    (-A).charpoly.eval t = (A + Matrix.scalar (Fin N) t).det := by
  rw [Matrix.eval_charpoly, sub_neg_eq_add, add_comm]

theorem exists_eq_det_pow_mul_of_bound (Q : MvPolynomial (Fin N × Fin N) ℂ) (k : ℕ)
    (h : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (t0 : ℂ), ∃ C : ℝ, ∀ t : ℂ, ‖t - t0‖ < 1 →
      (A + Matrix.scalar (Fin N) t).det ≠ 0 →
      ‖ev (A + Matrix.scalar (Fin N) t) Q‖ ≤ C * ‖(A + Matrix.scalar (Fin N) t).det‖ ^ k) :
    ∃ R : MvPolynomial (Fin N × Fin N) ℂ, ∀ A : Matrix (Fin N) (Fin N) ℂ, ev A Q = A.det ^ k * ev A R := by
  have hmk : ((genericCharpolyOfNeg N) ^ k).Monic := (Matrix.charpoly_monic _).pow k
  have hdvd : ∀ A : Matrix (Fin N) (Fin N) ℂ, ((-A).charpoly) ^ k ∣ (shiftP Q).map (ev A) := fun A =>
    dvd_of_bound _ _ (Matrix.charpoly_monic _).ne_zero k fun t0 => by
      obtain ⟨C, hC⟩ := h A t0
      refine ⟨C, fun t ht hp => ?_⟩
      rw [eval_charpoly_neg] at hp ⊢
      rw [eval_shiftP]
      exact hC t ht hp
  have hr : shiftP Q %ₘ (genericCharpolyOfNeg N) ^ k = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    apply MvPolynomial.funext
    intro x
    have hx : MvPolynomial.eval x = ev (Matrix.of fun i j => x (i, j)) := rfl
    rw [hx, map_zero, ← Polynomial.coeff_map, map_modByMonic _ hmk, Polynomial.map_pow, cP_map_ev_eq_charpoly_neg,
      (modByMonic_eq_zero_iff_dvd ((Matrix.charpoly_monic _).pow k)).2 (hdvd _), Polynomial.coeff_zero]
  have hQ := modByMonic_add_div (shiftP Q) ((genericCharpolyOfNeg N) ^ k)
  rw [hr, zero_add] at hQ
  refine ⟨(shiftP Q /ₘ (genericCharpolyOfNeg N) ^ k).coeff 0, fun A => ?_⟩
  have := congrArg (fun f => (f.map (ev A)).coeff 0) hQ
  simp only [Polynomial.coeff_map, shiftP_zero, Polynomial.map_mul, Polynomial.map_pow, cP_map_ev_eq_charpoly_neg,
    Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero (p := _ ^ k), eval_pow,
    eval_charpoly_neg] at this
  rw [← this]
  simp

theorem entry_bd (A : Matrix (Fin N) (Fin N) ℂ) (t0 t : ℂ) (ht : ‖t - t0‖ < 1) (i j : Fin N) :
    ‖(A + Matrix.scalar (Fin N) t) i j‖ ≤ (∑ a, ∑ b, ‖A a b‖) + ‖t0‖ + 1 := by
  have h1 : ‖A i j‖ ≤ ∑ a, ∑ b, ‖A a b‖ :=
    (Finset.single_le_sum (f := fun b => ‖A i b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  have h2 : ‖t‖ ≤ ‖t0‖ + 1 := by
    have := norm_le_insert' t t0
    have := norm_sub_rev t t0
    linarith [norm_le_norm_add_norm_sub' t t0]
  rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · linarith [norm_add_le (A i j) t]
  · simp only [add_zero]; linarith [norm_nonneg t0]

theorem polyOf (Q : MvPolynomial (Fin N × Fin N) ℂ) (e : ℤ) (f : GL (Fin N) ℂ → ℂ)
    (hf : ∀ g, f g = ev g.val Q * g.val.det ^ e)
    (hb : ∀ R : ℝ, ∃ C : ℝ, ∀ g : GL (Fin N) ℂ, (∀ i j, ‖g.val i j‖ ≤ R) → ‖f g‖ ≤ C) :
    ∃ R : MvPolynomial (Fin N × Fin N) ℂ, ∀ g, f g = ev g.val R := by
  rcases le_or_gt 0 e with he | he
  · refine ⟨Q * (genericMatrix₃ N).det ^ e.toNat, fun g => ?_⟩
    rw [hf, map_mul, map_pow, ev_det, ← zpow_natCast, Int.toNat_of_nonneg he]
  · obtain ⟨R, hR⟩ := exists_eq_det_pow_mul_of_bound Q (-e).toNat fun A t0 => by
      obtain ⟨C, hC⟩ := hb ((∑ a, ∑ b, ‖A a b‖) + ‖t0‖ + 1)
      refine ⟨C, fun t ht hd => ?_⟩
      let g := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
      have h1 := hC g (entry_bd A t0 t ht)
      have h2 := hf g
      have hdet : g.val.det = (A + Matrix.scalar (Fin N) t).det := rfl
      have hk : (A + Matrix.scalar (Fin N) t).det ^ e * (A + Matrix.scalar (Fin N) t).det ^ (-e).toNat = 1 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hd]; simp
      have h3 : ev (A + Matrix.scalar (Fin N) t) Q = f g * (A + Matrix.scalar (Fin N) t).det ^ (-e).toNat := by
        rw [h2, hdet, mul_assoc, hk, mul_one]; rfl
      rw [h3, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
    refine ⟨R, fun g => ?_⟩
    rw [hf, hR, mul_comm, ← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ (Matrix.GeneralLinearGroup.det_ne_zero g)]
    simp

end ArtinGaloisProofs.z6pol
