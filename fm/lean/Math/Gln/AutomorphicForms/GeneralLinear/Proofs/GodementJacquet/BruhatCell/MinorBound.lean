import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BruhatCell.UpperTriangular

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BruhatCellMinorBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem p2 (w : ℕ → ℝ) (n : ℕ) : ∏ i ∈ Finset.range n, ∏ a ∈ Finset.range i, w a = ∏ a ∈ Finset.range n, w a ^ (n - 1 - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← Finset.prod_mul_distrib, Finset.prod_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha
    rw [← pow_succ]
    congr 1
    omega

theorem p1 (w : ℕ → ℝ) (n : ℕ) : ∏ i ∈ Finset.range n, ∏ a ∈ Finset.range i, w (n - i + a) = ∏ a ∈ Finset.range n, w a ^ a := by
  have h1 : ∀ i ∈ Finset.range n, ∏ a ∈ Finset.range i, w (n - i + a) = ∏ a ∈ Finset.range i, w (n - 1 - a) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha
    congr 1
    omega
  rw [Finset.prod_congr rfl h1, p2 (fun a => w (n - 1 - a)) n]
  exact Finset.prod_range_reflect (fun a => w a ^ a) n

section
variable {K : Type} [NormedField K] {n : ℕ}

def ww (t : Fin n → Kˣ) (m : ℕ) : ℝ := if h : m < n then ‖(t ⟨m, h⟩).val‖ else 1

theorem q1 (t : Fin n → Kˣ) : ∏ i : Fin n, ‖∏ a : Fin i, (t ⟨n - i + a, by omega⟩).val‖ = ∏ a : Fin n, ‖(t a).val‖ ^ a.val := by
  have e1 : ∀ i : Fin n, ‖∏ a : Fin i, (t ⟨n - i + a, by omega⟩).val‖ = ∏ a ∈ Finset.range i.val, ww t (n - i.val + a) := by
    intro i
    rw [norm_prod, ← Fin.prod_univ_eq_prod_range (fun a => ww t (n - i.val + a))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have : n - i.val + a.val < n := by omega
    simp [ww, this]
  simp only [e1]
  rw [Fin.prod_univ_eq_prod_range (fun i => ∏ a ∈ Finset.range i, ww t (n - i + a)), p1,
    ← Fin.prod_univ_eq_prod_range (fun a => ww t a ^ a)]
  exact Finset.prod_congr rfl fun a _ => by simp [ww]

theorem q2 (t : Fin n → Kˣ) : ∏ i : Fin n, ‖∏ a : Fin i, (t (Fin.castLE i.2.le a)).val‖ = ∏ a : Fin n, ‖(t a).val‖ ^ (n - 1 - a.val) := by
  have e1 : ∀ i : Fin n, ‖∏ a : Fin i, (t (Fin.castLE i.2.le a)).val‖ = ∏ a ∈ Finset.range i.val, ww t a := by
    intro i
    rw [norm_prod, ← Fin.prod_univ_eq_prod_range (fun a => ww t a)]
    refine Finset.prod_congr rfl fun a _ => ?_
    have : a.val < n := by omega
    simp [ww, this, Fin.castLE]
  simp only [e1]
  rw [Fin.prod_univ_eq_prod_range (fun i => ∏ a ∈ Finset.range i, ww t a), p2,
    ← Fin.prod_univ_eq_prod_range (fun a => ww t a ^ (n - 1 - a))]
  exact Finset.prod_congr rfl fun a _ => by simp [ww]

theorem npos (t : Fin n → Kˣ) (a : Fin n) : 0 < ‖(t a).val‖ := norm_pos_iff.2 (t a).ne_zero

theorem pw (t : Fin n → Kˣ) (r : ℝ) : ‖∏ a, (t a).val‖ ^ r = ∏ a, ‖(t a).val‖ ^ r := by
  rw [norm_prod, Real.finset_prod_rpow _ _ fun a _ => (npos t a).le]

theorem r1 (t : Fin n → Kˣ) : (∏ a : Fin n, ‖(t a).val‖ ^ a.val) * dh t = ‖∏ a, (t a).val‖ ^ (((n : ℝ) - 1) / 2) := by
  rw [pw, dh, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add (npos t a)]
  congr 1
  ring

theorem r2 (t : Fin n → Kˣ) : (∏ a : Fin n, ‖(t a).val‖ ^ (n - 1 - a.val)) = dh t * ‖∏ a, (t a).val‖ ^ (((n : ℝ) - 1) / 2) := by
  rw [pw, dh, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add (npos t a)]
  congr 1
  have : ((n - 1 - a.val : ℕ) : ℝ) = (n : ℝ) - 1 - a.val := by
    have := a.2
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [this]; ring

theorem det_dg_eq_prod (t : Fin n → Kˣ) : (dg t).val.det = ∏ a, (t a).val := by simp [dg]

theorem bt_uni_dg_mul_left (g y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) :
    bt (y * dg t * g) * dh t = ‖(dg t).val.det‖ ^ (((n : ℝ) - 1) / 2) * bt g := by
  have : bt (y * dg t * g) = (∏ a : Fin n, ‖(t a).val‖ ^ a.val) * bt g := by
    unfold bt
    simp only [mn_mul_left_of_Tg _ g t (Tg_uni_mul_dg y t hy), norm_mul]
    rw [Finset.prod_mul_distrib, q1]
  rw [this, det_dg_eq_prod, ← r1]; ring

theorem bt_mul_uni_dg_right (g y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) :
    bt (g * (y * dg t)) = bt g * dh t * ‖(dg t).val.det‖ ^ (((n : ℝ) - 1) / 2) := by
  unfold bt
  simp only [mn_mul_right_of_Tg _ g t (Tg_uni_mul_dg y t hy), norm_mul]
  rw [Finset.prod_mul_distrib, q2, r2, det_dg_eq_prod]; ring

theorem bound (J : Subgroup (GL (Fin n) K)) (D : GL (Fin n) K → ℝ) (hD : IsIwasawaHalfModulus J D) (y κ : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y)
    (hκ : κ ∈ J) (hb : HasEntriesBoundedBy 1 κ) (hd : ‖κ.val.det‖ = 1) (s : ∀ i : Fin n, Fin i → Fin n) :
    D (y * dg t * κ) * ∏ i, ‖mn (y * dg t * κ) i (s i)‖ ≤
      (∏ i : Fin n, (i.val.factorial : ℝ)) * ‖(y * dg t * κ).val.det‖ ^ (((n : ℝ) - 1) / 2) := by
  rw [hD.2 y t κ hκ hy]
  simp only [mn_mul_left_of_Tg _ κ t (Tg_uni_mul_dg y t hy), norm_mul]
  rw [Finset.prod_mul_distrib, q1, Units.val_mul, Matrix.det_mul, norm_mul, hd, mul_one, det_eq_prod_of_Tg _ t (Tg_uni_mul_dg y t hy), ← r1]
  have h1 : ∏ i : Fin n, ‖mn κ i (s i)‖ ≤ ∏ i : Fin n, (i.val.factorial : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => det_bd _ fun a b => (hb _ _).1
  have h2 : 0 ≤ (∏ a : Fin n, ‖(t a).val‖ ^ a.val) * dh t := by
    rw [r1]; positivity
  calc dh t * ((∏ a : Fin n, ‖(t a).val‖ ^ a.val) * ∏ i : Fin n, ‖mn κ i (s i)‖)
      = ((∏ a : Fin n, ‖(t a).val‖ ^ a.val) * dh t) * ∏ i : Fin n, ‖mn κ i (s i)‖ := by ring
    _ ≤ ((∏ a : Fin n, ‖(t a).val‖ ^ a.val) * dh t) * ∏ i : Fin n, (i.val.factorial : ℝ) := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring
end

end GeneralLinearForms.GodementJacquet.BruhatCellMinorBound
