import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.ZeroAverageBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.TorusGaps
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.SeriesOnBand
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.WeightedL1
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.NormLowerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem fin_ineq (Fn C bi bv β ny D A A₀ L l hg H : ℝ) (d m r ν N : ℕ) (d0 : 0 < d) (C0 : 0 ≤ C) (hbi : 0 ≤ bi) (hbv : 0 ≤ bv)
    (hbi' : bi ≤ β * ny) (hbv' : bv ≤ β * ny) (hg0 : 0 ≤ hg) (hg' : hg ≤ H * Real.exp A * ny) (hA : A = A₀ + (m : ℝ) ^ 2 * D)
    (hN : N = d * m ^ 2 * (r + ν * m)) (hl : -(m * A) - L ≤ l) (h : Fn ≤ C * (bi * Real.exp (-D / d) * bv) ^ N * hg ^ r) :
    Fn ≤ C * β ^ (2 * N) * H ^ r * Real.exp ((r + ν * m) * A₀ + ν * L) * ny ^ (2 * N + r) * Real.exp (ν * l) := by
  have d0' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have e0 := (Real.exp_pos (-D / d)).le
  have hβ : 0 ≤ β * ny := hbi.trans hbi'
  have h1 : (bi * Real.exp (-D / d) * bv) ^ N ≤ ((β * ny) * Real.exp (-D / d) * (β * ny)) ^ N := by gcongr
  have h2 : hg ^ r ≤ (H * Real.exp A * ny) ^ r := by gcongr
  have h3 : Real.exp (-D / d) ^ N = Real.exp (-((m : ℝ) ^ 2 * (r + ν * m) * D)) := by
    rw [← Real.exp_nat_mul, hN]; congr 1; push_cast; field_simp
  have h4 : Real.exp (-((m : ℝ) ^ 2 * (r + ν * m) * D)) * Real.exp A ^ r ≤ Real.exp ((r + ν * m) * A₀ + ν * L) * Real.exp (ν * l) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (ν : ℝ) * (-(m * A) - L) ≤ ν * l := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    rw [hA] at this ⊢
    nlinarith
  have hH : 0 ≤ H * ny := by
    have := hg0.trans hg'
    have e1 : H * Real.exp A * ny = (H * ny) * Real.exp A := by ring
    rw [e1] at this
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  calc Fn ≤ C * (bi * Real.exp (-D / d) * bv) ^ N * hg ^ r := h
    _ ≤ C * ((β * ny) * Real.exp (-D / d) * (β * ny)) ^ N * (H * Real.exp A * ny) ^ r := by gcongr
    _ = C * (β * ny) ^ (2 * N) * (H * ny) ^ r * (Real.exp (-((m : ℝ) ^ 2 * (r + ν * m) * D)) * Real.exp A ^ r) := by
      rw [← h3]; ring
    _ ≤ C * (β * ny) ^ (2 * N) * (H * ny) ^ r * (Real.exp ((r + ν * m) * A₀ + ν * L) * Real.exp (ν * l)) := by gcongr
    _ = _ := by ring

def ext {m : ℕ} (x : Fin m → ℝ) : Fin (m + 1) → ℝ := fun a => if h : a.val < m then x ⟨a, h⟩ else 0

theorem blockEmbed_succ_diagonal_eq_dite (hm : ReductionTheory.St_mat) {R : Type} [CommRing R] {m : ℕ} (t : Fin m → Rˣ) :
    up m.le_succ (dg t) = dg fun a : Fin (m + 1) => if h : a.val < m then t ⟨a, h⟩ else 1 := by
  apply Units.ext
  ext a b
  rw [((hm R (m + 1)).up m m.le_succ (dg t)).2.2.2.2 a b]
  show _ = (diagonal fun a : Fin (m + 1) => ((if h : a.val < m then t ⟨a, h⟩ else 1 : Rˣ) : R)) a b
  rw [diagonal_apply]
  by_cases hab : a = b
  · subst hab
    by_cases h : a.val < m
    · rw [dif_pos ⟨h, h⟩, if_pos rfl, dif_pos h]
      show (diagonal fun i => (t i).val) _ _ = _
      rw [diagonal_apply_eq]
    · rw [dif_neg (fun e => h e.1), if_pos rfl, if_pos rfl, dif_neg h]; rfl
  · rw [if_neg hab, if_neg hab]
    split_ifs with e
    · show (diagonal fun i => (t i).val) _ _ = _
      rw [diagonal_apply_ne]
      intro h; exact hab (Fin.ext (Fin.mk.inj_iff.1 h))
    · rfl

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem zr0 (l : AllIdeleLogNormProperties) : zr k 0 = 1 := by
  have := (l k).zr'.2 0 0
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)

theorem uh_diagonal_zr_eq_diagonal_zr_ext (hm : ReductionTheory.St_mat) (l : AllIdeleLogNormProperties) (x : Fin m → ℝ) : uh (dg fun i => zr k (x i)) = dg fun a => zr k (ext x a) := by
  show up m.le_succ _ = _
  rw [blockEmbed_succ_diagonal_eq_dite hm]
  congr 1; funext a
  unfold ext
  split_ifs
  · rfl
  · rw [zr0 l]

theorem logNormDet_diagonal_realIdele (hm : ReductionTheory.St_mat) (l : AllIdeleLogNormProperties) (x : Fin m → ℝ) : lnd (dg fun i => zr k (x i) : G k m) = ∑ i, x i := by
  unfold lnd
  rw [((hm (Ad k) m).dg).2.1]
  have l1 : ln (1 : (Ad k)ˣ) = 0 := by
    have := (l k).mul 1 1
    rw [mul_one] at this; linarith
  have : ∀ s : Finset (Fin m), ln (∏ i ∈ s, zr k (x i)) = ∑ i ∈ s, x i := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using l1
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, (l k).mul, ih, ((l k).zr _).1]
  exact this _

theorem localComponent_diagonal_zr_eq_one (hm : ReductionTheory.St_mat) (l : AllIdeleLogNormProperties) {n : ℕ} (x : Fin n → ℝ) (v : Pl k) : gv v (dg fun i => zr k (x i) : G k n) = 1 := by
  show GeneralLinearGroup.map (pv v) _ = 1
  rw [((hm (Ad k) n).map _ (pv v)).2.2.1]
  apply Units.ext
  show (diagonal fun i => pv v (zr k (x i)).val) = 1
  simp only [((l k).zr _).2.2 v, diagonal_one]

theorem archComponent_diagonal_zr (hm : ReductionTheory.St_mat) {n : ℕ} (x : Fin n → ℝ) :
    glInfiniteComponent (dg fun i => zr k (x i) : G k n) = dg fun i => Units.map (pinf (k := k)).toMonoidHom (zr k (x i)) :=
  ((hm (Ad k) n).map _ pinf).2.2.1 _

end GeneralLinearForms.Proofs₂.EigenvectorDecay
