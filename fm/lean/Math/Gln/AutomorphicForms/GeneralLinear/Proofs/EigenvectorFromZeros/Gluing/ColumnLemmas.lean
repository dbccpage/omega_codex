import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AutomorphicGluing
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.PieriFunctions.Swap
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovFiniteCongruence

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.PieriColumnSwap GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.KirillovFinitePlaces

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem localComponent_rational_entry (u : Pl k) {n : ℕ} (γ : GL (Fin n) k) (a c : Fin n) : (gv u (rat γ)).val a c = pv u (algebraMap k (Ad k) (γ.val a c)) := rfl
theorem infiniteComponent_rational_entry {n : ℕ} (γ : GL (Fin n) k) (a c : Fin n) : (glInfiniteComponent (rat γ)).val a c = pinf (algebraMap k (Ad k) (γ.val a c)) := rfl

theorem col_inv {R : Type} [CommRing R] (x : Fin m → R) : (col m x : GL (Fin (m + 1)) R)⁻¹ = col m (-x) := by
  refine Units.ext (Matrix.ext fun a c => ?_)
  show (1 - blk _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) a c = (1 + blk _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) a c
  simp only [Matrix.sub_apply, Matrix.add_apply, blk, of_apply]
  split_ifs <;> simp [sub_eq_add_neg]

theorem centreMirabolic_mul₂ {R : Type} [CommRing R] {x y : GL (Fin (m + 1)) R} (hx : HasLastRowZeroOffDiagonal x) (hy : HasLastRowZeroOffDiagonal y) : HasLastRowZeroOffDiagonal (x * y) := fun c hc => by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a.val < m
  · rw [hx a ha, zero_mul]
  · have : a = Fin.last m := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
    rw [this, hy c hc, mul_zero]

theorem centreMirabolic_inf (x : Fin m → k) : HasLastRowZeroOffDiagonal (glInfiniteComponent (rat (col m x : GL (Fin (m + 1)) k))) := fun c hc => by
  have : c = Fin.castSucc ⟨c, hc⟩ := Fin.ext rfl
  rw [infiniteComponent_rational_entry, this, col_lc, map_zero, map_zero]
theorem zp_localComponent_rat_col (u : Pl k) (x : Fin m → k) : HasLastRowZeroOffDiagonal (gv u (rat (col m x : GL (Fin (m + 1)) k))) := fun c hc => by
  have : c = Fin.castSucc ⟨c, hc⟩ := Fin.ext rfl
  rw [localComponent_rational_entry, this, col_lc, map_zero, map_zero]

theorem column_sub_one_entry_bound (u : Pl k) (x : Fin m → k) {t : ℝ} (t0 : 0 ≤ t) (h : ∀ i, ‖pv u (algebraMap k (Ad k) (x i))‖ ≤ t) :
    mb ((gv u (rat (col m x : GL (Fin (m + 1)) k))).val - 1) t := fun a c => by
  rw [Matrix.sub_apply, localComponent_rational_entry]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) c
  · simpa [column_last_last] using t0
  · simpa [col_lc, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'] using t0
  · simpa [col_cl, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne] using h i
  · rw [col_cc, Matrix.one_apply]
    by_cases e : i = j <;> simpa [e] using t0

theorem row_mul_scalar_mul_last_column_eq_zero {R : Type} [CommRing R] (x : Fin m → R) (d : Rˣ) (h : GL (Fin m) R) (i : Fin m) :
    (row x * (blockScalarDiagonal (m + 1) d * up m.le_succ h)).val i.castSucc (Fin.last m) = 0 := by
  rw [Units.val_mul, mul_apply, Fin.sum_univ_castSucc]
  simp only [mid_cl, scalar_mul_blockEmbed_last_last, row_val, col_lc, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem one_add_norm {K : Type} [NormedField K] [IsUltrametricDist K] {x : K} (h : ‖x‖ < 1) : ‖1 + x‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne'), norm_one, max_eq_left h.le]

end GeneralLinearForms.Proofs₂.GluingUnipotentInvariance
