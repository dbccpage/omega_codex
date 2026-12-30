import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.ColumnMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_norm_natCast_eq_zpow_neg_and_pow_le (n : ℕ) (hn : n ≠ 0) :
    ∃ v : ℕ, ‖(n : ℂ_[p])‖ = (p : ℝ) ^ (-(v : ℤ)) ∧ p ^ v ≤ n := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨padicValNat p n, ?_, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd⟩
  have e1 : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) n, padicComplex_norm_algebraMap]
  rw [e1, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast]

theorem natCast_ge_inv (n : ℕ) (hn : n ≠ 0) : (n : ℝ)⁻¹ ≤ ‖(n : ℂ_[p])‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨v, hv, hvn⟩ := exists_norm_natCast_eq_zpow_neg_and_pow_le (p := p) n hn
  rw [hv, zpow_neg, zpow_natCast]
  have h1 : ((p ^ v : ℕ) : ℝ) ≤ n := by exact_mod_cast hvn
  push_cast at h1
  exact inv_anti₀ (by positivity) h1

theorem natCast_ge_pow (n : ℕ) (hn : n ≠ 0) :
    (p : ℝ) ^ (-((n : ℤ) - 1)) ≤ ‖(n : ℂ_[p])‖ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨v, hv, hvn⟩ := exists_norm_natCast_eq_zpow_neg_and_pow_le (p := p) n hn
  rw [hv]
  have hv2 : v < n := by
    have h2 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le v
    have := Nat.lt_two_pow_self (n := v)
    omega
  exact zpow_le_zpow_right₀ hp1 (by omega)

variable {J : Type} [Nonempty J]

theorem nullColScalarMatrix_val_apply (c : ℂ_[p]) (i j : J) : (nullColScalarMatrix c : nullColMatrix ℂ_[p] J).1 i j =
    c * infiniteIdentityMatrix i j := rfl

def scalarMatrixHom : ℂ_[p] →+* nullColMatrix ℂ_[p] J where
  toFun c := nullColScalarMatrix c
  map_one' := Subtype.ext (by funext i j; rw [nullColScalarMatrix_val_apply, one_mul, nullColMatrix_val_one])
  map_mul' c d := Subtype.ext (by
    funext i j
    rw [nullColMatrix_val_mul]
    have := scal_mul_val c (nullColScalarMatrix d : nullColMatrix ℂ_[p] J) i j
    rw [nullColMatrix_val_mul] at this
    rw [this, nullColScalarMatrix_val_apply, nullColScalarMatrix_val_apply, mul_assoc])
  map_zero' := Subtype.ext (by funext i j; rw [nullColScalarMatrix_val_apply, zero_mul, nullColMatrix_val_zero]; rfl)
  map_add' c d := Subtype.ext (by
    funext i j; rw [nullColMatrix_val_add, Pi.add_apply, Pi.add_apply, nullColScalarMatrix_val_apply, nullColScalarMatrix_val_apply,
      nullColScalarMatrix_val_apply, add_mul])

theorem norm_nullColScalarMatrix_le_norm (c : ℂ_[p]) : ‖(nullColScalarMatrix c : nullColMatrix ℂ_[p] J)‖ ≤ ‖c‖ := by
  refine nullColMatrix_norm_le_of_forall_le _ _ (norm_nonneg _) (fun i j => ?_)
  rw [nullColScalarMatrix_val_apply, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  unfold infiniteIdentityMatrix; split_ifs <;> simp

def padicScalarMatrixHom : ℤ_[p] →+* nullColMatrix ℂ_[p] J :=
  (scalarMatrixHom (J := J)).comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)

theorem padicScalarMatrixHom_norm (x : ℤ_[p]) : ‖(padicScalarMatrixHom x : nullColMatrix ℂ_[p] J)‖ ≤ ‖x‖ := by
  refine (norm_nullColScalarMatrix_le_norm _).trans (le_of_eq ?_)
  show ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ = ‖x‖
  rw [padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]

theorem padicScalarMatrixHom_le_one (x : ℤ_[p]) : ‖(padicScalarMatrixHom x : nullColMatrix ℂ_[p] J)‖ ≤ 1 :=
  (padicScalarMatrixHom_norm x).trans (PadicInt.norm_le_one x)

theorem padicScalarMatrixHom_cont : Continuous (padicScalarMatrixHom : ℤ_[p] → nullColMatrix ℂ_[p] J) :=
  AddMonoidHomClass.continuous_of_bound (padicScalarMatrixHom : ℤ_[p] →+* nullColMatrix ℂ_[p] J) 1
    (fun x => by rw [one_mul]; exact padicScalarMatrixHom_norm x)

theorem matrixPadicPow_eq_binomialSeriesEval (Y : nullColMatrix ℂ_[p] J) (a : ℤ_[p]) :
    matrixPadicPow p Y a = binomialSeriesEval padicScalarMatrixHom (Y - 1) a := rfl

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
