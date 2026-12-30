import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DerivationMonomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem leibniz_iterate_derivation_mul_antidiagonal {A : Type} [CommRing A] (D : A →+ A) (hD : ∀ a b : A, D (a * b) = a * D b + D a * b)
    (n : ℕ) (a b : A) :
    D^[n] (a * b) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hD, smul_add,
      Finset.sum_add_distrib, add_right_inj]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm]

def derivationTaylorHom {A K : Type} [CommRing A] [Field K] [CharZero K] (D : A →+ A)
    (hD : ∀ a b : A, D (a * b) = a * D b + D a * b) (e : A →+* K) : A →+* PowerSeries K where
  toFun a := PowerSeries.mk fun n => e (D^[n] a) / (n.factorial : K)
  map_one' := by
    have h1 : D 1 = 0 := by
      have := hD 1 1
      simp only [mul_one, one_mul] at this
      exact left_eq_add.1 this
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_mk, Function.iterate_succ_apply, h1, iterate_map_zero, PowerSeries.coeff_one]
      simp
  map_zero' := by ext n; simp [iterate_map_zero]
  map_add' a b := by ext n; simp [iterate_map_add, add_div]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, leibniz_iterate_derivation_mul_antidiagonal D hD, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    have hn : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    simp only [PowerSeries.coeff_mk, map_mul, nsmul_eq_mul, map_natCast]
    have h2 : ((n.choose i : ℕ) : K) * (i.factorial : K) * (j.factorial : K) = (n.factorial : K) := by
      have := Nat.add_choose_mul_factorial_mul_factorial j i
      rw [add_comm j i, hn] at this
      rw [← this]; push_cast; ring
    have hi : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have hj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have hc : ((n.choose i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    rw [← h2]
    field_simp

theorem derivationTaylorHom_coeff {A K : Type} [CommRing A] [Field K] [CharZero K] (D : A →+ A)
    (hD : ∀ a b : A, D (a * b) = a * D b + D a * b) (e : A →+* K) (a : A) (n : ℕ) :
    PowerSeries.coeff n (derivationTaylorHom D hD e a) = e (D^[n] a) / (n.factorial : K) :=
  PowerSeries.coeff_mk n fun n => e (D^[n] a) / (n.factorial : K)

def tateAlgebraDerivation {h : ℕ} (k : ℕ) (y : Fin h → ℂ_[p]) :
    tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) →+ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) where
  toFun f := ⟨directionalDerivation p y f, directionalDerivation_mem_tateAlgebra p (rho_radius_pos p k) y f.2⟩
  map_zero' := Subtype.ext (directionalDerivation_zero p y)
  map_add' f g := Subtype.ext (directionalDerivation_add p y f g)

theorem coe_iterate_directionalDerivation {h : ℕ} (k : ℕ) (y : Fin h → ℂ_[p]) (n : ℕ) (f : tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) :
    (((tateAlgebraDerivation p k y)^[n] f : tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) : MvPowerSeries (Fin h) ℂ_[p]) =
      (directionalDerivation p y)^[n] (f : MvPowerSeries (Fin h) ℂ_[p]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem taylorSeriesAtTorsionPoint_holds : TaylorSeriesAtTorsionPoint p := by
  intro h k z y hz
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  refine ⟨derivationTaylorHom (tateAlgebraDerivation p k y) (fun a b => Subtype.ext (directionalDerivation_mul p y a b)) (tateAlgebraEvalHom p hzn),
    fun f n => ?_⟩
  rw [← coe_iterate_directionalDerivation]
  exact derivationTaylorHom_coeff _ _ _ f n

end
end AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
