import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Lat

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial

noncomputable section

variable {F : Type} [NontriviallyNormedField F]

def polyToOneVarSeries : F[X] →ₐ[F] MvPowerSeries (Fin 1) F := Polynomial.aeval (MvPowerSeries.X 0)

theorem finsupp_fin_one_eq_single₄ (t : Fin 1 →₀ ℕ) : t = Finsupp.single 0 (t 0) := by
  exact Finsupp.ext fun i => by fin_cases i; simp

theorem polyToOneVarSeries_monomial (n : ℕ) (a : F) :
    polyToOneVarSeries (Polynomial.monomial n a) = MvPowerSeries.monomial (Finsupp.single 0 n) a := by
  rw [polyToOneVarSeries, Polynomial.aeval_monomial, MvPowerSeries.X_pow_eq,
    MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, zero_add,
    mul_one]

theorem coeff_ps (p : F[X]) (t : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff t (polyToOneVarSeries p) = p.coeff (t 0) := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [polyToOneVarSeries_monomial, MvPowerSeries.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = t 0
    · rw [if_pos h, if_pos]; rw [finsupp_fin_one_eq_single₄ t, h]
    · rw [if_neg h, if_neg]; intro h'; apply h; rw [h']; simp

theorem polyToOneVarSeries_restricted (p : F[X]) :
    MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (polyToOneVarSeries p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact MvPowerSeries.isRestricted.add _ hp hq
  | monomial n a => rw [polyToOneVarSeries_monomial]; exact MvPowerSeries.isRestricted_monomial _ _ _

theorem finsupp_fin_one_prod_one_pow₂ (t : Fin 1 →₀ ℕ) : t.prod (fun _ e => (1 : ℝ) ^ e) = 1 := by
  simp [Finsupp.prod]

theorem gauss_ps (p : F[X]) :
    polyradiusGaussNorm (fun _ => (1 : ℝ)) (polyToOneVarSeries p) = (AbsoluteGrothendieck.abGaussP p : ℝ) := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  simp only [finsupp_fin_one_prod_one_pow₂, mul_one, coeff_ps]
  have hb : ∀ t : Fin 1 →₀ ℕ, ‖p.coeff (t 0)‖ ≤ (AbsoluteGrothendieck.abGaussP p : ℝ) := fun t =>
    AbsoluteGrothendieck.coeff_le_gaussP p (t 0)
  apply le_antisymm
  · exact ciSup_le hb
  · obtain ⟨i, hi⟩ := AbsoluteGrothendieck.exists_coeff_eq_gaussP p
    have : (AbsoluteGrothendieck.abGaussP p : ℝ) = ‖p.coeff ((Finsupp.single (0 : Fin 1) i) 0)‖ := by
      rw [Finsupp.single_eq_same, ← hi]; rfl
    rw [this]
    exact le_ciSup (f := fun t : Fin 1 →₀ ℕ => ‖p.coeff (t 0)‖) ⟨_, Set.forall_mem_range.2 hb⟩ _

variable [IsUltrametricDist F]

def polyToTate : F[X] →+* tateAlgebraEqualRadius F 1 1 :=
  (polyToOneVarSeries (F := F)).toRingHom.codRestrict (tateAlgebraEqualRadius F 1 1) fun p => polyToOneVarSeries_restricted p

theorem polyToTate_coe (p : F[X]) : ((polyToTate p : tateAlgebraEqualRadius F 1 1) : MvPowerSeries (Fin 1) F) =
    polyToOneVarSeries p := rfl

theorem polyToOneVarSeries_aeval_X_eq_coe (q : MvPolynomial (Fin 1) F) :
    polyToOneVarSeries (MvPolynomial.aeval (fun _ => (Polynomial.X : F[X])) q) =
      (q : MvPowerSeries (Fin 1) F) := by
  have : (polyToOneVarSeries (F := F)).comp (MvPolynomial.aeval (fun _ => (Polynomial.X : F[X]))) =
      MvPolynomial.coeToMvPowerSeries.algHom F := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    simp [polyToOneVarSeries]
  exact congrArg (fun f => f q) this

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Lat
