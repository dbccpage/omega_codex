import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.BesselInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaParsevalBessel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence (AdelicCharacterRules ps_of psi_zero conj_mul_psi psi_neg rational_dotProduct_eq_algebraMap cont_dot)
open GeneralLinearForms.Proofs₂.L_c69 (avg_const avg_mul_const)

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [AdeleTopologyProperties k]

def cv (F : (ι → Ad k) → ℂ) (y : ι → Ad k) : ℂ := avg fun x => F (x + y) * conj (F x)

theorem continuous_average_of_continuous (ha : St_avg) (F : (ι → Ad k) → ℂ) (hF : Continuous F) : Continuous (cv F) :=
  (ha k ι).cont (ι → Ad k) (fun y x => F (x + y) * conj (F x)) (by
    unfold Function.uncurry
    exact (hF.comp (continuous_snd.add continuous_fst)).mul (continuous_conj.comp (hF.comp continuous_snd)))

theorem Per_cv_of_Per (F : (ι → Ad k) → ℂ) (hP : Per F) : Per (cv F) := by
  intro ξ y; unfold cv; congr 1; funext x
  rw [show x + (ra ξ + y) = ra ξ + (x + y) by abel, hP]

theorem avg_conj (H : (ι → Ad k) → ℂ) : avg (fun x => conj (H x)) = conj (avg H) := by
  unfold avg; exact integral_conj

theorem cf_cv_eq_norm_sq (hp : St_psi) (ha : St_avg) (F : (ι → Ad k) → ℂ) (hF : Continuous F) (hP : Per F) (ξ : ι → k) :
    cf (cv F) ξ = ((‖cf F ξ‖ ^ 2 : ℝ) : ℂ) := by
  have h := ps_of (k := k) hp
  have hc : Continuous fun x => F x * conj (e ξ x) := hF.mul (continuous_conj.comp (e_cont h ξ))
  have hper : Per fun x => F x * conj (e ξ x) := by intro η x; simp only [hP η x, e_per h ξ η x]
  have s1 : cf (cv F) ξ = avg fun y => avg fun x => F (x + y) * conj (F x) * conj (e ξ y) := by
    unfold cf cv; congr 1; funext y; rw [avg_mul_const]; rfl
  have s2 := (ha k ι).swap ι (fun y x => F (x + y) * conj (F x) * conj (e ξ y)) (by
    unfold Function.uncurry
    exact ((hF.comp (continuous_snd.add continuous_fst)).mul (continuous_conj.comp (hF.comp continuous_snd))).mul
      (continuous_conj.comp ((e_cont h ξ).comp continuous_fst)))
  have s3 : ∀ x, avg (fun y => F (x + y) * conj (F x) * conj (e ξ y)) = conj (F x * conj (e ξ x)) * cf F ξ := by
    intro x
    have := (ha k ι).shift _ x hc hper
    have e1 : (fun y => F (x + y) * conj (F x) * conj (e ξ y)) =
        fun y => F (y + x) * conj (e ξ (y + x)) * (conj (F x) * e ξ x) := by
      funext y
      have c1 : conj (e ξ x) * e ξ x = 1 := conj_mul_psi h _
      rw [e_add h, map_mul, add_comm x y]
      calc F (y + x) * conj (F x) * conj (e ξ y) = F (y + x) * conj (F x) * conj (e ξ y) * (conj (e ξ x) * e ξ x) := by
            rw [c1, mul_one]
        _ = _ := by ring
    rw [e1, avg_mul_const, this, map_mul, Complex.conj_conj, mul_comm]; rfl
  rw [s1, s2]
  simp only [s3]
  rw [avg_mul_const, avg_conj]
  have : avg (fun x => F x * conj (e ξ x)) = cf F ξ := rfl
  rw [this, Complex.conj_mul']; push_cast; rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.St_four → AdelicParsevalIdentity := by
  intro hb hp ha h4 k _ _ _ ι _ F hF hP
  have h := ps_of (k := k) hp
  have S := bessel hb hp ha F hF
  have H := h4 k ι (cv F) (continuous_average_of_continuous ha F hF) (Per_cv_of_Per F hP) (by
    refine S.congr fun ξ => ?_
    rw [cf_cv_eq_norm_sq hp ha F hF hP, Complex.norm_real, Real.norm_of_nonneg (by positivity)]) 0
  simp only [dotProduct_zero, psi_zero h, mul_one, cf_cv_eq_norm_sq hp ha F hF hP] at H
  have e0 : cv F 0 = ((∫ x in Set.univ.pi fun _ => D0 k, ‖F x‖ ^ 2 ∂muP k ι : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ)); unfold cv avg
    congr 1; funext x
    show F (x + 0) * conj (F x) = ((‖F x‖ ^ 2 : ℝ) : ℂ)
    rw [add_zero, Complex.mul_conj']; push_cast; rfl
  rw [e0] at H
  exact Complex.hasSum_ofReal.1 H

end GeneralLinearForms.Proofs₂.JacquetShalikaParsevalBessel
