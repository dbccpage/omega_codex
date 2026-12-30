import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.ChangedEulerFactors
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.Conjugates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientConjugate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k]

theorem psiNeg (hp : AdelicAnalysis.St_psi) (x : Ad k) : psi (-x) = conj (psi x) := by
  obtain ⟨ha, hn, -⟩ := hp k
  have h0 : psi (0 : Ad k) = 1 := by
    have h := ha 0 0
    rw [add_zero] at h
    have hne : psi (0 : Ad k) ≠ 0 := by
      intro e
      have := hn 0
      rw [e] at this
      simp at this
    exact (mul_left_cancel₀ hne (by rw [mul_one]; exact h)).symm
  have h1 : psi x * psi (-x) = 1 := by rw [← ha, add_neg_cancel, h0]
  rw [← Complex.inv_eq_conj (hn x)]
  exact eq_inv_of_mul_eq_one_right h1

variable [AdeleTopologyProperties k] {n : ℕ}

theorem step_neg_conj (hp : AdelicAnalysis.St_psi) (c : k) (p : ℕ) (F : G k n → ℂ) (g : G k n) :
    step (-c) p (fun x => conj (F x)) g = conj (step c p F g) := by
  simp only [step, avg]
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_neg, neg_mul, psiNeg hp, map_mul]

theorem fourierCoeff_neg_conj (hp : AdelicAnalysis.St_psi) (c : k) (φ : G k n → ℂ) (j : ℕ) :
    coF (-c) (fun x => conj (φ x)) j = fun x => conj (coF c φ j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    simp only [coF]
    rw [ih, step_neg_conj hp]

theorem coC (hp : AdelicAnalysis.St_psi) (c : k) (p : ℕ) (φ : G k n → ℂ) (g : G k n) :
    co (-c) p (fun x => conj (φ x)) g = conj (co c p φ g) := congrFun (fourierCoeff_neg_conj hp c φ _) g

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → ConjugateFormRay := by
  intro hp _ _ k _ _ _ v c f α ⟨hα, φ, ⟨hc, hs, M, hM, hL⟩, hR, y, hy, hy0⟩
  refine ⟨⟨f.n, f.pos, fun x => conj (f.φ x), ConjugateCuspForms.cusp_conj f.φ f.cusp⟩, rfl,
    fun w a h => ConjugateCuspForms.sat_conj w f.φ a h, by simpa using hα, fun x => conj (φ x),
    ⟨ConjugateCuspForms.cusp_conj φ hc, ?_, M, hM, fun y g h => by simp only [hL y g h]⟩, ?_, y, hy, ?_⟩
  · refine hs.mono fun w ⟨a, h1, h2⟩ => ⟨a.map conj, ConjugateCuspForms.sat_conj w _ a h1, ConjugateCuspForms.sat_conj w _ a h2⟩
  · intro y hy t j ht
    have h := congrArg conj (hR y hy t j ht)
    change co (-c) 0 (fun x => conj (φ x)) _ * _ = _ * co (-c) 0 (fun x => conj (φ x)) _
    rw [coC hp, coC hp]
    simpa [Complex.conj_ofReal] using h
  · change co (-c) 0 (fun x => conj (φ x)) _ ≠ 0
    rw [coC hp]
    simpa using hy0

end GeneralLinearForms.Proofs₂.FourierCoefficientConjugate
