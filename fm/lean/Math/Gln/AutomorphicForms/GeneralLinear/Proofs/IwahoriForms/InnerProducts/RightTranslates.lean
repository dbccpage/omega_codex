import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.IwahoriHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InnerProductRightTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms GeneralLinearForms.WhittakerRays GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassAdmissibility
open GeneralLinearForms.Proofs₂.ShintaniRecursionProof (mem_integralGL_iff_valuation_le)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k]

section an
variable {H : Type} [Group H] (f : Form k) (j : H →* G k f.n) (x : G k f.n → ℂ)

def Tr (κ : H) : G k f.n → ℂ := fun g => x (g * j κ)

variable {f x}

theorem Tr_cl (clX : ClassRightTranslate) (hx : InCuspidalClass f x) (κ : H) : InCuspidalClass f (Tr f j x κ) := clX k f x (j κ) hx

theorem Tr_one : Tr f j x 1 = x := by funext g; simp [Tr]

theorem ip_Tr_Tr_eq_inv_mul (clX : ClassRightTranslate) (ipT : ClassInnerProductProperties) (hx : InCuspidalClass f x) (a b : H) :
    ip (Tr f j x a) (Tr f j x b) = ip (Tr f j x (b⁻¹ * a)) x := by
  have := (ipT k f (Tr f j x a) x (Tr_cl j clX hx a) hx).2.1 (j b)⁻¹
  rw [inv_inv] at this
  refine Eq.trans this.symm ?_
  congr 1
  funext g
  simp only [Tr]
  rw [map_mul, map_inv, mul_assoc]

theorem formInner_sum_translate_sum_translate (clX : ClassRightTranslate) (ipT : ClassInnerProductProperties) (hx : InCuspidalClass f x) {ι ι' : Type} (s : Finset ι) (t : Finset ι') (a : ι → H) (b : ι' → H) :
    ip (fun g => ∑ i ∈ s, Tr f j x (a i) g) (fun g => ∑ i ∈ t, Tr f j x (b i) g) =
      ∑ i ∈ s, ∑ i' ∈ t, ip (Tr f j x (a i)) (Tr f j x (b i')) := by
  have hI : ∀ i i', Integrable (fun g => Tr f j x (a i) g * conj (Tr f j x (b i') g)) (mu0 k f.n) := fun i i' =>
    (ipT k f x (Tr f j x (b i')) hx (Tr_cl j clX hx _)).1 (j (a i))
  unfold ip
  simp only [map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hI i i']
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun i' _ => hI i i'

theorem formInner_smul_smul_self (c : ℂ) (F : G k f.n → ℂ) : ip (c • F) (c • F) = ((‖c‖ ^ 2 : ℝ) : ℂ) * ip F F := by
  unfold ip
  rw [← integral_const_mul]
  congr 1
  funext g
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [Complex.ofReal_pow, ← Complex.mul_conj' c]
  ring

end an

end GeneralLinearForms.Proofs₂.InnerProductRightTranslates
