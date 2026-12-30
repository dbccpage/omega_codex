import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.IndicatorLocalFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.IntegralFunctional

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem level_fourierCoefficient [AdeleTopologyProperties k] {c : k} (h1 : CoefficientOperatorProperties k n c) {F : G k n → ℂ} {S : Set (Pl k)} {M : (Ad k)ˣ} (l : Lev S M F) : Lev S M (co c 0 F) := fun y g hy => by
  rw [← h1.rt 0 F y g]; congr 1; exact funext fun x => l y x hy

theorem co_mul_left_eq_cb_mul_of_Uni [AdeleTopologyProperties k] (hm : St_mat) (h2 : St_co2) (φ : AdelicBoundedContinuous k n) (hi : IsInvariantRationalUnipotentFromRow n φ) (y g : G k n) (hy : Uni y) : co 1 0 φ (y * g) = cb y * co 1 0 φ g :=
  (h2 k n 1 φ hi 0).2.1 y g (((hm _ n).z0 y).2.2.1.1 hy)

theorem type_zero_of_unipotent_equivariant (hm : St_mat) {Λ : G k n → ℂ} (h : ∀ y g, Uni y → Λ (y * g) = cb y * Λ g) (S : Finset (Pl k)) : IsPartialWhittakerType 1 S 0 Λ :=
  fun y g hy _ => h y g (((hm _ n).z0 y).2.1.2 hy)

theorem act_unipotent_equivariant {Λ : G k n → ℂ} (h : ∀ y g, Uni y → Λ (y * g) = cb y * Λ g) (μ : G k n →₀ ℂ) (y g : G k n) (hy : Uni y) : act μ Λ (y * g) = cb y * act μ Λ g := by
  unfold act Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    show μ x * Λ (y * g * x) = cb y * (μ x * Λ (g * x))
    rw [mul_assoc y, h _ _ hy]; ring

theorem localLevel_mono₃ {H : Type} [Group H] {j : GL (Fin n) (v.adicCompletion k) →* H} {t t' : v.adicCompletion k} (h : ‖t‖ ≤ ‖t'‖) {Φ : H → ℂ} (l : HasLevelAlong v j t' Φ) : HasLevelAlong v j t Φ :=
  fun κ hκ g => l κ ⟨hκ.1, fun a b => (hκ.2 a b).trans h⟩ g

theorem act_mem_span_translates (S : Finset (Pl k)) (μ : G k n →₀ ℂ) (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) (ψ : G k n → ℂ) : act μ ψ ∈ spn S ψ := by
  have : act μ ψ = ∑ y ∈ μ.support, μ y • fun g => ψ (g * y) := by
    funext g; rw [Finset.sum_apply]; rfl
  rw [this]
  exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hμ y hy, rfl⟩)

theorem co_zero [AdeleTopologyProperties k] {c : k} (h1 : CoefficientOperatorProperties k n c) : co c 0 (0 : G k n → ℂ) = 0 := by
  obtain ⟨L, -, hL⟩ := h1.clm 0
  have := hL 0
  rw [map_zero] at this
  exact this.symm

def dif [AdeleTopologyProperties k] (L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (p : G k n × ℂ × G k n) : AdelicBoundedContinuous k n →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ p.1).comp L - p.2.1 • (BoundedContinuousFunction.evalCLM ℂ p.2.2).comp L

theorem dif_apply [AdeleTopologyProperties k] (L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (p : G k n × ℂ × G k n) (w : AdelicBoundedContinuous k n) : dif L p w = L w p.1 - p.2.1 * L w p.2.2 := rfl

theorem clI {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (F : ι → E →L[ℂ] ℂ) :
    IsClosed ((⨅ i, LinearMap.ker (F i).toLinearMap : Submodule ℂ E) : Set E) := by
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun i => (F i).isClosed_ker

theorem memI {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (F : ι → E →L[ℂ] ℂ) (w : E) :
    w ∈ (⨅ i, LinearMap.ker (F i).toLinearMap : Submodule ℂ E) ↔ ∀ i, F i w = 0 := by
  rw [Submodule.mem_iInf]; rfl

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
