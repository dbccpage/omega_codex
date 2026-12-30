import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.WhittakerTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem closed_inf {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (𝒰 : Submodule ℂ E) (h : IsClosed (𝒰 : Set E)) (Λ : ι → E →L[ℂ] ℂ) :
    IsClosed ((𝒰 ⊓ ⨅ i, (Λ i).ker : Submodule ℂ E) : Set E) := by
  rw [Submodule.coe_inf, Submodule.coe_iInf]
  exact h.inter (isClosed_iInter fun i => (Λ i).isClosed_ker)

theorem mem_inf' {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (𝒰 : Submodule ℂ E) (Λ : ι → E →L[ℂ] ℂ) (v : E) :
    v ∈ (𝒰 ⊓ ⨅ i, (Λ i).ker : Submodule ℂ E) ↔ v ∈ 𝒰 ∧ ∀ i, Λ i v = 0 := by
  simp [Submodule.mem_inf, Submodule.mem_iInf]

def Lam (D : G k n → ℂ) (hD : IntegrableOnDetBands D) (p : GL (Fin n) (EE k) × ℝ × ℝ) : AdelicBoundedContinuous k n →L[ℂ] ℂ :=
  (pr ((qm k n n).restrict {h | lnd h ∈ Set.Icc p.2.1 p.2.2}) D (hD p.2.1 p.2.2)).comp (RightTranslationOperator₂ (jE p.1))

theorem Lam_apply (D : G k n → ℂ) (hD : IntegrableOnDetBands D) (x a b) (v : AdelicBoundedContinuous k n) : Lam D hD (x, a, b) v = bd (fun h => D h * (RightTranslationOperator₂ (jE x) v) h) a b := rfl

def ipL [IsFiniteMeasure (mu0 k n)] (u : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n →L[ℂ] ℂ := pr (mu0 k n) (fun x => conj (u x)) (integrable_conj_boundedContinuous _ u)

theorem innerProductL_apply [IsFiniteMeasure (mu0 k n)] (u v : AdelicBoundedContinuous k n) : ipL u v = ip (v : G k n → ℂ) u := by
  simp only [ipL, pr_apply_eq_integral, ip, mul_comm]

theorem cs_sub {f : Form k} {M : (Ad k)ˣ} {𝒰 𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)} (h : IsClosedInvariantFormSpace f M 𝒰) (hle : 𝒱 ≤ 𝒰) (hc : IsClosed (𝒱 : Set (AdelicBoundedContinuous k f.n)))
    (hs : ∀ v ∈ 𝒱, ∀ x, RightTranslationOperator₂ (jE x) v ∈ 𝒱) : IsClosedInvariantFormSpace f M 𝒱 :=
  ⟨hc, fun v hv => ⟨(h.2 v (hle hv)).1, (h.2 v (hle hv)).2.1, (h.2 v (hle hv)).2.2.1, hs v hv⟩⟩

theorem isFiniteMeasure_of_bandVolumeFinite (hb : BandVolumeFinite) (hn : 0 < n) : IsFiniteMeasure (mu0 k n) :=
  ⟨by rw [mu0, Measure.restrict_apply_univ]; exact (hb k n hn).1 0 1⟩

end GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart
