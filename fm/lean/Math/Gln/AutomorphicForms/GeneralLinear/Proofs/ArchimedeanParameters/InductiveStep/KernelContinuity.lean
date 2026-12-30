import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.ModulusPower

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (cont_col)
open GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini (cont_up)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m n : ℕ}

def LastRowPreimage (U : Set (GL (Fin (m + 1)) 𝕜)) : Set (Fin (m + 1) → 𝕜) := {y | y (Fin.last m) ≠ 0} ∩ eta ⁻¹' U

theorem isOpen_UY (U : Set (GL (Fin (m + 1)) 𝕜)) (hU : IsOpen U) : IsOpen (LastRowPreimage U) :=
  eta_cont.isOpen_inter_preimage (isOpen_ne_fun (continuous_apply _) continuous_const) hU

def InductiveStepKernel (h : m + 1 ≤ n) (E : GL (Fin n) 𝕜 → GL (Fin m) 𝕜 → ℂ → ℂ) (cf : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → ℂ)
    (mu : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → GL (Fin m) 𝕜) (x : Fin m → 𝕜) (y : Fin (m + 1) → 𝕜) (s : ℂ) : ℂ :=
  cf x (eta y) * E (RankinSelbergDefinitions.col m x * up h (eta y)) (mu x (eta y)) s

theorem continuousOn_inductiveStepKernel (h : m + 1 ≤ n) (E : GL (Fin n) 𝕜 → GL (Fin m) 𝕜 → ℂ → ℂ) (cf : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → ℂ)
    (mu : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → GL (Fin m) 𝕜) (U : Set (GL (Fin (m + 1)) 𝕜)) (S : Set (Fin m → 𝕜))
    (hE : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin m) 𝕜 × ℂ => E p.1 p.2.1 p.2.2)
    (hcf : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => cf p.1 p.2) (Set.univ ×ˢ U))
    (hmu : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => mu p.1 p.2) (S ×ˢ U)) :
    ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) × ℂ => InductiveStepKernel h E cf mu p.1 p.2.1 p.2.2) (S ×ˢ LastRowPreimage U ×ˢ Set.univ) := by
  have he : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) × ℂ => eta p.2.1) (S ×ˢ LastRowPreimage U ×ˢ Set.univ) :=
    eta_cont.comp continuous_snd.fst.continuousOn fun p hp => hp.2.1.1
  have hg : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) × ℂ => (p.1, eta p.2.1)) (S ×ˢ LastRowPreimage U ×ˢ Set.univ) :=
    continuous_fst.continuousOn.prodMk he
  have h1 := hcf.comp hg fun p hp => ⟨Set.mem_univ _, hp.2.1.2⟩
  have h2 := hmu.comp hg fun p hp => ⟨hp.1, hp.2.1.2⟩
  have h3 : ContinuousOn (fun p : (Fin m → 𝕜) × (Fin (m + 1) → 𝕜) × ℂ => (RankinSelbergDefinitions.col m p.1 * up h (eta p.2.1) : GL (Fin n) 𝕜)) (S ×ˢ LastRowPreimage U ×ˢ Set.univ) :=
    ((cont_col (A := 𝕜) (n := n) (l := m)).comp continuous_fst).continuousOn.mul ((cont_up 𝕜 h).comp_continuousOn he)
  exact h1.mul (hE.comp_continuousOn (h3.prodMk (h2.prodMk continuous_snd.snd.continuousOn)))

end GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
