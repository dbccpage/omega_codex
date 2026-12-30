import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerUniqueness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

instance instSubsingletonGeneralLinearGroupFinOfNatNat : Subsingleton (GL (Fin 0) 𝕜) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

lemma one_mem (L : List CharacterEntry) : (fun _ : GL (Fin 0) 𝕜 => (1 : ℂ)) ∈ NormalisedPrincipalSeries (n := 0) L :=
  ⟨fun _ => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, fun y t g _ => by simp⟩

lemma base [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜) (hl : IsLam (n := 0) μ c (lam μ c)) : Unq 𝕜 μ 0 c := by
  intro L l _ _
  haveI : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p => p.1.1.elim0⟩
  have hpi : (Measure.pi fun _ : {p : Fin 0 × Fin 0 // p.1 < p.2} => μ) = Measure.dirac (fun a => isEmptyElim a) := Measure.pi_of_empty _ _
  have hne : lam μ c L (fun _ : GL (Fin 0) 𝕜 => (1 : ℂ)) ≠ 0 := by
    rw [hl.int L _ (one_mem L) (by
      rw [hpi]
      have : (fun x : {p : Fin 0 × Fin 0 // p.1 < p.2} → 𝕜 => (1 : ℂ) * ek (-(c * sup 0 (nN x : GL (Fin 0) 𝕜)))) = fun _ => (1 : ℂ) * ek (-(c * sup 0 (1 : GL (Fin 0) 𝕜))) :=
        funext fun x => by rw [Subsingleton.elim (nN x : GL (Fin 0) 𝕜) 1]
      rw [this]
      exact integrable_const _)]
    unfold UnipotentIntegral₂
    rw [hpi, integral_dirac]
    show (1 : ℂ) * ek _ ≠ 0
    rw [one_mul]
    exact Complex.exp_ne_zero _
  have hdec : ∀ f : GL (Fin 0) 𝕜 → ℂ, f = f 1 • fun _ : GL (Fin 0) 𝕜 => (1 : ℂ) := by
    intro f; funext g
    rw [Subsingleton.elim g 1]; simp
  refine ⟨l (fun _ => 1) / lam μ c L (fun _ : GL (Fin 0) 𝕜 => (1 : ℂ)), fun f _ => ?_⟩
  have e1 : l f = f 1 * l (fun _ => 1) := by
    conv_lhs => rw [hdec f]
    rw [map_smul, smul_eq_mul]
  have e2 : lam μ c L f = f 1 * lam μ c L (fun _ : GL (Fin 0) 𝕜 => (1 : ℂ)) := by
    conv_lhs => rw [hdec f]
    rw [map_smul, smul_eq_mul]
  rw [e1, e2]
  field_simp

theorem main : ArchimedeanWhittaker.St_lam → St_u5 → ArchimedeanWhittaker.WhittakerFunctionalUniqueness₄ := by
  intro hlam h5 𝕜 _ _ _ μ n c hSD hc
  have hU : ∀ n, Unq 𝕜 μ n c := by
    intro n
    induction n with
    | zero => exact base μ c (hlam 𝕜 μ 0 c hSD hc)
    | succ n ih => exact h5 𝕜 μ n c hSD hc ih
  intro L l h1 h2
  exact hU n L l h1 h2

end GeneralLinearForms.Proofs₂.JacquetFunctionalUniqueness
