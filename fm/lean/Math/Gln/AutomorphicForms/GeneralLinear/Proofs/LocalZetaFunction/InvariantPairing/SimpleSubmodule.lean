import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanOnSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaSimpleSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LevelMeanOnSpan

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def emSub (v : Pl k) (M : (Ad k)ˣ) (φ : G k n → ℂ) : Submodule ℂ (G k n → ℂ) where
  carrier := LevelPartOfTranslateSpan v M φ
  add_mem' := fun {a b} ha hb => ⟨(spn {v} φ).add_mem ha.1 hb.1, fun y g hy => by show a (g * y) + b (g * y) = a g + b g; rw [ha.2 y g hy, hb.2 y g hy]⟩
  zero_mem' := ⟨(spn {v} φ).zero_mem, fun y g _ => rfl⟩
  smul_mem' := fun c {a} ha => ⟨(spn {v} φ).smul_mem c ha.1, fun y g hy => by show c • a (g * y) = c • a g; rw [ha.2 y g hy]⟩

theorem emLe (v : Pl k) (M : (Ad k)ˣ) (φ ψ : G k n → ℂ) (h : ψ ∈ spn {v} φ) : emSub v M ψ ≤ emSub v M φ :=
  fun x hx => ⟨translateSpan_le_of_mem {v} φ ψ h hx.1, hx.2⟩

theorem self_mem_translateSpan (S : Finset (Pl k)) (φ : G k n → ℂ) : φ ∈ spn S φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩

theorem main : WhittakerRays.LevelVectorsFiniteDimensional → ClassClosedUnderSpan → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → SimpleVectorExists := by
  intro hadm1 _ _ _ _ _ _ _ _ _ _ _ k _ _ _ _ v f φ M hCl hLev
  obtain ⟨hcf, -, -⟩ := id hCl
  have hfd : FiniteDimensional ℂ (emSub v M φ) := by
    have h1 := hadm1 k f φ {v} M hCl
    have h2 : {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ} = (emSub v M φ : Set (G k f.n → ℂ)) := by
      ext ψ; simp only [Finset.coe_singleton]; rfl
    rw [h2, Submodule.span_eq] at h1
    exact h1
  have hex : ∃ d : ℕ, ∃ ψ ∈ LevelPartOfTranslateSpan v M φ, ψ ≠ 0 ∧ Module.finrank ℂ (emSub v M ψ) = d := ⟨_, φ, ⟨self_mem_translateSpan {v} φ, hLev⟩, hcf.ne, rfl⟩
  obtain ⟨ψ, hψ, hψ0, hd⟩ := Nat.find_spec hex
  refine ⟨ψ, hψ, hψ0, hψ.2, fun ψ' hψ' h0 => ?_⟩
  have hfdψ : FiniteDimensional ℂ (emSub v M ψ) := Submodule.finiteDimensional_of_le (emLe v M φ ψ hψ.1)
  have hle : emSub v M ψ' ≤ emSub v M ψ := emLe v M ψ ψ' hψ'.1
  have hmin : Nat.find hex ≤ Module.finrank ℂ (emSub v M ψ') := Nat.find_min' hex ⟨ψ', ⟨translateSpan_le_of_mem {v} φ ψ hψ.1 hψ'.1, hψ'.2⟩, h0, rfl⟩
  have heq : emSub v M ψ' = emSub v M ψ := Submodule.eq_of_le_of_finrank_le hle (by rw [hd]; exact hmin)
  have : ψ ∈ emSub v M ψ' := by rw [heq]; exact ⟨self_mem_translateSpan {v} ψ, hψ.2⟩
  exact this.1

end GeneralLinearForms.Proofs₂.LocalZetaSimpleSpan
