import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.JacquetFunctionals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

theorem c_step (L : Pairs.Place v) : St_step L := by
  rintro n m m' h π τ τ' β₁ β₁' P₁ β₂ β₂' P₂ ⟨ℓ, ℓ0, J⟩ E E'
  obtain ⟨y, y0⟩ := exists_ne (0 : τ.V)
  obtain ⟨y', y0'⟩ := exists_ne (0 : τ'.V)
  obtain ⟨l, hl, e⟩ := τ.exists_smooth_functional y0
  obtain ⟨l', hl', e'⟩ := τ'.exists_smooth_functional y0'
  obtain ⟨x, hx⟩ := J.surjective ℓ0 (y ⊗ₜ y')
  refine StepLc.equation π (Λ := TensorProduct.dualDistrib ℂ _ _ (l ⊗ₜ l') ∘ₗ ℓ) (x₀ := x) (by simp [hx, e, e']) fun Φ t x => ?_
  exact StepLc.of_waves (C := {_}) (fun r w c hc => hc ▸ StepLc.localEquation_wave_of_isJacquet h E E' hl hl' π J r w x) t _ rfl

end GeneralLinearForms.LocalBijection
