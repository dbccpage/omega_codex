import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Defs
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

def e1 (𝕜 : Type) [RCLike 𝕜] : CharacterEntry := (1, 1 / (dd 𝕜 : ℂ))
def e1b (𝕜 : Type) [RCLike 𝕜] : CharacterEntry := (-1, 1 / (dd 𝕜 : ℂ))
def singleTerm₂ (k b : Fin n) (c : 𝕜) : Mx n 𝕜 := Pi.single k (Pi.single b c)
def pd (k b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : ℂ :=
  (fderiv ℝ (ex0 f) g.val (singleTerm₂ k b 1) - I * fderiv ℝ (ex0 f) g.val (singleTerm₂ k b RCLike.I)) / dd 𝕜
def partialDerivDet (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : ℂ := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) * (List.finRange n).foldr (fun b h => pd (σ b) b h) f g
def conjDerivDet (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : ℂ := conj (partialDerivDet (fun y => conj (f y)) g)
def HasConjugateInfinitesimalCharacter (j : GL (Fin n) 𝕜 →* H) (v : H → ℂ) (l : Multiset ℂ) : Prop := InfAt j (fun g => conj (v g)) (l.map conj)

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def GodementJacquetIntegralLeft (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (Ψ : Mx n 𝕜 → ℂ) (x : CharacterEntry) (g : H) : ℂ :=
  GeneralLinearIntegral μ fun y => Ψ y.val * w (g * j y) * ch x (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ)
def GodementJacquetIntegralRight (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (Ψ : Mx n 𝕜 → ℂ) (x : CharacterEntry) (g : H) : ℂ :=
  GeneralLinearIntegral μ fun y => Ψ y.val * w (g * j y⁻¹) / ch x (dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)

end GeneralLinearForms.ArchimedeanModels
