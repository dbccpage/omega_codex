import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ExistenceStatement

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)} {I : Type} [Fintype I]
  (hP : I → MvPolynomial (Fin 3) k) (hf : Facts om q Fs Fb)

def LevelMonomial₂ (κ : ℕ) (d : I → Fin q) : LevelAdjoinRootRing om q κ Fs Fb :=
  ∏ i, (hk om q κ Fs Fb (hP i) ^ (q ^ (κ - 1))) ^ (d i : ℕ)

def LeastStableFiltrationLevel (κ : ℕ) : ℕ :=
  if h : ∃ N, (∀ d, ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb N, PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d) a ∈ LevelAlgebraFiltration om q κ Fs Fb N) ∧
      ∀ d m, N ≤ m → ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + 1), PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d) a ∈ LevelAlgebraFiltration om q κ Fs Fb m
  then Nat.find h else 0

def GeoOf : HzMdG.Geo (ConstructionWittRing om q) (p : ConstructionWittRing om q) I q where
  A κ := LevelAdjoinRootRing om q κ Fs Fb
  D κ := LevelFrobeniusLiftData om hf κ
  H κ i := hk om q κ Fs Fb (hP i) ^ (q ^ (κ - 1))
  red κ := Classical.choose (hf.2 κ)
  T d κ := PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d)
  Ps κ := Psk om hf κ
  F κ m := LevelAlgebraFiltration om q κ Fs Fb m
  N κ := LeastStableFiltrationLevel om hP hf κ

end WittFunctionFieldModel
end G
end PadicSections
