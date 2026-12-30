import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.DeterminantOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

def sS (σ : k →+* ℂ) (x : EE k) : ℂ :=
  if h : (InfinitePlace.mk σ).IsReal then (x.1 ⟨_, h⟩ : ℂ)
  else if (InfinitePlace.mk σ).embedding = σ then x.2 ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  else conj (x.2 ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
def uS (σ : k →+* ℂ) (c : ℂ) : EE k :=
  if h : (InfinitePlace.mk σ).IsReal then (Pi.single ⟨_, h⟩ c.re, 0)
  else (0, Pi.single ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ (if (InfinitePlace.mk σ).embedding = σ then c else conj c))
def dgS (σ : k →+* ℂ) : ℕ := if (InfinitePlace.mk σ).IsReal then 1 else 2
def dS (σ : k →+* ℂ) {m : ℕ} (p : Fin m) (b : (Fin m → EE k) → ℂ) (x : Fin m → EE k) : ℂ :=
  (fderiv ℝ b x (Pi.single p (uS σ 1)) - I * fderiv ℝ b x (Pi.single p (uS σ I))) / dgS σ
def Dsg (σ : k →+* ℂ) (b : (Fin (n * n) → EE k) → ℂ) (x : Fin (n * n) → EE k) : ℂ :=
  ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℤ) * (List.finRange n).foldr (fun c h => dS σ (finProdFinEquiv (τ c, c)) h) b x
def coordinateDet {R : Type} [CommRing R] (u : Fin (n * n) → R) : R := (Matrix.of fun a c => u (finProdFinEquiv (a, c))).det
def IsArchimedeanTestFunction₂ (b : (Fin (n * n) → EE k) → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ tsupport b ⊆ {x | IsUnit (coordinateDet x)}
def TFl (β : Mx n 𝕜 → ℂ) : Prop := Cpt β ∧ ContDiff ℝ (⊤ : ℕ∞) β
def MatrixDetOperator (β : Mx n 𝕜 → ℂ) : Mx n 𝕜 → ℂ := ex0 (partialDerivDet fun y => β y.val)

def WAt [MeasurableSpace 𝕜] (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (l : Multiset ℂ) : Prop :=
  ∀ μ : Measure 𝕜, μ.IsAddHaarMeasure → ∀ (β : Mx n 𝕜 → ℂ) (x : CharacterEntry) (g : H), TFl β →
    GodementJacquetIntegralLeft μ j φ (MatrixDetOperator β) (x + e1 𝕜) g = (-1) ^ n * (l.map (rA 𝕜 x + ·)).prod * GodementJacquetIntegralLeft μ j φ β x g
def HasWeakInfinitesimalCharacter (φ : G k n → ℂ) (l : (k →+* ℂ) → Multiset ℂ) : Prop := ∀ σ : k →+* ℂ, (l σ).card = n ∧
  (∀ e : (InfinitePlace.mk σ).Completion ≃+* ℝ, WAt (infinitePlaceEmbedding _ e) φ (l σ)) ∧
  ∀ e : (InfinitePlace.mk σ).Completion ≃+* ℂ, Continuous e → (∀ x : k, e (algebraMap k _ x) = σ x) → WAt (infinitePlaceEmbedding _ e) φ (l σ)

end GeneralLinearForms.DeterminantOperators
