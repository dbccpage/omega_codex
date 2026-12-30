import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.Masses
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def massOf {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) : ℂ :=
  if h : ∃ m : ArtinGalois.PW.Mem Tw i → ℂ, ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, m τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2 then h.choose τ else 0

def IsLocalFactorProduct {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (B : ℝ) : Prop := let W := W0 T Tw n gc
  ∃ (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) 0) ∧ (∀ᶠ v in Filter.cofinite, f v = 1) ∧
    (∀ s, g.InAdelicSymmetricSpace s → S.Φf i 0 s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val
      else Φi v h (cpt (g.Qi v h).w s).val) ∧
    (∀ᶠ v in Filter.cofinite, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) = 1) ∧
    (∀ v h, ∃ (ω : _) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
      if v ∈ W.S then (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
          Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ (E.τ₁ o))
      else ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace) ∧
    (∀ v h, ∃ (ω : _) (E : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (Φi v h)), (g.Qi v h).Test ω (Φi v h) ∧
      ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace) ∧
    ∃ b : W.S → ℝ, (∀ v : W.S, ∃ (h : (places k).split v.1) (E : SplitWhittakerFamily (g.Qs v.1 h) (2 * n) (Φs v.1 h)) (o : E.Ω),
        Φs v.1 h = (g.Qs v.1 h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ (g.Qs v.1 h).Bv (Φs v.1 h) (E.τ₁ o) (E.τ₂ o) (b v)) ∧
      B = ∏ v : W.S, b v

def SchurS : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → σ₁.IsDual σ₂ →
    (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) →
    Q.Dist σ₁ σ₂ ∧ ∃ b : ℝ, 0 < b ∧ ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b ∧ ∀ b' : ℂ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b' → b' = b

def MassId : Prop := SysCen → SpanLoc → SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar → In → Tree → SatakeG → LocalWhittakerBounds → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ S : Sys T Tw n gc g κ O, ∃ c : ℂ, ∀ i τ (π : Form k) (B : ℝ), Match T gc Tw n i τ π → IsLocalFactorProduct S i B →
      massOf S i τ * deriv (AsC (W0 T Tw n gc) (-1) π) 0 = c * B

def BvS : Prop := SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar → In → Tree → SatakeG → LocalWhittakerBounds → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ S : Sys T Tw n gc g κ O, let W := W0 T Tw n gc
      (∀ i, ∃ B, IsLocalFactorProduct S i B) ∧ ∃ C : ℝ, 0 < C ∧ ∀ i B, IsLocalFactorProduct S i B →
        C⁻¹ * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ≤ B ∧ B ≤ C * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ))

def XSchur : Prop := SchurS
def XId : Prop := MassId
def XBv : Prop := SpanLoc → BvS
def J3 : Prop := SysCen → SpanLoc → MassId → BvS → SchurS → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → Lift → AsPos → NMassN
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
