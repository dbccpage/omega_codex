import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.LocalConjugateSelfDual
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

def PerLin {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
    {m : ℕ} (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) : Prop :=
  ∀ W ∈ σ₁.Wh Q.D.ψ, ∀ W' ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ W₂' ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ c : ℂ,
    Q.per (W + c • W') W₂ = Q.per W W₂ + c * Q.per W' W₂ ∧ Q.per W (W₂ + c • W₂') = Q.per W W₂ + c * Q.per W W₂'

def ThLoc2 : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU →
  ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, ∀ (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j,
      ∀ (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
        (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
      (∀ s, g.InAdelicSymmetricSpace s → S.Φf i 0 s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val
        else Φi v h (cpt (g.Qi v h).w s).val) →
      ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
        ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) →
          (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
          (∀ o, (g.Qs v h).Dist (E.τ₁ o) (E.τ₂ o)) →
          (∀ o, PerLin (g.Qs v h) (E.τ₁ o) (E.τ₂ o)) →
          (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)) →
          ∀ o, ArtinGalois.Aut.Loc (g.Qs v h).w (φ j) (E.τ₁ o) ∧
            ∃ σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (2 * n + 1),
              ArtinGalois.Aut.Loc (conjOf (g.Qs v h).w) (φ j) σb ∧ ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb (E.τ₂ o)

def Sep : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (J : ℕ)
    (φ : Fin J → RamanujanSelberg.G k N → ℂ) (a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ), EigDec Sg F J φ a →
  ∀ u ∈ Sg, ∀ l : List (ℂ × GL (Fin N) (u.adicCompletion k)),
    (∀ x : RamanujanSelberg.G k N, (l.map fun p => p.1 * F (x * RamanujanSelberg.finitePlaceEmbedding u p.2)).sum = 0) →
    ∀ j (x : RamanujanSelberg.G k N), (l.map fun p => p.1 * φ j (x * RamanujanSelberg.finitePlaceEmbedding u p.2)).sum = 0

def ComponentOfIntertwiner : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (u : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf u) N) (a₀ : σ.V)
    (ψ : RamanujanSelberg.G k N → ℂ), ArtinGalois.Aut.Sph ψ → RamanujanSelberg.IsCuspForm ψ →
  (∀ l : List (ℂ × (LocalCorrespondence.lf u).G N), (l.map fun p => p.1 • σ.π p.2 a₀).sum = 0 →
    ∀ x : RamanujanSelberg.G k N, (l.map fun p => p.1 * ψ (x * RamanujanSelberg.finitePlaceEmbedding u p.2)).sum = 0) →
  ArtinGalois.Aut.Loc u ψ σ

def ThetaTranslatesAtPlace : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU →
  ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i,
      ∀ (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
        (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
      (∀ s, g.InAdelicSymmetricSpace s → S.Φf i 0 s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val
        else Φi v h (cpt (g.Qi v h).w s).val) →
      ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
        ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) →
          (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
          (∀ o, (g.Qs v h).Dist (E.τ₁ o) (E.τ₂ o)) →
          (∀ o, PerLin (g.Qs v h) (E.τ₁ o) (E.τ₂ o)) →
          (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)) →
          ∀ o, ∃ a₀ : (E.τ₁ o).V, ∀ l : List (ℂ × (LocalCorrespondence.lf (g.Qs v h).w).G (2 * n + 1)),
            (l.map fun p => p.1 • (E.τ₁ o).π p.2 a₀).sum = 0 →
            ∀ x : RamanujanSelberg.G k (2 * n + 1), (l.map fun p => p.1 * g.θ (S.Φ i 0) (x * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w p.2 * t⁻¹)).sum = 0

def KernelConjPlaceTranslation : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU →
  ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i,
      ∀ (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
        (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
      (∀ s, g.InAdelicSymmetricSpace s → S.Φf i 0 s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val
        else Φi v h (cpt (g.Qi v h).w s).val) →
      ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
        ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) →
          (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
          (∀ o, (g.Qs v h).Dist (E.τ₁ o) (E.τ₂ o)) →
          (∀ o, PerLin (g.Qs v h) (E.τ₁ o) (E.τ₂ o)) →
          (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)) →
          ∀ o, ∃ (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (2 * n + 1)) (b₀ : σb.V), ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb (E.τ₂ o) ∧
            ∀ l : List (ℂ × (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).G (2 * n + 1)),
            (l.map fun p => p.1 • σb.π p.2 b₀).sum = 0 →
            ∀ x : RamanujanSelberg.G k (2 * n + 1), (l.map fun p => p.1 * g.θ (S.Φ i 0) (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) p.2 * t⁻¹)).sum = 0

def ThLoc2J : Prop := Sep → ComponentOfIntertwiner → ThetaTranslatesAtPlace → KernelConjPlaceTranslation → ThLoc2

end ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished
