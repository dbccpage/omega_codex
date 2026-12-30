import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sp
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

def TOk {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (t : RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  (∀ w ∈ Tw.S, cpt w t = 1) ∧ (∀ a b, (t.val a b).1 = if a = b then 1 else 0) ∧ ∀ i,
    ∀ s, g.InAdelicSymmetricSpace s → ∀ w ∉ Tw.S, ∀ x ∈ RamanujanSelberg.KO w _, S.Φf i 0 (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹)) = S.Φf i 0 s

def hw {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (Θ : RamanujanSelberg.G k N → ℂ) (t : RamanujanSelberg.G k N)
    (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) (y : RamanujanSelberg.G k N) : ℂ :=
  l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Θ (y * x * t⁻¹)) t

def Adm {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) : Prop :=
  (F = 0 ∨ RamanujanSelberg.IsCuspForm F) ∧ (∀ w ∉ Sg, ∀ x ∈ RamanujanSelberg.KO w N, ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g) ∧
  (∀ w ∈ Sg, IsOpen {x : GL (Fin N) (w.adicCompletion k) | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g}) ∧
  ∀ τ : k →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ F l

def EigDec {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (J : ℕ)
    (φ : Fin J → RamanujanSelberg.G k N → ℂ) (a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ) : Prop :=
  (∀ z, F z = ∑ j, φ j z) ∧ (∀ j, RamanujanSelberg.IsCuspForm (φ j)) ∧ (∀ j, ∀ w ∉ Sg, RamanujanSelberg.Sat w (φ j) (a j w)) ∧
  ∀ j j', j ≠ j' → ∃ w ∉ Sg, a j w ≠ a j' w

def ThC : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i,
      (∀ z, Summable (fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => S.Φ i 0 (g.act s.out.1.1 z))) ∧
      (∀ l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k)), (∀ p ∈ l, p.1 ∉ Tw.S) →
        MeasureTheory.IntegrableOn (fun u : AdelicUpperUnipotent k (2 * n + 1) => hw (g.θ (S.Φ i 0)) t l (u.1 * 1) * ((g.Z _).χ u.1)⁻¹)
          (g.Z _).DU (g.Z _).μU)

def ThetaTranslateAdmissible : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, Adm Tw.S fun z => g.θ (S.Φ i 0) (z * t⁻¹)

def ThetaTranslateCuspidal : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i,
      ((fun z => g.θ (S.Φ i 0) (z * t⁻¹)) = 0 ∨ RamanujanSelberg.IsCuspForm fun z => g.θ (S.Φ i 0) (z * t⁻¹)) ∧
      (∀ w ∈ Tw.S, IsOpen {x : GL (Fin (2 * n + 1)) (w.adicCompletion k) |
        ∀ y, g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = g.θ (S.Φ i 0) (y * t⁻¹)}) ∧
      ∀ τ : k →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) l

def CuspFormFiniteEigenSum : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ), 0 < N → Adm Sg F →
  ∃ J φ a, EigDec Sg F J φ a

def ThetaComponentMemFamily : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j, (fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => a j w.1) ∈ i.2.1

def FiniteEigenSumInput : Prop := CuspFormFiniteEigenSum
def ComponentMemFamilyInput : Prop := ThetaComponentMemFamily
def XThC : Prop := ThC
def J : Prop := FiniteEigenSumInput → ComponentMemFamilyInput → XThC → ArtinGalois.BaseChangeLemmaOfInputs.SpectralSideOfCentralCharacter
end ArtinGalois.AutomorphicHeckeAnalysis.Sp
