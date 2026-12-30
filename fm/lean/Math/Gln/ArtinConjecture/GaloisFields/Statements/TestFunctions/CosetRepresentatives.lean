import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemPieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ComparisonMaximalCompact
open ArtinGalois.AutomorphicHeckeAnalysis.Sx
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def ComparisonOutsideSplitCompact : Prop := AdelicConjugationCompatible → ConjugationOnAdelicComponents → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (n : ℕ)
  (v : (places k).V) (h : (places k).split v),
  ∃ ι : GL (Fin (2 * n + 1)) ((conjOf (g.Qs v h).w).adicCompletion k) ≃* GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k),
    (∀ (a : Fin (2 * n + 1) → ℂ) x, sphericalHeckeEigenvalue₂ (conjOf (g.Qs v h).w) a (ι.symm x) = sphericalHeckeEigenvalue₂ (g.Qs v h).w a x) ∧
    (∀ t₁ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K, t₁.val.IsDiag → ∃ tv : RamanujanSelberg.G k (2 * n + 1),
      (∀ w ∉ above v, cpt w tv = 1) ∧ (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
      cpt (g.Qs v h).w tv = t₁ ∧ ι (cpt (conjOf (g.Qs v h).w) tv) = t₁ ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧
      (t₁ = 1 → ∀ w, cpt w tv = 1)) ∧
    (∀ (t : RamanujanSelberg.G k (2 * n + 1)) (t₁ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K) (c : ℂ)
      (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ),
      cpt (g.Qs v h).w t = t₁ → ι (cpt (conjOf (g.Qs v h).w) t) = t₁ →
      ∀ ω : (g.Qs v h).x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω →
      (∀ s, Φ0 s = c * if hz : ∃ z : (g.Qs v h).x.Kˣ,
        IsPrincipalCongruent ((z : (g.Qs v h).x.K)⁻¹ • ((t₁⁻¹ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K).val * s * t₁.val)) 0
        then (ω hz.choose : ℂ) else 0) →
      ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val = c) ∧
        (Φ0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
          cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
          cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
    ∀ (t : RamanujanSelberg.G k (2 * n + 1)) (Φ0 Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ),
      (∀ B a y, SplitLocalBounds Φν B a y → LocalFactorBounds n g (fun s => Φν (cpt (g.Qs v h).w s).val) v B a y) ∧
      (∀ r b, CornerLoc Φ0 r b → CornerInv n g (fun s => Φ0 (cpt (g.Qs v h).w s).val) v r b) ∧
      ((∀ s, IsPrincipalCongruent s 0 → Φν s = 1) → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φν (cpt (g.Qs v h).w s).val = 1) ∧
      ((∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K), x₁ ∈ RamanujanSelberg.KO (g.Qs v h).w _ → x₂ ∈ RamanujanSelberg.KO (g.Qs v h).w _ →
          Φ0 ((cpt (g.Qs v h).w t * x₁ * (cpt (g.Qs v h).w t)⁻¹).val⁻¹ * s *
            (ι (cpt (conjOf (g.Qs v h).w) t) * x₂ * (ι (cpt (conjOf (g.Qs v h).w) t))⁻¹).val) = Φ0 s) →
        ∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
          Φ0 (cpt (g.Qs v h).w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ0 (cpt (g.Qs v h).w s).val) ∧
      ((∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K), x₁ ∈ RamanujanSelberg.KO (g.Qs v h).w _ → x₂ ∈ RamanujanSelberg.KO (g.Qs v h).w _ →
          Φ0 ((cpt (g.Qs v h).w t * x₁ * (cpt (g.Qs v h).w t)⁻¹).val⁻¹ * s *
            (ι (cpt (conjOf (g.Qs v h).w) t) * x₂ * (ι (cpt (conjOf (g.Qs v h).w) t))⁻¹).val) = Φ0 s) →
      ∀ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k))),
        (∀ s, Φν s = ∑ j, c j * (l j).foldr (fun p F => hkS (g.Qs v h).w p F)
          (fun x => Φ0 ((x.1 * (cpt (g.Qs v h).w t)⁻¹).val⁻¹ * s * (x.2 * (ι (cpt (conjOf (g.Qs v h).w) t))⁻¹).val))
          (cpt (g.Qs v h).w t, ι (cpt (conjOf (g.Qs v h).w) t))) →
        ∀ s, g.InAdelicSymmetricSpace s → Φν (cpt (g.Qs v h).w s).val = ∑ j, c j * ((l j).map (splitPlaceHeckeOperators (g.Qs v h).w ι)).foldr
          (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ0 (cpt (g.Qs v h).w (g.act s (x * t⁻¹))).val) t)
end ArtinGalois.AutomorphicHeckeAnalysis.ComparisonMaximalCompact

namespace ArtinGalois.AutomorphicHeckeAnalysis.Sy3
def ComparisonCompactOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.ComparisonMaximalCompact.ComparisonOutsideSplitCompact
end ArtinGalois.AutomorphicHeckeAnalysis.Sy3
