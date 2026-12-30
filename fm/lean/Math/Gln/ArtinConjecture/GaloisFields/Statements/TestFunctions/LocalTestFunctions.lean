import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.UniformSizeExponent
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sx
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def DeepS4 : Prop := ∀ m : ℕ, Odd (m + 1) → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧
      Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧ (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∀ (r : ℕ) (hr : r ≤ m + 1), 1 ≤ r → 2 * r < m + 1 →
        ‖ArtinGalois.KA.lowMinor s r hr‖ * ‖ArtinGalois.KA.lowMinor s⁻¹ r hr‖ ≤ C * (Q.y.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.K, z ≠ 0 ∧ ∀ a b : Fin (m + 1),
        ‖z * s a b‖ ≤ C * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) ∧
        ‖z⁻¹ * s⁻¹ a b‖ ≤ C * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) ∧
      (∀ (x s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ a b : Fin (m + 1),
        ‖(x - 1) a b‖ ≤ C⁻¹ * (Q.x.q : ℝ) ^ (-(e : ℝ)) * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val))) →
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (x * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧ Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * x) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s) ∧
      ∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → ‖Q.SplitTestFunctionOfWhittaker W₁ W₂ s‖ ≤ C * (Q.x.q : ℝ) ^ (O * e)

def LocTestSdP2 : Prop := LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → DeepS4 →
  ∀ m : ℕ, Odd (m + 1) → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C : ℝ, ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → (∀ z, ‖(ω z : ℂ)‖ = 1) → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Q.SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C * (Q.x.q : ℝ) ^ (O * e) ∧
        (a : ℝ) ≤ O * e + C ∧ (∀ r, y r ≤ C * (Q.x.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))) ∧
        (∀ r, 2 * r < m + 1 → CornerLoc (Q.SplitTestFunctionOfWhittaker W₁ W₂) r (r * e + ⌈C⌉₊)) ∧
        ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.Kˣ, ∀ a b : Fin (m + 1),
          ‖((z : Q.x.K) • s) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
          ‖((z : Q.x.K)⁻¹ • s⁻¹) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val))

def LocalTestFunctionFinitePlaces : Prop := LocalWhittakerBounds₂ → ∀ m : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)), σ₁.SC → σ₁.Generic → σ₂.Generic → Q.Dist σ₁ σ₂ →
  ∃ C : ℝ, ∀ (χ : Q.x.Kˣ →* ℂˣ) (σ₁' σ₂' : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ → σ₁.IsDetCharacterTwist χ σ₁' →
    σ₂.IsDetCharacterTwist χ⁻¹ σ₂' → σ₂'.IsCentralCharacter ω → (∀ z, ‖(ω z : ℂ)‖ = 1) →
    ∃ W₁ ∈ σ₁'.Wh Q.D.ψ, ∃ W₂ ∈ σ₂'.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Q.SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C ∧ (a : ℝ) ≤ C ∧ (∀ r, y r ≤ C) ∧
        ∀ r, 2 * r < m + 1 → CornerLoc (Q.SplitTestFunctionOfWhittaker W₁ W₂) r ⌈C⌉₊

def MemberLocalComponents : Prop := In → Tree → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.EllipticPrimeRank.E1 →
  ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
  ∃ (M : ℕ) (τ0 : Fin M → LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1) × LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)),
    (∀ j, (τ0 j).1.SC ∧ (τ0 j).1.Generic ∧ (τ0 j).2.Generic ∧ (g.Qs v h).Dist (τ0 j).1 (τ0 j).2) ∧
    ∀ i : ArtinGalois.PW.Fam Tw, ∃ σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1),
      (∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁) ∧
      σ₁.Generic ∧ σ₂.Generic ∧ (g.Qs v h).Dist σ₁ σ₂ ∧ σ₁.IsDual σ₂ ∧ (∃ ω, σ₂.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
      (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
        (r (g.Qs v h).x (2 * n + 1) σ₁).IsTemperedParameter ∧ (r (g.Qs v h).x (2 * n + 1) σ₂).IsTemperedParameter) ∧
      (v.1 ∈ Tw.Sd → ArtinGalois.EllipticPrimeRank.Ell i.1 σ₁) ∧
      (v.1 ∉ Tw.Sd → σ₁.SC ∧ ∃ (j : Fin M) (χ : (g.Qs v h).x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ ∧ (τ0 j).1.IsDetCharacterTwist χ σ₁ ∧
        (τ0 j).2.IsDetCharacterTwist χ⁻¹ σ₂)

def LocalOutsideSplitCentral : Prop := LocalWhittakerBounds₂ → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ∀ n : ℕ, 1 ≤ n → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (sp : Prop), sp → ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ →
  hμ.IsMulLeftInvariant →
  ∃ (C : ℝ) (t₁ : GL (Fin (2 * n + 1)) Q.x.K), t₁.val.IsDiag ∧ (SplitAdditiveCharactersUnramified G Q → C = 1 ∧ t₁ = 1) ∧ ∀ ζ : Circle,
  ∃ (c : ℂ) (Φ : ((Bool × ℕ+) →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ), c ≠ 0 ∧ (SplitAdditiveCharactersUnramified G Q → c = 1) ∧
    (∃ ω : Q.x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω ∧ (ω Q.D.ϖ : ℂ) = ((ζ : ℂ) ^ (2 * n + 1))⁻¹ ∧ ∀ s, Φ 0 s = c *
      if h : ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ((t₁⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * s * t₁.val)) 0
      then (ω h.choose : ℂ) else 0) ∧ ∀ ν,
      (∃ (ω : _) (E : SplitWhittakerFamily Q (2 * n) (Φ ν)), Q.Test ω (Φ ν) ∧ IsUniformSplitFamily E ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
        ∃ p : E.Ω → grp n sp, Measurable p ∧ E.μ.map p = hμ ∧ ∀ o, E.f o = locMono n sp ζ ν (p o) ∧
          IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((ζ : ℂ) • (p o).val.val) ^ m).trace) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Φ ν) B a y ∧ B ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧
        (Q.x.q : ℝ) ^ a ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧ ∀ r, y r ≤ C * locLen Q.x.q ν) ∧
      (SplitAdditiveCharactersUnramified G Q → ν = 0 → ∀ s, IsPrincipalCongruent s 0 → Φ ν s = 1) ∧
      (∀ r ≤ n, CornerLoc (Φ 0) r (if SplitAdditiveCharactersUnramified G Q then 0 else ⌈C⌉₊)) ∧
      (∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) Q.x.K), x₁ ∈ RamanujanSelberg.KO Q.w _ → x₂ ∈ RamanujanSelberg.KO Q.w _ →
        Φ 0 ((t₁ * x₁ * t₁⁻¹).val⁻¹ * s * (t₁ * x₂ * t₁⁻¹).val) = Φ 0 s) ∧
      ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
        (∀ a₁ a₂ : Fin (2 * n + 1) → ℂ, (∀ b, a₁ b ≠ 0) → (∀ b, a₂ b ≠ 0) →
          ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ Q.w (if p.1 then a₂ else a₁) p.2).prod = symMono sp a₁ a₂ ν) ∧
        ∀ s, Φ ν s = ∑ j, c j * (l j).foldr (fun p F => hkS Q.w p F)
          (fun x => Φ 0 ((x.1 * t₁⁻¹).val⁻¹ * s * (x.2 * t₁⁻¹).val)) (t₁, t₁)

def ComparisonOutsideSplitCentral : Prop := AdelicConjugationCompatible → ConjugationOnAdelicComponents → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (n : ℕ)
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
      ∀ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k))),
        (∀ s, Φν s = ∑ j, c j * (l j).foldr (fun p F => hkS (g.Qs v h).w p F)
          (fun x => Φ0 ((x.1 * (cpt (g.Qs v h).w t)⁻¹).val⁻¹ * s * (x.2 * (ι (cpt (conjOf (g.Qs v h).w) t))⁻¹).val))
          (cpt (g.Qs v h).w t, ι (cpt (conjOf (g.Qs v h).w) t))) →
        ∀ s, g.InAdelicSymmetricSpace s → Φν (cpt (g.Qs v h).w s).val = ∑ j, c j * ((l j).map (splitPlaceHeckeOperators (g.Qs v h).w ι)).foldr
          (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ0 (cpt (g.Qs v h).w (g.act s (x * t⁻¹))).val) t

def YSd : Prop := (ArtinGalois.EllipticWhittakerLocal.DeepTestFunctionUniformSize → DeepS4) ∧ LocTestSdP2
def YSf : Prop := LocalTestFunctionFinitePlaces
def MemberLocalComponentsClaim : Prop := MemberLocalComponents
def LocalOutsideSplitCentralClaim : Prop := LocalOutsideSplitCentral
def SystemOfLocalTestFunctions : Prop := LocalOutsideSplitCentral → SphericalTranslateInertOutsideS → LocTestSdP2 → DeepS4 → LocalTestFunctionFinitePlaces → MemberLocalComponents → GFactP → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod →
  ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeLemmaOfInputs.EllPar →
  ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 →
  ArtinGalois.AsaiFamilyMasses.AsaiContinuation → ArtinGalois.AutomorphicHeckeAnalysis.L10.SysEx4
end ArtinGalois.AutomorphicHeckeAnalysis.Sx
