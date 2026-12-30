import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.HolomorphicSections
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentPolynomials
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.ZetaIntegralUntwisting
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.PureTensors
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def LocalSiegelHeight (x : LocalEvenUnitary n v) : ℝ := Classical.epsilon fun r => ∃ a b, ∃ k ∈ EvenUnitaryIntegralPoints n v, x = mH a * nH b * k ∧ r = abA a
def δHi (μ : LocalCocharacter n v) : ℝ := ∏ w, ∏ i : Fin n, qv w.1 ^ ((2 * ((n : ℤ) - i) - 1) * μ w i)
def Cst (n : ℕ) : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) ^ (n * n + n) * (1 / 2) ^ m
def inverseGenericCharacter (ψ : Psi v) (x : LocalOddUnitary n v) : ℂ := (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹
variable (n v) in
def IwasawaProperties : Prop := (∀ a : LocalSiegelLevi n v, ∃ u μ, ∃ k ∈ SemilocalIntegralGL (Fin n) v, UniT u ∧ a = u * tA μ * k) ∧
  (∀ x : LocalEvenUnitary n v, ∃ a b, ∃ k ∈ EvenUnitaryIntegralPoints n v, x = mH a * nH b * k) ∧
  (∀ g : LocalOddUnitary n v, ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∃ μ ε, ∃ k ∈ OddUnitaryIntegralPoints n v, g = x * mG (tA μ) * anisotropicDiagonalElement ε * k) ∧
  (∀ a b, ∀ k ∈ EvenUnitaryIntegralPoints n v, LocalSiegelHeight (mH a * nH b * k) = abA a) ∧
  ∀ f : LocalEvenUnitary n v → ℂ, IsLocallyConstant f → (∀ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ h, f (x * h) = f h) →
    doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) f = (∑' μ : LocalCocharacter n v, ENNReal.ofReal (δHi μ) *
      ∫⁻ k : EvenUnitaryIntegralPoints n v, ‖f (mH (tA μ) * k.1)‖ₑ ∂normalizedHaar _ Set.univ) ∧
    doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) f = (∑' μ : LocalCocharacter n v, (δHi μ : ℂ) * ∫ k : EvenUnitaryIntegralPoints n v, f (mH (tA μ) * k.1) ∂normalizedHaar _ Set.univ) ∧
    ∀ h, doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (rt h f) = doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) f ∧
      (doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) f < ⊤ → doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (rt h f) = doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) f)
variable (n) (ψ : Psi v)
def UniqueWhittakerFunctional : Prop := LocalHarmonicAnalysis.LocalWhittakerUniqueness (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) (inverseGenericCharacter ψ)
def StSphOne : Prop := Odd ψ → LocalHarmonicAnalysis.SphOne (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) (inverseGenericCharacter ψ) (OddUnitaryIntegralPoints n v) ∧
  ∀ 𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ), LocalHarmonicAnalysis.IsWhittakerModel (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) (inverseGenericCharacter ψ) 𝒲 → ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲,
    IsNormalizedSphericalOddUnitary W → IsNormalizedSphericalOddUnitary W' → W = W'
def UnitaryCasselmanShalika : Prop := Odd ψ → ∀ 𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ), IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲, IsNormalizedSphericalOddUnitary W →
  (¬ Split v → ∃ z, AutomorphicRepresentationsGL.Sp.SubFn (unramifiedPrincipalSeriesInert v z) 𝒲 ∧ UnitaryCasselmanShalikaFormula (fun _ => uEig z) W) ∧
  (Split v → ∀ ρ α, IsIsomorphicViaPlace (chosenPlaceAbove₂ v) 𝒲 ρ → AutomorphicRepresentationsGL.HeckeM ρ α →
    UnitaryCasselmanShalikaFormula (fun w a => open Classical in if w = chosenPlaceAbove₂ v then α a else (α a)⁻¹) W)
variable {n}
structure IsAdmissibleWhittakerSpace (P : Submodule ℂ (FnL n v)) : Prop where
  rinv : IsRightInvariantSpace P
  sm : ∀ W ∈ P, FSmooth W
  wh : ∀ W ∈ P, WhL ψ W
  adm : ∀ J : Subgroup (LocalSiegelLevi n v), IsOpen (J : Set (LocalSiegelLevi n v)) →
    ∃ X : Submodule ℂ (FnL n v), FiniteDimensional ℂ X ∧ ∀ W ∈ P, (∀ j ∈ J, rt j W = W) → W ∈ X
  uniq : ∀ lam : FnL n v →ₗ[ℂ] ℂ, (∀ u, UniT u → ∀ W ∈ P, lam (rt u W) = semilocalAddChar₂ ψ (supA u.val) * lam W) →
    ∃ c : ℂ, ∀ W ∈ P, lam W = c * W 1
  ne : P ≠ ⊥
  fg : ∃ S : Finset (FnL n v), Submodule.span ℂ {W | ∃ a, ∃ W' ∈ S, W = rt a W'} = P
variable (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉)
def boolSignComplex (du : Bool) : ℂ := if du then -1 else 1
def sgn (du : Bool) (z : ZZ 𝔉) : ZZ 𝔉 := if du then -z else z
structure FlatWhittakerFamilyProperties (du : Bool) : Prop where
  good : ∀ z, IsAdmissibleWhittakerSpace ψ (WhittakerModelOverPlaces 𝔉 ψ du z)
  mem : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∀ z, F z ∈ WhittakerModelOverPlaces 𝔉 ψ du z
  surj : ∀ z, ∀ W ∈ WhittakerModelOverPlaces 𝔉 ψ du z, ∃ F ∈ flatWhittakerFamilies 𝔉 Λ du, F z = W
  compact_stable : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∀ k ∈ SemilocalIntegralGL (Fin n) v, (fun z => rt k (F z)) ∈ flatWhittakerFamilies 𝔉 Λ du
  lev : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, IsOpen {h | ∀ z, rt h (F z) = F z}
  adm : ∀ J : Subgroup (LocalSiegelLevi n v), IsOpen (J : Set (LocalSiegelLevi n v)) → ∃ X : Submodule ℂ (ZZ 𝔉 → FnL n v),
    FiniteDimensional ℂ X ∧ ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, (∀ z, ∀ j ∈ J, rt j (F z) = F z) → F ∈ X
  lau : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∀ a, LocalFactorsTheory.Laurent (residueCardAbove v) fun z => F z a
  line : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∀ z (s : ℂ) a, F (fun j => z j + s) a = (abA a : ℂ) ^ (boolSignComplex du * s) * F z a
  tr : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∀ a, ∃ (m : ℕ) (ρ : Fin m → ZZ 𝔉 → ℂ) (F' : Fin m → ZZ 𝔉 → FnL n v),
    (∀ l, LocalFactorsTheory.Laurent (residueCardAbove v) (ρ l) ∧ F' l ∈ flatWhittakerFamilies 𝔉 Λ du ∧
      ∀ z (s : ℂ), ρ l (fun j => z j + s) = (abA a : ℂ) ^ (boolSignComplex du * s) * ρ l z) ∧ ∀ z, rt a (F z) = ∑ l, ρ l z • F' l z
  dual : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, (fun z => dualWhittakerFunction₂ (F z)) ∈ flatWhittakerFamilies 𝔉 Λ (!du)
  bd : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∀ B : ℝ, ∃ C c D, ∀ z : ZZ 𝔉, (∀ j, |(z j).re| ≤ B) → SemilocalWhittakerBound B C c D (F z)
  shift : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∀ w : Ov v, cP w.1 ≠ w.1 → ∀ z (y : ℂ) a, F (shift 𝔉 w y z) a =
    ((‖(gw w a).val.det‖ / ‖(gw (cO w) a).val.det‖ : ℝ) : ℂ) ^ y * F z a
def StFlat : Prop := (∃ Λ, IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) ∧ ∀ Λ, IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → ∀ du, FlatWhittakerFamilyProperties ψ 𝔉 Λ du
def yS (du : Bool) (χ z : ZZ 𝔉) : Ov v → Fin n → ℂ := if du then yD (yV 𝔉 χ z) else yV 𝔉 χ z
def CasselmanShalikaFamilies : Prop := Odd ψ → (∀ y (W : FnL n v), (∀ w i, y w i ≠ 0) → IsTensorCasselmanShalika ψ y W → W 1 = 1 ∧ WhL ψ W ∧
    (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) ∧ IsTensorCasselmanShalika ψ (yD y) (dualWhittakerFunction₂ W) ∧ dualWhittakerFunction₂ (dualWhittakerFunction₂ W) = W ∧
    ∀ b0, (∀ w i, ‖y w i‖ ≤ qv w.1 ^ b0 ∧ ‖y w i‖⁻¹ ≤ qv w.1 ^ b0) → SemilocalWhittakerBound b0 1 0 (n * (n - 1)) W) ∧
  (IsUnramifiedFamily 𝔉 → (∃ χ, IsSat 𝔉 χ ∧ ∀ j, ‖χ j‖ = 1) ∧ ∀ χ Λ, IsSat 𝔉 χ → IsJacquetFunctionalOverPlaces 𝔉 ψ Λ →
    ∃ (W : ZZ 𝔉 → FnL n v) (lam : ZZ 𝔉 → ℂ), (∀ z, IsTensorCasselmanShalika ψ (yV 𝔉 χ z) (W z)) ∧ (∀ a, LocalFactorsTheory.Laurent (residueCardAbove v) fun z => W z a) ∧
      (∀ z (s : ℂ) a, W (fun j => z j + s) a = (abA a : ℂ) ^ s * W z a) ∧
      LocalFactorsTheory.Laurent (residueCardAbove v) lam ∧ lam ≠ 0 ∧ (fun z => lam z • W z) ∈ flatWhittakerFamilies 𝔉 Λ false ∧
      (∀ F ∈ flatWhittakerFamilies 𝔉 Λ false, (∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (F z) = F z) → ∃ c : ℂ, F = fun z => (c * lam z) • W z) ∧
      ∀ z, (∀ w, Antitone fun i => (zc z w i).re) → W z ∈ WhittakerModelOverPlaces 𝔉 ψ false z ∧
        Submodule.span ℂ (Set.range fun a => rt a (W z)) = WhittakerModelOverPlaces 𝔉 ψ false z)
structure FlatSectionProperties (du : Bool) : Prop where
  ext : ∀ z₀ G, IsSec (WhittakerModelOverPlaces 𝔉 ψ du z₀) 0 G → ∃ f, FlatSec 𝔉 Λ du f ∧ f z₀ = G
  mem : ∀ f, FlatSec 𝔉 Λ du f → ∀ z, IsSec (WhittakerModelOverPlaces 𝔉 ψ du z) 0 (f z)
  line : ∀ f, FlatSec 𝔉 Λ du f → ∀ z (s : ℂ), IsSec (WhittakerModelOverPlaces 𝔉 ψ du z) (boolSignComplex du * s)
      (fun x => (LocalSiegelHeight x : ℂ) ^ (boolSignComplex du * s) • f z x) ∧ ∀ a b, ∀ k ∈ EvenUnitaryIntegralPoints n v, ∀ g,
    f (fun j => z j + s) (mH a * nH b * k) g = (abA (g * a) : ℂ) ^ (boolSignComplex du * s) * f z (mH a * nH b * k) g
  lau : ∀ f, FlatSec 𝔉 Λ du f → ∀ x a, LocalFactorsTheory.Laurent (residueCardAbove v) fun z => f z x a
  tr : ∀ f, FlatSec 𝔉 Λ du f → ∀ x, ∃ (m : ℕ) (ρ : Fin m → ZZ 𝔉 → ℂ) (f' : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
    (∀ l, LocalFactorsTheory.Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ du (f' l)) ∧ ∀ z, rt x (f z) = ∑ l, ρ l z • f' l z
  adm : ∀ J : Subgroup (LocalEvenUnitary n v), IsOpen (J : Set (LocalEvenUnitary n v)) → ∃ X : Submodule ℂ (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
    FiniteDimensional ℂ X ∧ ∀ f, FlatSec 𝔉 Λ du f → (∀ z, ∀ j ∈ J, rt j (f z) = f z) → f ∈ X
  opn : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∃ f, FlatSec 𝔉 Λ du f ∧
    (∀ z (b : Skew n (SemilocalCompletion v)), f z ((w0 n _)⁻¹ * nH b) = open Classical in if ∀ i j, ‖b.1 i j‖ ≤ 1 then F z else 0) ∧
    ∀ z x, f z x ≠ 0 → ∃ a b β, (∀ i j, ‖β.1 i j‖ ≤ 1) ∧ x = mH a * nH b * wH n _ * nH β
  sph : ∀ W : FnL n v, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) → ∃! f, IsSph W f
def StSec : Prop := ∀ Λ, (∀ du, FlatWhittakerFamilyProperties ψ 𝔉 Λ du) → ∀ du, FlatSectionProperties ψ 𝔉 Λ du
def FlatFamilyAndSectionProperties : Prop := ∀ du, FlatWhittakerFamilyProperties ψ 𝔉 Λ du ∧ FlatSectionProperties ψ 𝔉 Λ du
def StRat : Prop := ∀ Λ, FlatFamilyAndSectionProperties ψ 𝔉 Λ → ∀ du f, FlatSec 𝔉 Λ du f → ∃ D m, ∃ (ρ : Fin m → ZZ 𝔉 → ℂ), ∃ f', IsIntertwiningExpansion₂ 𝔉 Λ du f D ρ f'
def SphericalIntertwiningFactor : Prop := Odd ψ → IsUnramifiedFamily 𝔉 → ∀ χ, IsSat 𝔉 χ → (∀ j, ‖χ j‖ = 1) → ∀ du, ∃ mn md : ZZ 𝔉 → ℂ,
  LocalFactorsTheory.Laurent (residueCardAbove v) mn ∧ LocalFactorsTheory.Laurent (residueCardAbove v) md ∧ mn ≠ 0 ∧ NonzeroOnDiagonalLines md ∧
  (Split v → ∀ z, mn z = invAsaiLValueAtOne (yS 𝔉 du χ z) ∧
    md z = ∏ i, ∏ j, (1 - yS 𝔉 du χ z (chosenPlaceAbove₂ v) i * yS 𝔉 du χ z (cO (chosenPlaceAbove₂ v)) j)) ∧
  ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ W f f',
    IsTensorCasselmanShalika ψ (yS 𝔉 du χ fun j => z₀ j + s) W → IsSph W f → IsSph (dualWhittakerFunction₂ W) f' → ∀ x a,
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) ∧
    md (fun j => z₀ j + s) * SiegelIntertwiningIntegral f x a = mn (fun j => z₀ j + s) * f' x a
variable (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ))
def cumulativeCocharacter (c : ℕ) (a : Ov v → Fin n → ℕ) : LocalCocharacter n v := fun w => cumulativeExponent c (a w)
def matrixPowerProduct {D : ℕ} (U : Ov v → Fin n → Matrix (Fin D) (Fin D) ℂ) (a : Ov v → Fin n → ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  ((Finset.univ : Finset (Ov v)).toList.map fun w => (List.ofFn fun i => U w i ^ a w i).prod).prod
def StMatG : Prop := ∀ θ, IsUnitaryWhittakerModel ψ 𝒲 → OddUnitaryExponentBound 𝒲 θ → ∀ W ∈ 𝒲,
  (∃ c0 : ℕ, ∀ c ≥ c0, ∃ (D : ℕ) (U : Ov v → Fin n → Matrix (Fin D) (Fin D) ℂ) (l : Fin D → ℂ)
    (u : EvenUnitaryIntegralPoints n v → Fin D → ℂ), IsLocallyConstant u ∧
    (∀ w i, ∀ e ∈ spectrum ℂ (U w i), ‖e‖ ≤ δG (omV w n (i + 1)) * qv w.1 ^ (((i : ℕ) + 1 : ℝ) * θ)) ∧
    ∀ k : EvenUnitaryIntegralPoints n v, (∀ a, W (emb (mH (tA (cumulativeCocharacter c a)) * k.1)) = l ⬝ᵥ matrixPowerProduct U a *ᵥ u k) ∧
      ∀ μ, (∀ a, μ ≠ cumulativeCocharacter c a) → W (emb (mH (tA μ) * k.1)) = 0) ∧
  ∃ (C : ℝ) (c : ℤ) (D : ℕ), ∀ μ, ∀ k ∈ EvenUnitaryIntegralPoints n v,
    (W (emb (mH (tA μ) * k)) ≠ 0 → ∀ w, -c ≤ lastZ (μ w) ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → μ w j - c ≤ μ w i) ∧
    ‖W (emb (mH (tA μ) * k))‖ ≤ C * δG μ * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) * (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ D
def StMatL : Prop := ∀ Λ, IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → ∀ du, ∀ F ∈ flatWhittakerFamilies 𝔉 Λ du, ∃ c0 : ℕ, ∀ c ≥ c0,
  ∃ (D : ℕ) (U : Ov v → Fin n → ZZ 𝔉 → Matrix (Fin D) (Fin D) ℂ) (l : ZZ 𝔉 → Fin D → ℂ)
    (u : SemilocalIntegralGL (Fin n) v → ZZ 𝔉 → Fin D → ℂ), IsLocallyConstant u ∧
    (∀ w i j j', LocalFactorsTheory.Laurent (residueCardAbove v) fun z => U w i z j j') ∧ (∀ j, LocalFactorsTheory.Laurent (residueCardAbove v) fun z => l z j) ∧
    (∀ k j, LocalFactorsTheory.Laurent (residueCardAbove v) fun z => u k z j) ∧
    (∀ w i z, ∀ e ∈ spectrum ℂ (U w i z), ∃ I : Finset (Fin n), I.card = i + 1 ∧ ‖e‖ ≤ δnh w.1 (om n (i + 1)) *
      qv w.1 ^ (-∑ a ∈ I, (sgn 𝔉 du z ⟨if du then cO w else w, (𝔉 _).β.blk a⟩).re)) ∧
    ∀ z (k : SemilocalIntegralGL (Fin n) v), (∀ a, F z (tA (cumulativeCocharacter c a) * k.1) = l z ⬝ᵥ matrixPowerProduct (fun w i => U w i z) a *ᵥ u k z)
def LocalZetaRationality : Prop := ∀ θ, 0 ≤ θ → IsUnitaryWhittakerModel ψ 𝒲 → OddUnitaryExponentBound 𝒲 θ → ∀ Λ, IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → FlatFamilyAndSectionProperties ψ 𝔉 Λ → ∀ du, ∀ W ∈ 𝒲, ∀ f,
  FlatSec 𝔉 Λ du f → (∀ z, sgn 𝔉 du z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ → zetaIntegrandNorm W (f z) < ⊤) ∧
    ContinuousOn (fun z => EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z))) (LocalFactorsTheory.shiftedOrthantTubeDomain _ θ) ∧
    ∃ P Q : ZZ 𝔉 → ℂ, LocalFactorsTheory.Laurent (residueCardAbove v) P ∧ LocalFactorsTheory.Laurent (residueCardAbove v) Q ∧ ∀ z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ,
      Q z ≠ 0 ∧ EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z)) * Q z = P z
def ZetaIntegralSphericalSection : Prop := ∀ θ, 0 ≤ θ → Odd ψ → IsUnitaryWhittakerModel ψ 𝒲 → OddUnitaryExponentBound 𝒲 θ → IsUnramifiedFamily 𝔉 → ∀ χ : ZZ 𝔉, (∀ j, ‖χ j‖ = 1) → ∀ du
  (W' : ZZ 𝔉 → FnL n v) (f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v), (∀ z, IsTensorCasselmanShalika ψ (yS 𝔉 du χ z) (W' z) ∧ IsSph (W' z) (f z)) →
  ∀ W ∈ 𝒲, (∀ z, sgn 𝔉 du z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ → zetaIntegrandNorm W (f z) < ⊤) ∧
    ContinuousOn (fun z => EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z))) (LocalFactorsTheory.shiftedOrthantTubeDomain _ θ)
def LocalZetaConstantNonzero : Prop := IsUnitaryWhittakerModel ψ 𝒲 → ∀ Λ, FlatFamilyAndSectionProperties ψ 𝔉 Λ → ∀ du z₀, ∀ P ≤ WhittakerModelOverPlaces 𝔉 ψ du z₀, P ≠ ⊥ → IsRightInvariantSpace P →
  ∃ W ∈ 𝒲, ∃ f c, FlatSec 𝔉 Λ du f ∧ (∀ x, f z₀ x ∈ P) ∧ c ≠ 0 ∧
    ∀ s : ℂ, zetaIntegrandNorm W (f fun j => z₀ j + s) < ⊤ ∧ EvenUnitaryZetaIntegral W (f fun j => z₀ j + s) = c
variable (n) in
def UnramifiedZetaComputation : Prop := Odd ψ → ∀ (W : LocalOddUnitary n v → ℂ) t y W' f, IsNormalizedSphericalOddUnitary W → IsUnitaryWhittakerFunction ψ W → UnitaryCasselmanShalikaFormula t W → IsTensorCasselmanShalika ψ y W' →
  (∀ w i, y w i ≠ 0) → IsSph W' f → (∀ w a i, ‖t w a * y w i‖ < qv w.1 ^ (1 / 2 : ℝ)) → zetaIntegrandNorm W f < ⊤ ∧
  EvenUnitaryZetaIntegral W f * ∏ w, ∏ a, ∏ i, (1 - t w a * y w i * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ)) = invAsaiLValueAtOne y
def InducedSectionSpace (P : Submodule ℂ (FnL n v)) (s : ℂ) : Submodule ℂ (LocalEvenUnitary n v → FnL n v) := Submodule.span ℂ {f | IsSec P s f}
def StUniq : Prop := IsUnitaryWhittakerModel ψ 𝒲 → ∀ P, IsAdmissibleWhittakerSpace ψ P → ∃ S : Set ℝ, S.Countable ∧ ∀ s : ℝ, s ∉ S →
  ∀ T : Fin 2 → (𝒲 →ₗ[ℂ] InducedSectionSpace P s →ₗ[ℂ] ℂ), (∀ j (x : LocalEvenUnitary n v) W W' f f', W'.1 = rt (emb x) W.1 → f'.1 = rt x f.1 →
    T j W' f' = T j W f) → ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∑ j, c j • T j = 0
def ExistsGammaFactor : Prop := ∀ θ < (1 / 2 : ℝ), IsUnitaryWhittakerModel ψ 𝒲 → OddUnitaryExponentBound 𝒲 θ → ∀ Λ, IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → ∃ a b, IsGamma 𝔉 Λ 𝒲 a b
def StLine : Prop := ∀ θ < (1 / 2 : ℝ), IsUnitaryWhittakerModel ψ 𝒲 → OddUnitaryExponentBound 𝒲 θ → ∀ (𝔊 : FamilyOverPlaces n v) z z' Λ Λ' a b a' b',
  (∀ w, (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w) ⊓ (𝔊 w).FamilyWhittakerModel (ψ w) (zc z' w) ≠ ⊥) → IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → IsJacquetFunctionalOverPlaces 𝔊 ψ Λ' →
  IsGamma 𝔉 Λ 𝒲 a b → IsGamma 𝔊 Λ' 𝒲 a' b' → ∀ s : ℂ,
    a (fun j => z j + s) * b' (fun j => z' j + s) = a' (fun j => z' j + s) * b (fun j => z j + s)
def StUnr : Prop := Odd ψ → IsUnramifiedFamily 𝔉 → ∀ χ, IsSat 𝔉 χ → ∃ mn md : ZZ 𝔉 → ℂ, LocalFactorsTheory.Laurent (residueCardAbove v) mn ∧
  LocalFactorsTheory.Laurent (residueCardAbove v) md ∧ mn ≠ 0 ∧ md ≠ 0 ∧ (Split v → ∀ z, mn z = invAsaiLValueAtOne (yD (yV 𝔉 χ z)) ∧
    md z = ∏ i, ∏ j, (1 - yD (yV 𝔉 χ z) (chosenPlaceAbove₂ v) i * yD (yV 𝔉 χ z) (cO (chosenPlaceAbove₂ v)) j)) ∧
  ∀ (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ℓ : LTv n v) Λ a b, ∀ θ < (1 / 2 : ℝ), IsUnitaryWhittakerModel ψ 𝒲 → OddUnitaryExponentBound 𝒲 θ →
    (∃ W ∈ 𝒲, ∃ t, IsNormalizedSphericalOddUnitary W ∧ UnitaryCasselmanShalikaFormula t W ∧ IsUnramifiedLocalFactor ℓ t) → IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → IsGamma 𝔉 Λ 𝒲 a b → ∀ z,
    a z * gN 𝔉 ℓ z * (md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) = mn z * invAsaiLValueAtOne (yV 𝔉 χ z) * (b z * gD 𝔉 ℓ z)
def StTw : Prop := ∀ (w : Ov v) ρ (y y' : ℂ) 𝒲' Λ a b a' b', cP w.1 ≠ w.1 → AutomorphicRepresentationsGL.SC ρ → IsUnitaryWhittakerModel ψ 𝒲 → IsUnitaryWhittakerModel ψ 𝒲' →
  IsIsomorphicViaPlace w 𝒲 (ρ.tw y) → IsIsomorphicViaPlace w 𝒲' (ρ.tw y') → IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → IsGamma 𝔉 Λ 𝒲 a b → IsGamma 𝔉 Λ 𝒲' a' b' →
  ∀ z, a z * b' (shift 𝔉 w (y - y') z) = a' (shift 𝔉 w (y - y') z) * b z
variable (n) in
def StExt : Prop := ∀ J : Subgroup (LocalOddUnitary n v), IsOpen (J : Set (LocalOddUnitary n v)) → J ≤ OddUnitaryIntegralPoints n v → ∃ cJ : ℝ, 0 < cJ ∧
  (J = OddUnitaryIntegralPoints n v → cJ = 1) ∧ (∀ P s f, IsSec P s f → (∀ W ∈ P, WhL ψ W) → (∀ x, emb x ∈ J → rt x f = f) →
    (∀ x, ∀ j ∈ J, sectionExtendByZero J f (emb x * j) = f x) ∧ (∀ g, (¬ ∃ x, (emb x)⁻¹ * g ∈ J) → sectionExtendByZero J f g = 0) ∧
    (∀ g, IsLocallyConstant (fun x => sectionExtendByZero J f (uX x * g)) ∧ HasCompactSupport fun x => sectionExtendByZero J f (uX x * g)) ∧
    (∀ j ∈ J, rt j (sectionWhittakerIntegral ψ (sectionExtendByZero J f)) = sectionWhittakerIntegral ψ (sectionExtendByZero J f)) ∧
    (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, sectionWhittakerIntegral ψ (sectionExtendByZero J f) (x * g) = semilocalAddChar₂ ψ (whittakerArgument x) * sectionWhittakerIntegral ψ (sectionExtendByZero J f) g) ∧
    (∀ a g, sectionWhittakerIntegral ψ (sectionExtendByZero J f) (mG a * g) = (abA a : ℂ) ^ (s + 1 + n / 2) *
      ∫ x, sectionExtendByZero J f (uX x * g) a * semilocalAddChar₂ ψ ((eA n _ ᵥ* a.val) ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v) ∧
    ∀ W, FSmooth W → IsUnitaryWhittakerFunction ψ W → zetaIntegrandNorm (subgroupAverage J fun g => (‖W g‖ : ℂ)) f < ⊤ →
      OddUnitaryWhittakerIntegral W (sectionWhittakerIntegral ψ (sectionExtendByZero J f)) = cJ * EvenUnitaryZetaIntegral (subgroupAverage J W) f) ∧
  ∀ (P : Submodule ℂ (FnL n v)) (b0 : ℝ) (sg : ℤ) f (ς : ℝ), (sg = 1 ∨ sg = -1) → 0 ≤ b0 → b0 + n + 1 < ς →
    (∀ W ∈ P, WhL ψ W) → HolSec P b0 sg f → (∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x, emb x ∈ J → rt x (f s) = f s) →
    ∃ B : ℝ, (J = OddUnitaryIntegralPoints n v → Odd ψ → SphSec b0 sg f → B ≤ 1 + Cst n * residueCardAbove v ^ (-3 / 2 : ℝ)) ∧
      ∀ s : ℂ, sg * s.re = ς → doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (sectionWhittakerIntegral ψ (sectionExtendByZero J (f s))) ≤ ENNReal.ofReal B ∧
        ∀ W : LocalOddUnitary n v → ℂ, FSmooth W → IsUnitaryWhittakerFunction ψ W → (∃ C, ∀ g, ‖W g‖ ≤ C) → zetaIntegrandNorm (subgroupAverage J fun g => (‖W g‖ : ℂ)) (f s) < ⊤
variable (n) in
def AuxiliaryPlaceProperty : Prop := ∀ (w : Ov v) ρ (k : ℤ), cP w.1 ≠ w.1 → AutomorphicRepresentationsGL.SC ρ →
  (∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ → (qv w.1 : ℂ) ^ (-(k * y)) = 1) → ∃ wA wB : LocalOddUnitary n v → ℂ, wA ≠ 0 ∧
  (∀ f ∈ ({wA, wB} : Set _), FSmooth f ∧ (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, f (x * g) = semilocalAddChar₂ ψ (whittakerArgument x) * f g) ∧
    ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ C) ∧
  ∀ 𝒲, IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲, (∀ y, IsIsomorphicViaPlace w 𝒲 (ρ.tw y) → OddUnitaryWhittakerIntegral W wB = (qv w.1 : ℂ) ^ (-(k * y)) * OddUnitaryWhittakerIntegral W wA) ∧
    ((∀ y, ¬ IsIsomorphicViaPlace w 𝒲 (ρ.tw y)) → OddUnitaryWhittakerIntegral W wA = 0 ∧ OddUnitaryWhittakerIntegral W wB = 0)
end loc
def QuotientIntegralFormula : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (N K : Subgroup G), IsClosed (N : Set G) →
  IsOpen (K : Set G) → IsCompact (K : Set G) → (normalizedHaar G K).IsMulRightInvariant →
  (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant →
  (∀ f : G → ℂ, Measurable f → ∫⁻ g, ‖f g‖ₑ ∂normalizedHaar G K = ∑' d : DoubleCoset.Quotient (N : Set G) K, (doubleCosetVolume N K d.out)⁻¹ *
      ∫⁻ k : K, ∫⁻ x : N, ‖f (x.1 * (d.out * k.1))‖ₑ ∂normalizedHaar N {x | x.1 ∈ K} ∂normalizedHaar K Set.univ) ∧
  (∀ f : G → ℂ, Integrable f (normalizedHaar G K) →
    ∫ g, f g ∂normalizedHaar G K = doubleCosetIntegral N K fun g => ∫ x : N, f (x.1 * g) ∂normalizedHaar N {x | x.1 ∈ K}) ∧
  (∀ f : G → ℂ, Continuous f → (∀ x ∈ N, ∀ g, f (x * g) = f g) → ∀ h,
    doubleCosetNormIntegral N K (rt h f) = doubleCosetNormIntegral N K f ∧ (doubleCosetNormIntegral N K f < ⊤ → doubleCosetIntegral N K (rt h f) = doubleCosetIntegral N K f)) ∧
  ∀ (ι : Type) (t : ι → G), (∀ g, ∃! i, ∃ x ∈ N, ∃ k ∈ K, g = x * t i * k) → ∀ f : G → ℂ, Continuous f →
    (∀ x ∈ N, ∀ g, f (x * g) = f g) →
    doubleCosetNormIntegral N K f = (∑' i, (doubleCosetVolume N K (t i))⁻¹ * ∫⁻ k : K, ‖f (t i * k.1)‖ₑ ∂normalizedHaar K Set.univ) ∧
    doubleCosetIntegral N K f = ∑' i, ((doubleCosetVolume N K (t i)).toReal : ℂ)⁻¹ * ∫ k : K, f (t i * k.1) ∂normalizedHaar K Set.univ
def ForAllCMPlaces (Q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E), Psi v → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v), 1 ≤ n → IsUnramifiedAdditiveDatum ψ → Q E n v ψ
def AllF (Q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E), Psi v → FamilyOverPlaces n v →
    Submodule ℂ (LocalOddUnitary n v → ℂ) → Prop) : Prop := ForAllCMPlaces fun E _ _ _ n v ψ => ∀ 𝔉 𝒲, Q E n v ψ 𝔉 𝒲
def IwasawaPropertiesAll : Prop := ForAllCMPlaces fun _ _ _ _ n v _ => IwasawaProperties n v
def TWh : Prop := ForAllCMPlaces fun _ _ _ _ n _ ψ => UniqueWhittakerFunctional n ψ
def TSphOne : Prop := ForAllCMPlaces fun _ _ _ _ n _ ψ => StSphOne n ψ
def UnitaryCasselmanShalikaAll : Prop := ForAllCMPlaces fun _ _ _ _ n _ ψ => UnitaryCasselmanShalika n ψ
def FlatFamiliesAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => StFlat ψ 𝔉
def CasselmanShalikaFamiliesAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => CasselmanShalikaFamilies ψ 𝔉
def SectionPropertiesAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => StSec ψ 𝔉
def IntertwiningRationalityAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => StRat ψ 𝔉
def SphericalIntertwiningFactorAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => SphericalIntertwiningFactor ψ 𝔉
def OddUnitaryMatrixExpansionAll : Prop := AllF fun _ _ _ _ _ _ ψ _ 𝒲 => StMatG ψ 𝒲
def LeviMatrixExpansionAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => StMatL ψ 𝔉
def LocalZetaIntegralRationalAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 𝒲 => LocalZetaRationality ψ 𝔉 𝒲
def ZetaSphericalSectionAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 𝒲 => ZetaIntegralSphericalSection ψ 𝔉 𝒲
def LocalZetaConstantNonzeroAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 𝒲 => LocalZetaConstantNonzero ψ 𝔉 𝒲
def UnramifiedZetaIntegralAll : Prop := ForAllCMPlaces fun _ _ _ _ n _ ψ => UnramifiedZetaComputation n ψ
def LocalUniquenessAll : Prop := AllF fun _ _ _ _ _ _ ψ _ 𝒲 => StUniq ψ 𝒲
def ExistsGammaFactorAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 𝒲 => ExistsGammaFactor ψ 𝔉 𝒲
def LineRestrictionAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 𝒲 => StLine ψ 𝔉 𝒲
def UnramifiedComputationAll : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => StUnr ψ 𝔉
def TTw : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 𝒲 => StTw ψ 𝔉 𝒲
def ExtensionByZeroAll : Prop := ForAllCMPlaces fun _ _ _ _ n _ ψ => StExt n ψ
def AuxiliaryPlacePropertyAll : Prop := ForAllCMPlaces fun _ _ _ _ n _ ψ => AuxiliaryPlaceProperty n ψ
def UnramifiedAdditiveDatumAll : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (ψ : UnramifiedTraceCharacter E), Unr E → ∀ v, IsUnramifiedAdditiveDatum (ψ.at v)
def LocalFactorPackage : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ b0 : ℝ) (ψ : UnramifiedTraceCharacter E)
  (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) (φ : Datum σ0.S n b0), 1 ≤ n → 0 ≤ b0 → Unr E → Lift m σ0 ℒ →
  GammaFactorProportionality m σ0 ℒ → (∃ pk : LocalPack m σ0 φ, pk.HasAdmissibleSections ℒ) ∧
    (IsTemperedDatum₂ φ → InfGood ψ φ → ∃ pk : LocalPack m σ0 φ, pk.HasAdmissibleSections ℒ ∧ pk.LocalPropertiesAtZero ℒ)
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ) {v : V E} (ψ : Psi v)
def AuxiliaryPlaceCuspidalProperty : Prop := ∀ (w : Ov v) ρ (k : ℤ), cP w.1 ≠ w.1 → AutomorphicRepresentationsGL.SC ρ →
  (∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ → (qv w.1 : ℂ) ^ (-(k * y)) = 1) → ∃ wA wB : LocalOddUnitary n v → ℂ, wA ≠ 0 ∧
  (∀ f ∈ ({wA, wB} : Set _), FSmooth f ∧ (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, f (x * g) = semilocalAddChar₂ ψ (whittakerArgument x) * f g) ∧
    (∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ C) ∧
    ∃ m0 : LocalOddUnitary n v → ℂ, IsLocallyConstant m0 ∧ HasCompactSupport m0 ∧
      (∀ g, ∫ x, m0 x * f (g * x) ∂haarAny (LocalOddUnitary n v) = f g) ∧ ∀ j, 1 ≤ j → j ≤ n →
        ∀ ν : Measure (UQ n j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m0 (x * u.1 * y) ∂ν = 0) ∧
  ∀ 𝒲, IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲, (∀ y, IsIsomorphicViaPlace w 𝒲 (ρ.tw y) → OddUnitaryWhittakerIntegral W wB = (qv w.1 : ℂ) ^ (-(k * y)) * OddUnitaryWhittakerIntegral W wA) ∧
    ((∀ y, ¬ IsIsomorphicViaPlace w 𝒲 (ρ.tw y)) → OddUnitaryWhittakerIntegral W wA = 0 ∧ OddUnitaryWhittakerIntegral W wB = 0)
def AuxiliaryPlaceVariantAll : Prop := ForAllCMPlaces fun _ _ _ _ n _ ψ => AuxiliaryPlaceCuspidalProperty n ψ
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem prod_deltanh_mul_rpow_pos (b0 : ℝ) (μ : LocalCocharacter n v) : 0 < ∏ w, δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|) :=
  Finset.prod_pos fun w _ => mul_pos (LF.δnh_pos _) (Real.rpow_pos_of_pos (residueCard_pos₃ _) _)
theorem whittakerBound_mono_of_le {b0 C C' : ℝ} {c c' : ℤ} {D D' : ℕ} {W : FnL n v} (h : SemilocalWhittakerBound b0 C c D W)
    (h1 : C ≤ C') (h0 : 0 ≤ C') (h2 : c ≤ c') (h3 : D ≤ D') : SemilocalWhittakerBound b0 C' c' D' W := fun μ k hk => by
  refine ⟨fun a w i j e => by have := (h μ k hk).1 a w i j e; omega, (h μ k hk).2.trans ?_⟩
  have p := prod_deltanh_mul_rpow_pos b0 μ
  have o : (1 : ℝ) ≤ 1 + ∑ w, ∑ i, |(μ w i : ℝ)| := le_add_of_nonneg_right (by positivity)
  have := pow_le_pow_right₀ o h3
  have := pow_pos (zero_lt_one.trans_le o) D
  calc C * (∏ w, δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) * (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ D
      ≤ C' * (∏ w, δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) * (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ D := by
        gcongr
    _ ≤ _ := by gcongr
theorem exists_common_whittakerBound {ι : Type} [Fintype ι] {b0 : ℝ} {W : ι → FnL n v}
    (h : ∀ i, ∃ C c D, SemilocalWhittakerBound b0 C c D (W i)) : ∃ C c D, 0 ≤ C ∧ ∀ i, SemilocalWhittakerBound b0 C c D (W i) := by
  choose C c D h using h
  refine ⟨∑ i, |C i|, ∑ i, |c i|, ∑ i, D i, by positivity, fun i => whittakerBound_mono_of_le (h i) ?_ (by positivity) ?_ ?_⟩
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
theorem whittakerBound_sum_smul {ι : Type} (t : Finset ι) {b0 C : ℝ} {c : ℤ} {D : ℕ} {W : ι → FnL n v} (h0 : 0 ≤ C)
    (h : ∀ i, SemilocalWhittakerBound b0 C c D (W i)) {r : ι → ℂ} {B : ι → ℝ} (hr : ∀ i, ‖r i‖ ≤ B i) :
    SemilocalWhittakerBound b0 ((∑ i ∈ t, B i) * C) c D (∑ i ∈ t, r i • W i) := fun μ k hk => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun hne => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (h i μ k hk).1 (right_ne_zero_of_mul hi)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_assoc, mul_assoc]
    have := (h i μ k hk).2
    rw [mul_assoc] at this
    exact mul_le_mul (hr i) this (norm_nonneg _) ((norm_nonneg _).trans (hr i))
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

section avg
variable {L Z Y : Type} [Group L] [AddCommGroup Y] [Module ℂ Y]
def rtF (c : L) (F : Z → L → Y) : Z → L → Y := fun z => rt c (F z)
theorem rightTranslateFamily_rightTranslateFamily (c c' : L) (F : Z → L → Y) : rtF c (rtF c' F) = rtF (c * c') F := by
  funext z; simp [rtF, rightTranslate_rightTranslate]
theorem rightTranslateFamily_sum {ι : Type} (c : L) (s : Finset ι) (F : ι → Z → L → Y) :
    rtF c (∑ i ∈ s, F i) = ∑ i ∈ s, rtF c (F i) := by
  funext z; simp [rtF, Finset.sum_apply, rightTranslate_sum]
theorem avg_ex (S N : Subgroup L) [Finite (S ⧸ N.subgroupOf S)] : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (t : ι → L), (∀ i, t i ∈ S) ∧ ∀ F : Z → L → Y, (∀ m ∈ N, rtF m F = F) → ∀ s ∈ S,
      rtF s (∑ i, rtF (t i) F) = ∑ i, rtF (t i) F := by
  let _ : Fintype (S ⧸ N.subgroupOf S) := Fintype.ofFinite _
  refine ⟨S ⧸ N.subgroupOf S, inferInstance, ⟨(1 : S)⟩, fun q => (Quotient.out q : S).1, fun q => (Quotient.out q).2,
    fun F hF s hs => ?_⟩
  rw [rightTranslateFamily_sum]
  simp only [rightTranslateFamily_rightTranslateFamily]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨s, hs⟩ : S)) _ _ fun q => ?_
  have e : ((Quotient.out ((⟨s, hs⟩ : S) • q) : S) : L)⁻¹ * (s * (Quotient.out q : S).1) ∈ N := by
    have := QuotientGroup.eq (s := N.subgroupOf S) (a := Quotient.out ((⟨s, hs⟩ : S) • q))
      (b := ⟨s, hs⟩ * Quotient.out q)
    have h2 : ((Quotient.out ((⟨s, hs⟩ : S) • q) : S) : S ⧸ N.subgroupOf S) = ((⟨s, hs⟩ * Quotient.out q : S) : S ⧸ N.subgroupOf S) := by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have := this.1 h2
    simpa [Subgroup.mem_subgroupOf] using this
  simp only [MulAction.toPerm_apply]
  rw [← mul_inv_cancel_left ((Quotient.out ((⟨s, hs⟩ : S) • q) : S) : L) (s * (Quotient.out q : S).1),
    ← rightTranslateFamily_rightTranslateFamily, hF _ e]
theorem fin_quot {S K N : Subgroup L} (hS : S ≤ K) [Finite (K ⧸ N.subgroupOf K)] : Finite (S ⧸ N.subgroupOf S) :=
  Finite.of_injective _ (Subgroup.quotientSubgroupOfEmbeddingOfLE N hS).injective
end avg

section mat
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem s_mat_mul {S : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A} (g h : UG S) : mat (g * h) = mat g * mat h := rfl
theorem unitaryGroup_ext_mat₂ {S : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A} {g h : UG S} (e : mat g = mat h) : g = h := Subtype.ext (Units.ext e)
theorem mat_siegelLevi_eq_fromBlocks (a : GL (Fin n) A) : mat (mH a) = fromBlocks a.val 0 0 (a⁻¹).valᴴ := rfl
theorem mat_siegelUnipotent_eq_fromBlocks (b : Skew n A) : mat (nH b) = fromBlocks 1 b.1 0 1 := rfl
theorem siegelUnipotent_zero : nH (0 : Skew n A) = 1 := unitaryGroup_ext_mat₂ (by rw [mat_siegelUnipotent_eq_fromBlocks]; simp [mat])
theorem siegelUnipotent_add (b b' : Skew n A) : nH (b + b') = nH b * nH b' := unitaryGroup_ext_mat₂ (by
  rw [s_mat_mul, mat_siegelUnipotent_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks, fromBlocks_multiply]; simp [add_comm])
theorem siegelUnipotent_neg (b : Skew n A) : nH (-b) = (nH b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← siegelUnipotent_add, neg_add_cancel, siegelUnipotent_zero])
def sk (c : GL (Fin n) A) (b : Skew n A) : Skew n A := ⟨(c⁻¹).val * b.1 * ((c⁻¹).val)ᴴ, by
  have h : star b.1 = -b.1 := b.2
  show star _ = - _
  rw [star_eq_conjTranspose] at h ⊢
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h]; simp [Matrix.mul_assoc]⟩
theorem siegelUnipotent_mul_siegelLevi₂ (b : Skew n A) (c : GL (Fin n) A) : nH b * mH c = mH c * nH (sk c b) := unitaryGroup_ext_mat₂ (by
  rw [s_mat_mul, s_mat_mul, mat_siegelLevi_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks, fromBlocks_multiply, fromBlocks_multiply]
  simp only [sk, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul])
theorem s_P_mul (a a' : GL (Fin n) A) (b b' : Skew n A) :
    mH a * nH b * (mH a' * nH b') = mH (a * a') * nH (sk a' b + b') := by
  rw [map_mul, siegelUnipotent_add, ← mul_assoc, mul_assoc (mH a), siegelUnipotent_mul_siegelLevi₂]; simp only [mul_assoc]
theorem s_P_inv (a : GL (Fin n) A) (b : Skew n A) : (mH a * nH b)⁻¹ = mH a⁻¹ * nH (sk a⁻¹ (-b)) := by
  rw [_root_.mul_inv_rev, ← siegelUnipotent_neg, ← map_inv, siegelUnipotent_mul_siegelLevi₂]
end mat
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
def ExtensionZetaIntegralIdentity : Prop := ForAllCMPlaces fun _ _ _ _ n v ψ => ∀ J : Subgroup (LocalOddUnitary n v), IsOpen (J : Set (LocalOddUnitary n v)) → J ≤ OddUnitaryIntegralPoints n v →
  ∃ cJ : ℝ, 0 < cJ ∧ (J = OddUnitaryIntegralPoints n v → cJ = 1) ∧ ∀ (P : Submodule ℂ (FnL n v)) (s : ℂ) f, IsSec P s f →
    (∀ W ∈ P, WhL ψ W) → (∀ x, emb x ∈ J → rt x f = f) → ∀ W, FSmooth W → IsUnitaryWhittakerFunction ψ W →
      zetaIntegrandNorm (subgroupAverage J fun g => (‖W g‖ : ℂ)) f < ⊤ → OddUnitaryWhittakerIntegral W (sectionWhittakerIntegral ψ (sectionExtendByZero J f)) = cJ * EvenUnitaryZetaIntegral (subgroupAverage J W) f
def ExtensionL1Bounds : Prop := ForAllCMPlaces fun _ _ _ _ n v ψ => ∀ J : Subgroup (LocalOddUnitary n v), IsOpen (J : Set (LocalOddUnitary n v)) → J ≤ OddUnitaryIntegralPoints n v →
  ∀ (P : Submodule ℂ (FnL n v)) (b0 : ℝ) (sg : ℤ) f (ς : ℝ), (sg = 1 ∨ sg = -1) → 0 ≤ b0 → b0 + n + 1 < ς →
    (∀ W ∈ P, WhL ψ W) → HolSec P b0 sg f → (∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x, emb x ∈ J → rt x (f s) = f s) →
    ∃ B : ℝ, (J = OddUnitaryIntegralPoints n v → Odd ψ → SphSec b0 sg f → B ≤ 1 + Cst n * residueCardAbove v ^ (-3 / 2 : ℝ)) ∧
      ∀ s : ℂ, sg * s.re = ς → doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (sectionWhittakerIntegral ψ (sectionExtendByZero J (f s))) ≤ ENNReal.ofReal B ∧
        ∀ W : LocalOddUnitary n v → ℂ, FSmooth W → IsUnitaryWhittakerFunction ψ W → (∃ C, ∀ g, ‖W g‖ ≤ C) →
          zetaIntegrandNorm (subgroupAverage J fun g => (‖W g‖ : ℂ)) (f s) < ⊤
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer
section quot
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {N K : Subgroup G}
theorem coef_le (x : ENNReal) : ‖((x.toReal : ℂ))⁻¹‖ₑ ≤ x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rcases eq_or_ne x ⊤ with rfl | ht
  · simp
  rw [← ofReal_norm_eq_enorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht]
theorem summable_doubleCoset_integral₂ {f : G → ℂ} (h : doubleCosetNormIntegral N K f < ⊤) : Summable fun d : DoubleCoset.Quotient (N : Set G) K =>
    ((doubleCosetVolume N K d.out).toReal : ℂ)⁻¹ * ∫ k : K, f (d.out * k.1) ∂normalizedHaar K Set.univ := by
  refine Summable.of_enorm (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun d => ?_) h).ne
  rw [enorm_mul]
  exact mul_le_mul' (coef_le _) (enorm_integral_le_lintegral_enorm _)
def IntegrableOnDoubleCosets (N K : Subgroup G) (f : G → ℂ) : Prop := ∀ d, Integrable (fun k : K => f (d * k.1)) (normalizedHaar K Set.univ)
theorem quotientIntegral_add_of_integrableOnCosets {f g : G → ℂ} (hf : IntegrableOnDoubleCosets N K f) (hg : IntegrableOnDoubleCosets N K g) (h : doubleCosetNormIntegral N K f < ⊤) (h' : doubleCosetNormIntegral N K g < ⊤) :
    doubleCosetIntegral N K (fun x => f x + g x) = doubleCosetIntegral N K f + doubleCosetIntegral N K g := by
  unfold doubleCosetIntegral
  rw [← (summable_doubleCoset_integral₂ h).tsum_add (summable_doubleCoset_integral₂ h')]
  refine tsum_congr fun d => ?_
  rw [integral_add (hf _) (hg _), mul_add]
theorem quotientIntegral_mul_left (c : ℂ) (f : G → ℂ) : doubleCosetIntegral N K (fun g => c * f g) = c * doubleCosetIntegral N K f := by
  unfold doubleCosetIntegral
  rw [← tsum_mul_left]
  exact tsum_congr fun d => by rw [integral_const_mul]; ring
theorem quotientNorm_add_lt_top {f g : G → ℂ} (hf : IntegrableOnDoubleCosets N K f) (h : doubleCosetNormIntegral N K f < ⊤) (h' : doubleCosetNormIntegral N K g < ⊤) :
    doubleCosetNormIntegral N K (fun x => f x + g x) < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨h, h'⟩)
  unfold doubleCosetNormIntegral
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← mul_add, ← lintegral_add_left' (hf _).aemeasurable.enorm]
  exact mul_le_mul_right (lintegral_mono fun k => enorm_add_le _ _) _
theorem quotientNorm_const_mul_lt_top (c : ℂ) {f : G → ℂ} (h : doubleCosetNormIntegral N K f < ⊤) : doubleCosetNormIntegral N K (fun x => c * f x) < ⊤ := by
  refine lt_of_le_of_lt (le_of_eq ?_) (ENNReal.mul_lt_top (enorm_lt_top (x := c)) h)
  unfold doubleCosetNormIntegral
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  simp only [enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top, mul_left_comm]
theorem IntegrableOnDoubleCosets.add {f g : G → ℂ} (hf : IntegrableOnDoubleCosets N K f) (hg : IntegrableOnDoubleCosets N K g) : IntegrableOnDoubleCosets N K fun x => f x + g x :=
  fun d => (hf d).add (hg d)
theorem IntegrableOnDoubleCosets.mul {f : G → ℂ} (hf : IntegrableOnDoubleCosets N K f) (c : ℂ) : IntegrableOnDoubleCosets N K fun x => c * f x :=
  fun d => (hf d).const_mul c
theorem IntegrableOnDoubleCosets.zero : IntegrableOnDoubleCosets N K fun _ => 0 := fun _ => integrable_zero _ _ _
theorem quotientNorm_fun_zero : doubleCosetNormIntegral N K (fun _ => (0 : ℂ)) = 0 := by simp [doubleCosetNormIntegral]
theorem quotientIntegral_fun_zero : doubleCosetIntegral N K (fun _ => (0 : ℂ)) = 0 := by simp [doubleCosetIntegral]
theorem quotientIntegral_sum_of_integrableOnCosets {κ : Type} (s : Finset κ) (c : κ → ℂ) {f : κ → G → ℂ} (hf : ∀ l, IntegrableOnDoubleCosets N K (f l))
    (h : ∀ l, doubleCosetNormIntegral N K (f l) < ⊤) : IntegrableOnDoubleCosets N K (fun x => ∑ l ∈ s, c l * f l x) ∧
    doubleCosetNormIntegral N K (fun x => ∑ l ∈ s, c l * f l x) < ⊤ ∧
    doubleCosetIntegral N K (fun x => ∑ l ∈ s, c l * f l x) = ∑ l ∈ s, c l * doubleCosetIntegral N K (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [quotientNorm_fun_zero, quotientIntegral_fun_zero] using (IntegrableOnDoubleCosets.zero : IntegrableOnDoubleCosets N K fun _ => 0)
  | insert i s hi ih =>
    obtain ⟨a, b, e⟩ := ih
    simp only [Finset.sum_insert hi]
    refine ⟨((hf i).mul _).add a, quotientNorm_add_lt_top ((hf i).mul _) (quotientNorm_const_mul_lt_top _ (h i)) b, ?_⟩
    rw [quotientIntegral_add_of_integrableOnCosets ((hf i).mul _) a (quotientNorm_const_mul_lt_top _ (h i)) b, quotientIntegral_mul_left, e]
end quot
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}
theorem hq (v : V E) : 1 < residueCardAbove v := one_lt_residueCard₇ _
def ZetaIntegrableOnCosets (W : LocalOddUnitary n v → ℂ) (f : LocalEvenUnitary n v → FnL n v) : Prop :=
  IntegrableOnDoubleCosets (EvenUnitaryBorelRadical n (SemilocalCompletion v)) (EvenUnitaryIntegralPoints n v) fun h => W (emb h) * f h 1
theorem zsum' {κ : Type} [Fintype κ] (W : LocalOddUnitary n v → ℂ) (c : κ → ℂ) {f : κ → LocalEvenUnitary n v → FnL n v}
    (hi : ∀ l, ZetaIntegrableOnCosets W (f l)) (hn : ∀ l, zetaIntegrandNorm W (f l) < ⊤) :
    EvenUnitaryZetaIntegral W (∑ l, c l • f l) = ∑ l, c l * EvenUnitaryZetaIntegral W (f l) := by
  have e : (fun h => W (emb h) * (∑ l, c l • f l) h 1) = fun h => ∑ l ∈ Finset.univ, c l * (W (emb h) * f l h 1) := by
    funext h; simp [Finset.sum_apply, Finset.mul_sum, mul_left_comm]
  unfold EvenUnitaryZetaIntegral; rw [e]
  exact (quotientIntegral_sum_of_integrableOnCosets Finset.univ c hi hn).2.2
theorem sgn_sgn (du : Bool) (z : ZZ 𝔉) : sgn 𝔉 du (sgn 𝔉 du z) = z := by cases du <;> simp [sgn]
theorem laurent_comp_sign₂ (du : Bool) {G : ZZ 𝔉 → ℂ} (h : Laurent (residueCardAbove v) G) : Laurent (residueCardAbove v) fun z => G (sgn 𝔉 du z) := by
  cases du
  · simpa [sgn] using h
  · simpa [sgn] using LC.laurent_comp_neg₂ (hq v) h
theorem sgn_strip (du : Bool) {z : ZZ 𝔉} (hz : z ∈ strip _ (1 / 2 - θ)) : sgn 𝔉 du z ∈ shiftedOrthantTubeDomain _ θ := by
  rw [strip_eq] at hz
  cases du
  · exact hz.1
  · simpa [sgn] using hz.2
theorem sgn_line (du : Bool) (z₀ : ZZ 𝔉) : ∃ s : ℂ, sgn 𝔉 du (fun i => z₀ i + s) ∈ shiftedOrthantTubeDomain _ θ := by
  cases du
  · exact tube_line θ z₀
  · obtain ⟨s, h⟩ := tube_line θ (-z₀)
    exact ⟨-s, fun i => by simpa [sgn, add_comm] using h i⟩
structure Ctx (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (Λ : FunctionalsOverPlaces 𝔉) (θ : ℝ) : Prop where
  api : FlatFamilyAndSectionProperties ψ 𝔉 Λ
  wm : IsUnitaryWhittakerModel ψ 𝒲
  jac : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ
  lt : θ < 1 / 2
  rat : ∀ du f, FlatSec 𝔉 Λ du f → ∃ D m, ∃ (ρ : Fin m → ZZ 𝔉 → ℂ), ∃ f', IsIntertwiningExpansion₂ 𝔉 Λ du f D ρ f'
  za : ∀ du, ∀ W ∈ 𝒲, ∀ f, FlatSec 𝔉 Λ du f → (∀ z, sgn 𝔉 du z ∈ shiftedOrthantTubeDomain _ θ → zetaIntegrandNorm W (f z) < ⊤) ∧
    ContinuousOn (fun z => EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z))) (shiftedOrthantTubeDomain _ θ) ∧
    ∃ P Q : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧ ∀ z ∈ shiftedOrthantTubeDomain _ θ,
      Q z ≠ 0 ∧ EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z)) * Q z = P z
  zi : ∀ W ∈ 𝒲, ∀ F : LocalEvenUnitary n v → FnL n v, FSmooth F → ZetaIntegrableOnCosets W F
namespace Ctx
variable {du : Bool} {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (C : Ctx ψ 𝔉 𝒲 Λ θ)
include C
theorem nz (h : FlatSec 𝔉 Λ du f) {W} (hW : W ∈ 𝒲) {z} (hz : z ∈ strip _ (1 / 2 - θ)) : zetaIntegrandNorm W (f z) < ⊤ :=
  (C.za du W hW f h).1 z (sgn_strip du hz)
theorem zi' (h : FlatSec 𝔉 Λ du f) {W} (hW : W ∈ 𝒲) (z) : ZetaIntegrableOnCosets W (f z) := C.zi W hW _ (h.1 z).2.2
theorem rc0 (h : FlatSec 𝔉 Λ du f) {W} (hW : W ∈ 𝒲) :
    RC (residueCardAbove v) (shiftedOrthantTubeDomain _ θ) fun z => EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z)) := by
  obtain ⟨-, c, P, Q, hP, hQ, e⟩ := C.za du W hW f h
  obtain ⟨s, hs⟩ := tube_line θ (0 : ZZ 𝔉)
  exact ⟨c, ratOn_of (hq v) hP hQ (fun h => (e _ hs).1 (congrFun h _)) fun z hz => (e z hz).2⟩
theorem rc (h : FlatSec 𝔉 Λ du f) {W} (hW : W ∈ 𝒲) :
    RC (residueCardAbove v) (strip _ (1 / 2 - θ)) fun z => EvenUnitaryZetaIntegral W (f z) := by
  rw [strip_eq]
  cases du
  · simpa [sgn] using (C.rc0 h hW).mono Set.inter_subset_left
  · simpa [sgn] using ((C.rc0 h hW).neg (hq v)).mono Set.inter_subset_right
theorem rcS {m} {ρ : Fin m → ZZ 𝔉 → ℂ} {g : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (h : ∀ l, Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ du (g l)) {W} (hW : W ∈ 𝒲) :
    RC (residueCardAbove v) (strip _ (1 / 2 - θ)) fun z => ∑ l, ρ l z * EvenUnitaryZetaIntegral W (g l z) :=
  RC.sum (hq v) _ fun l => (C.rc (h l).2 hW).mulL (hq v) (h l).1
theorem pq (h : FlatSec 𝔉 Λ du f) {W} (hW : W ∈ 𝒲) : ∃ P Q, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧
    NonzeroOnDiagonalLines Q ∧ (∀ z ∈ strip _ (1 / 2 - θ), Q z ≠ 0 ∧ EvenUnitaryZetaIntegral W (f z) * Q z = P z) ∧
    ∀ z₀ c, c ≠ 0 → (∀ s : ℂ, EvenUnitaryZetaIntegral W (f fun i => z₀ i + s) = c) → NonzeroOnDiagonalLineThrough z₀ P := by
  obtain ⟨-, -, P, Q, hP, hQ, e⟩ := C.za du W hW f h
  refine ⟨_, _, laurent_comp_sign₂ du hP, laurent_comp_sign₂ du hQ, fun z₀ => ?_, fun z hz => ?_, fun z₀ c hc h => ?_⟩
  · obtain ⟨s, hs⟩ := sgn_line (θ := θ) du z₀
    exact ⟨s, (e _ hs).1⟩
  · simpa only [sgn_sgn] using e _ (sgn_strip du hz)
  · obtain ⟨s, hs⟩ := sgn_line (θ := θ) du z₀
    refine ⟨s, ?_⟩
    beta_reduce
    rw [← (e _ hs).2, sgn_sgn, h]
    exact mul_ne_zero hc (e _ hs).1
theorem pqS {κ : Type} (s : Finset κ) {ρ : κ → ZZ 𝔉 → ℂ} {g : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (h : ∀ l, Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ du (g l)) {W} (hW : W ∈ 𝒲) :
    ∃ P Q, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧ NonzeroOnDiagonalLines Q ∧ ∀ z ∈ strip _ (1 / 2 - θ), Q z ≠ 0 ∧
      (∑ l ∈ s, ρ l z * EvenUnitaryZetaIntegral W (g l z)) * Q z = P z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, Laurent.const 0, Laurent.const 1, fun _ => ⟨0, one_ne_zero⟩, fun _ _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, Q, hP, hQ, h0, e⟩ := ih
    obtain ⟨P', Q', hP', hQ', h0', e', -⟩ := C.pq (h i).2 hW
    refine ⟨_, _, (((h i).1.mul hP').mul hQ).add (hP.mul hQ'), hQ.mul hQ',
      nonzeroOnDiagonalLines_mul (hq v) hQ hQ' h0 h0', fun z hz => ⟨mul_ne_zero (e z hz).1 (e' z hz).1, ?_⟩⟩
    rw [Finset.sum_insert hi, ← (e z hz).2, ← (e' z hz).2]; ring
theorem zetaIntegral_sum_smul {κ : Type} [Fintype κ] {g : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (h : ∀ l, FlatSec 𝔉 Λ du (g l))
    {W} (hW : W ∈ 𝒲) {z} (hz : z ∈ strip _ (1 / 2 - θ)) (c : κ → ℂ) :
    EvenUnitaryZetaIntegral W (∑ l, c l • g l z) = ∑ l, c l * EvenUnitaryZetaIntegral W (g l z) :=
  zsum' W c (fun l => C.zi' (h l) hW z) fun l => C.nz (h l) hW hz
end Ctx
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 𝔊 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {Λ' : FunctionalsOverPlaces 𝔊} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ θ' : ℝ}
theorem far {σ : Type} [Fintype σ] (z : σ → ℂ) (Y : ℝ) : ∃ X : ℝ, ∀ s : ℂ,
    (X < s.re → ∀ i, Y < (z i + s).re) ∧ (X < -1 * s.re → ∀ i, Y < (-(z i + s)).re) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => |(z i).re|).bddAbove
  refine ⟨C + Y, fun s => ⟨fun h i => ?_, fun h i => ?_⟩⟩ <;>
  · have := abs_le.1 (hC ⟨i, rfl⟩)
    simp only [Complex.add_re, Complex.neg_re]
    linarith [this.1, this.2]
theorem cancel1 {A f g : ℂ → ℂ} (hA : Differentiable ℂ A) (h0 : ∃ s, A s ≠ 0) (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ s, A s * f s = A s * g s) (s) : f s = g s := by
  by_contra hs
  exact LF.mul_ne hA (hf.sub hg) h0 ⟨s, sub_ne_zero.2 hs⟩ (funext fun s => by simp [mul_sub, h])
theorem sec_line (hIw : IwasawaProperties n v) {du} (hS : FlatSectionProperties ψ 𝔉 Λ du) (hS' : FlatSectionProperties ψ 𝔊 Λ' du) {f f'}
    (hf : FlatSec 𝔉 Λ du f) (hf' : FlatSec 𝔊 Λ' du f') {z : ZZ 𝔉} {z' : ZZ 𝔊} (e : f' z' = f z) (s : ℂ) :
    f' (fun j => z' j + s) = f (fun j => z j + s) := by
  funext x g
  obtain ⟨a, b, k, hk, rfl⟩ := hIw.2.1 x
  rw [(hS'.line f' hf' z' s).2 a b k hk g, (hS.line f hf z s).2 a b k hk g, e]
namespace Ctx
variable {du : Bool} {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (C : Ctx ψ 𝔉 𝒲 Λ θ)
include C
theorem pqT (h : FlatSec 𝔉 Λ du f) {W} (hW : W ∈ 𝒲) : ∃ P Q, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧
    ∀ z, sgn 𝔉 du z ∈ shiftedOrthantTubeDomain _ θ → Q z ≠ 0 ∧ EvenUnitaryZetaIntegral W (f z) * Q z = P z ∧ zetaIntegrandNorm W (f z) < ⊤ := by
  obtain ⟨hn, -, P, Q, hP, hQ, e⟩ := C.za du W hW f h
  exact ⟨_, _, laurent_comp_sign₂ du hP, laurent_comp_sign₂ du hQ, fun z hz => by
    have := e _ hz; simp only [sgn_sgn] at this; exact ⟨this.1, this.2, hn z hz⟩⟩
theorem exists_laurent_zetaIntegral_ratio {κ : Type} (s : Finset κ) {ρ : κ → ZZ 𝔉 → ℂ} {g : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (h : ∀ l, Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ du (g l)) {W} (hW : W ∈ 𝒲) :
    ∃ P Q, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧ ∀ z, sgn 𝔉 du z ∈ shiftedOrthantTubeDomain _ θ → Q z ≠ 0 ∧
      (∑ l ∈ s, ρ l z * EvenUnitaryZetaIntegral W (g l z)) * Q z = P z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, Laurent.const 0, Laurent.const 1, fun _ _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, Q, hP, hQ, e⟩ := ih
    obtain ⟨P', Q', hP', hQ', e'⟩ := C.pqT (h i).2 hW
    refine ⟨_, _, (((h i).1.mul hP').mul hQ).add (hP.mul hQ'), hQ.mul hQ',
      fun z hz => ⟨mul_ne_zero (e z hz).1 (e' z hz).1, ?_⟩⟩
    rw [Finset.sum_insert hi, ← (e z hz).2, ← (e' z hz).2.1]; ring
theorem gamma_line {a b} (hG : IsGamma 𝔉 Λ 𝒲 a b) {f D m} {ρ : Fin m → ZZ 𝔉 → ℂ} {g}
    (hf : FlatSec 𝔉 Λ true f) (hM : IsIntertwiningExpansion₂ 𝔉 Λ true f D ρ g) {W} (hW : W ∈ 𝒲) {z : ZZ 𝔉} {c}
    (hc : ∀ s : ℂ, EvenUnitaryZetaIntegral W (f fun i => z i + s) = c) : ∃ X : ℝ, ∀ s : ℂ, X < s.re →
      b (fun i => z i + s) * ∑ l, ρ l (fun i => z i + s) * EvenUnitaryZetaIntegral W (g l fun i => z i + s) =
        a (fun i => z i + s) * D (fun i => z i + s) * c := by
  have hq := hq v
  obtain ⟨la, lb, -, η, hη, fe⟩ := hG
  obtain ⟨P, Q, lP, lQ, E⟩ := C.pqT hf hW
  obtain ⟨R, S, lR, lS, E'⟩ := C.exists_laurent_zetaIntegral_ratio Finset.univ (du := false) hM.2.2.1 hW
  have key := laurent_eq_of_eqOn_open hq ((lb.mul lR).mul lQ) (((la.mul hM.1).mul lP).mul lS) (strip_open _)
    (strip_ne (lt_min hη (by linarith [C.lt] : 0 < 1 / 2 - θ))) fun y hy => by
      have h2 : y ∈ shiftedOrthantTubeDomain _ θ ∩ -shiftedOrthantTubeDomain _ θ := strip_eq (σ := FamilyBlockIndex 𝔉) θ ▸ strip_mono (min_le_right _ _) hy
      have h3 := fe W hW f D m ρ g hf hM y (strip_mono (min_le_left _ _) hy)
      have h4 := (E y (by simpa [sgn] using h2.2)).2.1
      have h5 := (E' y (by simpa [sgn] using h2.1)).2
      rw [← h4, ← h5]
      linear_combination S y * Q y * h3
  obtain ⟨X, hX⟩ := far z (-1 / 2 + θ)
  have pq := LF.eq_of_half (ldiff hq lP z) ((ldiff hq lQ z).const_mul c) (-1) X (by norm_num) fun s hs => by
    rw [← hc s]; exact ((E (fun i => z i + s) fun i => by simpa [sgn] using (hX s).2 hs i).2.1).symm
  have k2 := cancel1 (ldiff hq lQ z) ⟨(-(X + 1) : ℝ), (E (fun i => z i + ((-(X + 1) : ℝ) : ℂ)) fun i => by
      simpa [sgn] using (hX ((-(X + 1) : ℝ) : ℂ)).2 (by simp) i).1⟩ (ldiff hq (lb.mul lR) z)
    (ldiff hq (((la.mul hM.1).mul (Laurent.const c)).mul lS) z) fun s => by
      have h1 := key fun i => z i + s
      have h2 := congrFun pq s
      rw [h2] at h1
      linear_combination h1
  refine ⟨X, fun s hs => ?_⟩
  have ht := E' (fun i => z i + s) fun i => by simpa [sgn] using (hX s).1 hs i
  refine mul_right_cancel₀ ht.1 ?_
  have := k2 s
  rw [mul_assoc, ht.2, this]
end Ctx
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 𝔊 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {Λ' : FunctionalsOverPlaces 𝔊} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ θ' : ℝ}
theorem exists_bound_abs_re {σ : Type} [Fintype σ] (z : σ → ℂ) : ∃ B : ℝ, ∀ j, |(z j).re| ≤ B := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => |(z i).re|).bddAbove
  exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
theorem line_eq (hIw : IwasawaProperties n v) (C : Ctx ψ 𝔉 𝒲 Λ θ) (C' : Ctx ψ 𝔊 𝒲 Λ' θ') (h22b : LocalZetaConstantNonzero ψ 𝔉 𝒲)
    {z : ZZ 𝔉} {z' : ZZ 𝔊} (h0 : WhittakerModelOverPlaces 𝔉 ψ true z ⊓ WhittakerModelOverPlaces 𝔊 ψ true z' ≠ ⊥) {a b a' b'}
    (hG : IsGamma 𝔉 Λ 𝒲 a b) (hG' : IsGamma 𝔊 Λ' 𝒲 a' b') (s : ℂ) :
    a (fun j => z j + s) * b' (fun j => z' j + s) = a' (fun j => z' j + s) * b (fun j => z j + s) := by
  have hq := hq v
  have hR : IsRightInvariantSpace (WhittakerModelOverPlaces 𝔉 ψ true z ⊓ WhittakerModelOverPlaces 𝔊 ψ true z') := fun h F hF =>
    ⟨((C.api true).1.good z).rinv h F hF.1, ((C'.api true).1.good z').rinv h F hF.2⟩
  obtain ⟨W, hW, f, c, hf, hP, c0, hZ⟩ := h22b C.wm Λ C.api true z _ inf_le_left h0 hR
  obtain ⟨f', hf', e⟩ := (C'.api true).2.ext z' (f z) ⟨fun x => (hP x).2, (hf.1 z).2⟩
  have ln := sec_line hIw (C.api true).2 (C'.api true).2 hf hf' e
  have hZ' : ∀ s : ℂ, EvenUnitaryZetaIntegral W (f' fun i => z' i + s) = c := fun s => by rw [ln]; exact (hZ s).2
  obtain ⟨D, m, ρ, g, hM⟩ := C.rat true f hf
  obtain ⟨D', m', ρ', g', hM'⟩ := C'.rat true f' hf'
  obtain ⟨B, hB⟩ := exists_bound_abs_re z
  obtain ⟨B', hB'⟩ := exists_bound_abs_re z'
  obtain ⟨X, hX⟩ := hM.2.2.2 (max B B')
  obtain ⟨X', hX'⟩ := hM'.2.2.2 (max B B')
  have lg : ∀ x y, Laurent (residueCardAbove v) fun w => ∑ l, ρ l w * g l w x y := fun x y =>
    LC.lsum _ fun l _ => (hM.2.2.1 l).1.mul ((C.api _).2.lau _ (hM.2.2.1 l).2 x y)
  have lg' : ∀ x y, Laurent (residueCardAbove v) fun w => ∑ l, ρ' l w * g' l w x y := fun x y =>
    LC.lsum _ fun l _ => (hM'.2.2.1 l).1.mul ((C'.api _).2.lau _ (hM'.2.2.1 l).2 x y)
  have gm : ∀ x y, (fun s : ℂ => D' (fun j => z' j + s) * ∑ l, ρ l (fun j => z j + s) * g l (fun j => z j + s) x y) =
      fun s => D (fun j => z j + s) * ∑ l, ρ' l (fun j => z' j + s) * g' l (fun j => z' j + s) x y := fun x y =>
    LF.eq_of_half ((ldiff hq hM'.1 z').mul (ldiff hq (lg x y) z)) ((ldiff hq hM.1 z).mul (ldiff hq (lg' x y) z'))
      (-1) (max X X') (by norm_num) fun s hs => by
      have e1 := (hX z (fun j => (hB j).trans (le_max_left _ _)) s
        (by simp only [dualSignReal, if_true]; linarith [le_max_left X X']) x y).2
      have e2 := (hX' z' (fun j => (hB' j).trans (le_max_right _ _)) s
        (by simp only [dualSignReal, if_true]; linarith [le_max_right X X']) x y).2
      rw [ln] at e2
      rw [← e1, ← e2]; ring
  obtain ⟨T, hT⟩ := C.gamma_line hG hf hM hW fun s => (hZ s).2
  obtain ⟨T', hT'⟩ := C'.gamma_line hG' hf' hM' hW hZ'
  obtain ⟨Y, hY⟩ := far z (-1 / 2 + θ)
  obtain ⟨Y', hY'⟩ := far z' (-1 / 2 + θ')
  have fr : ∀ s : ℂ, max (max T T') (max Y Y') < s.re →
      D (fun j => z j + s) * D' (fun j => z' j + s) * (a (fun j => z j + s) * b' (fun j => z' j + s)) =
      D (fun j => z j + s) * D' (fun j => z' j + s) * (a' (fun j => z' j + s) * b (fun j => z j + s)) := fun s hs => by
    have h1 := hT s (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hs)
    have h2 := hT' s (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hs)
    have t1 : sgn 𝔉 false (fun j => z j + s) ∈ shiftedOrthantTubeDomain _ θ := fun i => by
      simpa [sgn] using (hY s).1 (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs) i
    have t2 : sgn 𝔊 false (fun j => z' j + s) ∈ shiftedOrthantTubeDomain _ θ' := fun i => by
      simpa [sgn] using (hY' s).1 (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hs) i
    have e3 : (∑ l, (D' (fun j => z' j + s) * ρ l (fun j => z j + s)) • g l (fun j => z j + s)) =
        ∑ l, (D (fun j => z j + s) * ρ' l (fun j => z' j + s)) • g' l (fun j => z' j + s) := by
      funext x y
      have := congrFun (gm x y) s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at this ⊢
      simpa only [mul_assoc] using this
    have e4 := congrArg (EvenUnitaryZetaIntegral W) e3
    rw [zsum' W _ (fun l => C.zi' (hM.2.2.1 l).2 hW _) fun l => (C.za _ W hW _ (hM.2.2.1 l).2).1 _ t1,
      zsum' W _ (fun l => C'.zi' (hM'.2.2.1 l).2 hW _) fun l => (C'.za _ W hW _ (hM'.2.2.1 l).2).1 _ t2] at e4
    simp only [mul_assoc, ← Finset.mul_sum] at e4
    refine mul_left_cancel₀ c0 ?_
    linear_combination (-(b' (fun j => z' j + s) * D' (fun j => z' j + s))) * h1 +
      (b (fun j => z j + s) * D (fun j => z j + s)) * h2 + (b (fun j => z j + s) * b' (fun j => z' j + s)) * e4
  have dA := (ldiff hq hM.1 z).mul (ldiff hq hM'.1 z')
  have dF := (ldiff hq hG.1 z).mul (ldiff hq hG'.2.1 z')
  have dG := (ldiff hq hG'.1 z').mul (ldiff hq hG.2.1 z)
  have hall := LF.eq_of_half (dA.mul dF) (dA.mul dG) 1 (max (max T T') (max Y Y')) one_ne_zero
    fun s hs => fr s (by rwa [one_mul] at hs)
  have hA : ∃ s, D (fun j => z j + s) * D' (fun j => z' j + s) ≠ 0 := by
    by_contra h
    push_neg at h
    exact LF.mul_ne (ldiff hq hM.1 z) (ldiff hq hM'.1 z') (hM.2.1 z) (hM'.2.1 z') (funext h)
  exact cancel1 dA hA dF dG (fun s => congrFun hall s) s
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 𝔊 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {Λ' : FunctionalsOverPlaces 𝔊} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ θ' : ℝ}
theorem δG_nonneg (μ : LocalCocharacter n v) : 0 ≤ δG μ :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => zpow_nonneg (residueCard_pos₃ _).le _
theorem exponentBound_mono₂ (h : OddUnitaryExponentBound 𝒲 θ) (hθ : θ ≤ θ') : OddUnitaryExponentBound 𝒲 θ' := fun w i lam h1 h2 hJ =>
  (h w i lam h1 h2 hJ).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_lt_residueCard₇ _).le (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _))) (δG_nonneg _))
def mk (x : (w : Ov v) → Fv E w.1) : SemilocalCompletion v := x
@[simp] theorem evalAtPlace_mk (x : (w : Ov v) → Fv E w.1) (w : Ov v) : evO w (mk x) = x w := rfl
theorem semilocalCompletion_ext {x y : SemilocalCompletion v} (h : ∀ w, evO w x = evO w y) : x = y := funext h
theorem glPi_aux (b c : ∀ w : Ov v, GL (Fin n) (Fv E w.1)) (h : ∀ w, (b w).val * (c w).val = 1) :
    (Matrix.of fun i j => mk fun w => (b w).val i j) * (Matrix.of fun i j => mk fun w => (c w).val i j) = 1 :=
  Matrix.ext fun i j => semilocalCompletion_ext fun w => by
    have := congrFun (congrFun (h w) i) j
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.of_apply, evalAtPlace_mk] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
def glPi (b : ∀ w : Ov v, GL (Fin n) (Fv E w.1)) : LocalSiegelLevi n v where
  val := Matrix.of fun i j => mk fun w => (b w).val i j
  inv := Matrix.of fun i j => mk fun w => (b w)⁻¹.val i j
  val_inv := glPi_aux _ _ fun w => Units.mul_inv _
  inv_val := glPi_aux _ _ fun w => Units.inv_mul _
theorem placeComponent_glPi (b : ∀ w : Ov v, GL (Fin n) (Fv E w.1)) (w : Ov v) : gw w (glPi b) = b w :=
  Units.ext (Matrix.ext fun i j => rfl)
theorem tensorOverPlaces_ne {W : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ} (h : ∀ w, W w ≠ 0) : tensorOverPlaces W ≠ 0 := by
  choose b hb using fun w => Function.ne_iff.1 (h w)
  intro e
  have := congrFun e (glPi b)
  simp only [tensorOverPlaces, placeComponent_glPi, Pi.zero_apply, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at this
  obtain ⟨w, hw⟩ := this
  exact hb w hw
theorem conj_conj (x : LocalSiegelLevi n v) : GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v))
    (GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v)) x) = x :=
  Units.ext (Matrix.ext fun i j => by simp [GeneralLinearGroup.map])
theorem dualWhittaker_ne_zero {F : FnL n v} (h : F ≠ 0) : dualWhittakerFunction₂ F ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h
  intro e
  refine hb ?_
  have := congrFun e (starGL (GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v)) ((dSign n _)⁻¹ * b)))
  simpa [dualWhittakerFunction₂, stU, conj_conj] using this
theorem whittakerModelOverPlaces_inf_ne_bot {z : ZZ 𝔉} {z' : ZZ 𝔊}
    (h : ∀ w, (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w) ⊓ (𝔊 w).FamilyWhittakerModel (ψ w) (zc z' w) ≠ ⊥) :
    WhittakerModelOverPlaces 𝔉 ψ true z ⊓ WhittakerModelOverPlaces 𝔊 ψ true z' ≠ ⊥ := by
  choose W hW h0 using fun w => (Submodule.ne_bot_iff _).1 (h w)
  rw [Submodule.ne_bot_iff]
  refine ⟨dualWhittakerFunction₂ (tensorOverPlaces W), ⟨?_, ?_⟩, dualWhittaker_ne_zero (tensorOverPlaces_ne h0)⟩
  · show dualWhittakerFunction₂ (tensorOverPlaces W) ∈ dualWhittakerSpace (PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w))
    exact Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => dSign n (SemilocalCompletion v) * stU a)
      (Submodule.subset_span (Set.mem_image_of_mem tensorOverPlaces (show W ∈ {W : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ |
        ∀ w, W w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)} from fun w => (hW w).1)))
  · show dualWhittakerFunction₂ (tensorOverPlaces W) ∈ dualWhittakerSpace (PlaceTensorSpan fun w => (𝔊 w).FamilyWhittakerModel (ψ w) (zc z' w))
    exact Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => dSign n (SemilocalCompletion v) * stU a)
      (Submodule.subset_span (Set.mem_image_of_mem tensorOverPlaces (show W ∈ {W : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ |
        ∀ w, W w ∈ (𝔊 w).FamilyWhittakerModel (ψ w) (zc z' w)} from fun w => (hW w).2)))
theorem mkCtx (hF : FlatFamiliesAll) (hS : SectionPropertiesAll) (hR : IntertwiningRationalityAll) (h22a : LocalZetaIntegralRationalAll) (hn : 1 ≤ n) (hok : IsUnramifiedAdditiveDatum ψ)
    (h0 : 0 ≤ θ) (hlt : θ < 1 / 2) (hW : IsUnitaryWhittakerModel ψ 𝒲) (hE : OddUnitaryExponentBound 𝒲 θ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ)
    (hzi : ∀ W ∈ 𝒲, ∀ F : LocalEvenUnitary n v → FnL n v, FSmooth F → ZetaIntegrableOnCosets W F) : Ctx ψ 𝔉 𝒲 Λ θ :=
  have fl := fun du => (hF E n v ψ hn hok 𝔉 𝒲).2 Λ hΛ du
  have api : FlatFamilyAndSectionProperties ψ 𝔉 Λ := fun du => ⟨fl du, hS E n v ψ hn hok 𝔉 𝒲 Λ fl du⟩
  ⟨api, hW, hΛ, hlt, hR E n v ψ hn hok 𝔉 𝒲 Λ api, fun du W h f hf =>
    h22a E n v ψ hn hok 𝔉 𝒲 θ h0 hW hE Λ hΛ api du W h f hf, hzi⟩
theorem tLine_of (hzi : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v),
      1 ≤ n → IsUnramifiedAdditiveDatum ψ → ∀ 𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ), IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲, ∀ F : LocalEvenUnitary n v → FnL n v, FSmooth F → ZetaIntegrableOnCosets W F)
    (hI : IwasawaPropertiesAll) (hF : FlatFamiliesAll) (hS : SectionPropertiesAll) (hR : IntertwiningRationalityAll) (h22a : LocalZetaIntegralRationalAll) (h22b : LocalZetaConstantNonzeroAll) : LineRestrictionAll := by
  intro E _ _ _ n v ψ hn hok 𝔉 𝒲 θ hθ hW hE 𝔊 z z' Λ Λ' a b a' b' h0 hΛ hΛ' hG hG' s
  have hE' := exponentBound_mono₂ hE (le_max_left θ 0)
  have hlt : max θ 0 < 1 / 2 := max_lt hθ (by norm_num)
  exact line_eq (hI E n v ψ hn hok)
    (mkCtx hF hS hR h22a hn hok (le_max_right _ _) hlt hW hE' hΛ (hzi E n v ψ hn hok 𝒲 hW))
    (mkCtx (𝔉 := 𝔊) hF hS hR h22a hn hok (le_max_right _ _) hlt hW hE' hΛ' (hzi E n v ψ hn hok 𝒲 hW))
    (h22b E n v ψ hn hok 𝔉 𝒲) (whittakerModelOverPlaces_inf_ne_bot h0) hG hG' s
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
section clo
variable {P : Submodule ℂ (FnL n v)} {s : ℂ} {f g : LocalEvenUnitary n v → FnL n v}
theorem smooth_section_add {F G : LocalEvenUnitary n v → FnL n v} (hF : FSmooth F) (hG : FSmooth G) : FSmooth (F + G) :=
  smooth_iff_exists_open_subgroup.2 ⟨stab F ⊓ stab G, hF.inter hG, fun j hj => by rw [rightTranslate_add, hj.1, hj.2]⟩
theorem smooth_section_smul {F : LocalEvenUnitary n v → FnL n v} (hF : FSmooth F) (c : ℂ) : FSmooth (c • F) :=
  smooth_iff_exists_open_subgroup.2 ⟨stab F, hF, fun j hj => by rw [rightTranslate_smul, mem_stab.1 hj]⟩
theorem isSec_zero : IsSec P s 0 := ⟨fun _ => zero_mem _, fun _ _ _ => by simp [rt],
  smooth_iff_exists_open_subgroup.2 ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩
theorem isSec_add (hf : IsSec P s f) (hg : IsSec P s g) : IsSec P s (f + g) :=
  ⟨fun x => add_mem (hf.1 x) (hg.1 x), fun a b x => by
    simp only [Pi.add_apply, hf.2.1 a b x, hg.2.1 a b x, rightTranslate_add, smul_add], smooth_section_add hf.2.2 hg.2.2⟩
theorem isSec_smul (hf : IsSec P s f) (c : ℂ) : IsSec P s (c • f) :=
  ⟨fun x => P.smul_mem c (hf.1 x), fun a b x => by
    simp only [Pi.smul_apply, hf.2.1 a b x, rightTranslate_smul, smul_comm c], smooth_section_smul hf.2.2 c⟩
def stF (F : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) : Subgroup (LocalEvenUnitary n v) := ⨅ z, stab (F z)
theorem mem_sectionFamilyStabilizer_iff {F : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {h} : h ∈ stF F ↔ ∀ z, rt h (F z) = F z := by
  simp [stF, Subgroup.mem_iInf, mem_stab]
theorem isOpen_sectionFamilyStabilizer {F : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (h : IsOpen {h | ∀ z, rt h (F z) = F z}) :
    IsOpen (stF F : Set (LocalEvenUnitary n v)) := by
  convert h using 1; ext x; exact mem_sectionFamilyStabilizer_iff
theorem open_of_sub {F : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (J : Subgroup (LocalEvenUnitary n v)) (hJ : IsOpen (J : Set (LocalEvenUnitary n v)))
    (h : ∀ j ∈ J, ∀ z, rt j (F z) = F z) : IsOpen {h | ∀ z, rt h (F z) = F z} := by
  have : IsOpen (stF F : Set (LocalEvenUnitary n v)) := Subgroup.isOpen_mono (H₁ := J) (fun j hj => mem_sectionFamilyStabilizer_iff.2 (h j hj)) hJ
  convert this using 1; ext x; exact mem_sectionFamilyStabilizer_iff.symm
variable {du : Bool} {F F' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
theorem flat_zero : FlatSec 𝔉 Λ du 0 :=
  ⟨fun _ => isSec_zero, fun _ _ => zero_mem _, open_of_sub ⊤ isOpen_univ fun _ _ _ => by simp [rt]⟩
theorem flat_add (h : FlatSec 𝔉 Λ du F) (h' : FlatSec 𝔉 Λ du F') : FlatSec 𝔉 Λ du (F + F') :=
  ⟨fun z => isSec_add (h.1 z) (h'.1 z), fun k hk => add_mem (h.2.1 k hk) (h'.2.1 k hk),
    open_of_sub (stF F ⊓ stF F') ((isOpen_sectionFamilyStabilizer h.2.2).inter (isOpen_sectionFamilyStabilizer h'.2.2)) fun j hj z => by
      simp only [Pi.add_apply, rightTranslate_add, mem_sectionFamilyStabilizer_iff.1 hj.1 z, mem_sectionFamilyStabilizer_iff.1 hj.2 z]⟩
theorem flat_smul (h : FlatSec 𝔉 Λ du F) (c : ℂ) : FlatSec 𝔉 Λ du (c • F) :=
  ⟨fun z => isSec_smul (h.1 z) c, fun k hk => Submodule.smul_mem _ c (h.2.1 k hk),
    open_of_sub (stF F) (isOpen_sectionFamilyStabilizer h.2.2) fun j hj z => by
      simp only [Pi.smul_apply, rightTranslate_smul, mem_sectionFamilyStabilizer_iff.1 hj z]⟩
theorem flat_sum {ι : Type} (s : Finset ι) {F : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (h : ∀ i, FlatSec 𝔉 Λ du (F i)) :
    FlatSec 𝔉 Λ du (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact flat_zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact flat_add (h i) ih
end clo
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
variable (𝔉) in
def IsIntertwiningContinuation₂ (f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (D : ZZ 𝔉 → ℂ) (G : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) : Prop :=
  Laurent (residueCardAbove v) D ∧ (∀ x a, Laurent (residueCardAbove v) fun z => G z x a) ∧ ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉,
    (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal true * s.re → ∀ x a,
    Integrable (fun b => f (fun j => z₀ j + s) ((w0 n _)⁻¹ * nH b * x) a) (volU n v) ∧
    D (fun j => z₀ j + s) * SiegelIntertwiningIntegral (f fun j => z₀ j + s) x a = G (fun j => z₀ j + s) x a
variable (Λ) in
def Rep (G : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) : Prop := ∃ (κ : Type) (_ : Fintype κ) (ρ : κ → ZZ 𝔉 → ℂ)
  (g : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v), (∀ l, Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ false (g l)) ∧
    ∀ z, G z = ∑ l, ρ l z • g l z
variable {f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {D D' c : ZZ 𝔉 → ℂ} {G G' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
theorem IsIntertwiningContinuation₂.of (hl : ∀ g, FlatSec 𝔉 Λ false g → ∀ x a, Laurent (residueCardAbove v) fun z => g z x a) {m}
    {ρ : Fin m → ZZ 𝔉 → ℂ} {g} (h : IsIntertwiningExpansion₂ 𝔉 Λ true f D ρ g) :
    IsIntertwiningContinuation₂ 𝔉 f D (fun z => ∑ l, ρ l z • g l z) ∧ Rep Λ fun z => ∑ l, ρ l z • g l z := by
  refine ⟨⟨h.1, fun x a => ?_, fun B => ?_⟩, Fin m, inferInstance, ρ, g, h.2.2.1, fun z => rfl⟩
  · simpa [Finset.sum_apply] using LC.lsum Finset.univ fun l _ => (h.2.2.1 l).1.mul (hl _ (h.2.2.1 l).2 x a)
  · obtain ⟨X, hX⟩ := h.2.2.2 B
    exact ⟨X, fun z₀ hz s hs x a => ⟨(hX z₀ hz s hs x a).1, by
      simpa [Finset.sum_apply] using (hX z₀ hz s hs x a).2⟩⟩
theorem IsIntertwiningContinuation₂.zero : IsIntertwiningContinuation₂ 𝔉 0 (fun _ => 1) 0 :=
  ⟨Laurent.const 1, fun _ _ => by simpa using Laurent.const (σ := FamilyBlockIndex 𝔉) (q := residueCardAbove v) 0, fun _ =>
    ⟨0, fun _ _ _ _ _ _ => ⟨by simpa using integrable_zero _ _ (volU n v), by simp [SiegelIntertwiningIntegral]⟩⟩⟩
theorem Rep.zero : Rep Λ (0 : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun l => l.elim, fun z => by simp⟩
theorem IsIntertwiningContinuation₂.add (h : IsIntertwiningContinuation₂ 𝔉 f D G) (h' : IsIntertwiningContinuation₂ 𝔉 f' D G') : IsIntertwiningContinuation₂ 𝔉 (f + f') D (G + G') := by
  refine ⟨h.1, fun x a => by simpa using (h.2.1 x a).add (h'.2.1 x a), fun B => ?_⟩
  obtain ⟨X, hX⟩ := h.2.2 B
  obtain ⟨X', hX'⟩ := h'.2.2 B
  refine ⟨max X X', fun z₀ hz s hs x a => ?_⟩
  have t1 := fun a => hX z₀ hz s (lt_of_le_of_lt (le_max_left _ _) hs) x a
  have t2 := fun a => hX' z₀ hz s (lt_of_le_of_lt (le_max_right _ _) hs) x a
  refine ⟨(t1 a).1.add (t2 a).1, ?_⟩
  have i1 := (t1 (dSign n _ * stU a)).1
  have i2 := (t2 (dSign n _ * stU a)).1
  have e : SiegelIntertwiningIntegral ((f + f') fun j => z₀ j + s) x a = SiegelIntertwiningIntegral (f fun j => z₀ j + s) x a + SiegelIntertwiningIntegral (f' fun j => z₀ j + s) x a := by
    simp only [SiegelIntertwiningIntegral, Pi.add_apply]; exact integral_add i1 i2
  rw [e, mul_add, (t1 a).2, (t2 a).2]; rfl
theorem IsIntertwiningContinuation₂.smul (h : IsIntertwiningContinuation₂ 𝔉 f D G) (hc : Laurent (residueCardAbove v) c) : IsIntertwiningContinuation₂ 𝔉 (fun z => c z • f z) D (fun z => c z • G z) := by
  refine ⟨h.1, fun x a => by simpa using hc.mul (h.2.1 x a), fun B => ?_⟩
  obtain ⟨X, hX⟩ := h.2.2 B
  refine ⟨X, fun z₀ hz s hs x a => ⟨by simpa using (hX z₀ hz s hs x a).1.const_mul (c fun j => z₀ j + s), ?_⟩⟩
  have e : SiegelIntertwiningIntegral (c (fun j => z₀ j + s) • f fun j => z₀ j + s) x a = c (fun j => z₀ j + s) * SiegelIntertwiningIntegral (f fun j => z₀ j + s) x a := by
    simp only [SiegelIntertwiningIntegral, Pi.smul_apply, smul_eq_mul]; exact integral_const_mul _ _
  rw [e, mul_left_comm, (hX z₀ hz s hs x a).2]; rfl
theorem IsIntertwiningContinuation₂.den (h : IsIntertwiningContinuation₂ 𝔉 f D G) (hc : Laurent (residueCardAbove v) c) : IsIntertwiningContinuation₂ 𝔉 f (fun z => c z * D z) (fun z => c z • G z) := by
  refine ⟨hc.mul h.1, fun x a => by simpa using hc.mul (h.2.1 x a), fun B => ?_⟩
  obtain ⟨X, hX⟩ := h.2.2 B
  exact ⟨X, fun z₀ hz s hs x a => ⟨(hX z₀ hz s hs x a).1, by
    rw [mul_assoc, (hX z₀ hz s hs x a).2]; rfl⟩⟩
theorem IsIntertwiningContinuation₂.den' (h : IsIntertwiningContinuation₂ 𝔉 f D G) (hc : Laurent (residueCardAbove v) c) : IsIntertwiningContinuation₂ 𝔉 f (fun z => D z * c z) (fun z => c z • G z) := by
  refine ⟨h.1.mul hc, fun x a => by simpa using hc.mul (h.2.1 x a), fun B => ?_⟩
  obtain ⟨X, hX⟩ := h.2.2 B
  exact ⟨X, fun z₀ hz s hs x a => ⟨(hX z₀ hz s hs x a).1, by
    rw [mul_right_comm, (hX z₀ hz s hs x a).2, mul_comm]; rfl⟩⟩
theorem IsIntertwiningContinuation₂.congr (h : IsIntertwiningContinuation₂ 𝔉 f D G) {f₁ : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (e : ∀ z, f₁ z = f z) : IsIntertwiningContinuation₂ 𝔉 f₁ D G := by
  have : f₁ = f := funext e
  subst this; exact h
theorem IsIntertwiningContinuation₂.trans (h : IsIntertwiningContinuation₂ 𝔉 f D G) (y : LocalEvenUnitary n v) :
    IsIntertwiningContinuation₂ 𝔉 (fun z => SymplecticTransfer.rt y (f z)) D (fun z => SymplecticTransfer.rt y (G z)) := by
  refine ⟨h.1, fun x a => ?_, fun B => ?_⟩
  · exact h.2.1 (x * y) a
  obtain ⟨X, hX⟩ := h.2.2 B
  refine ⟨X, fun z₀ hz s hs x a => ?_⟩
  obtain ⟨i1, e1⟩ := hX z₀ hz s hs (x * y) a
  refine ⟨?_, ?_⟩
  · simpa only [SymplecticTransfer.rt, mul_assoc] using i1
  · have : SiegelIntertwiningIntegral (SymplecticTransfer.rt y (f fun j => z₀ j + s)) x a = SiegelIntertwiningIntegral (f fun j => z₀ j + s) (x * y) a := by
      simp only [SiegelIntertwiningIntegral, SymplecticTransfer.rt, mul_assoc]
    rw [this, e1]; rfl
theorem Rep.add (h : Rep Λ G) (h' : Rep Λ G') : Rep Λ (G + G') := by
  obtain ⟨κ, _, ρ, g, hg, e⟩ := h
  obtain ⟨κ', _, ρ', g', hg', e'⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim ρ ρ', Sum.elim g g', fun l => by cases l <;> simp [hg, hg'],
    fun z => by simp [Fintype.sum_sum_type, e, e']⟩
theorem Rep.smul (h : Rep Λ G) (hc : Laurent (residueCardAbove v) c) : Rep Λ fun z => c z • G z := by
  obtain ⟨κ, _, ρ, g, hg, e⟩ := h
  exact ⟨κ, inferInstance, fun l z => c z * ρ l z, g, fun l => ⟨hc.mul (hg l).1, (hg l).2⟩,
    fun z => by simp [e, Finset.smul_sum, smul_smul]⟩
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
variable {f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {D D' c : ZZ 𝔉 → ℂ} {G G' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
theorem IsIntertwiningContinuation₂.eq_line {y : ZZ 𝔉} (e : ∀ s : ℂ, f' (fun j => y j + s) = f (fun j => y j + s))
    (h : IsIntertwiningContinuation₂ 𝔉 f D G) (h' : IsIntertwiningContinuation₂ 𝔉 f' D' G') (x a) : D' y * G y x a = D y * G' y x a := by
  have hq := hq v
  obtain ⟨B, hB⟩ := exists_bound_abs_re y
  obtain ⟨X, hX⟩ := h.2.2 B
  obtain ⟨X', hX'⟩ := h'.2.2 B
  have := LF.eq_of_half ((ldiff hq h'.1 y).mul (ldiff hq (h.2.1 x a) y))
    ((ldiff hq h.1 y).mul (ldiff hq (h'.2.1 x a) y)) (dualSignReal true) (max X X') (by simp [dualSignReal]) fun s hs => by
    have e1 := (hX y hB s (lt_of_le_of_lt (le_max_left _ _) hs) x a).2
    have e2 := (hX' y hB s (lt_of_le_of_lt (le_max_right _ _) hs) x a).2
    rw [e s] at e2
    show D' (fun i => y i + s) * G (fun i => y i + s) x a = D (fun i => y i + s) * G' (fun i => y i + s) x a
    rw [← e1, ← e2]; ring
  simpa using congrFun this 0
theorem IsIntertwiningContinuation₂.sum {ι : Type} (s : Finset ι) (c : ι → ZZ 𝔉 → ℂ) (hc : ∀ i, Laurent (residueCardAbove v) (c i))
    (F : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (D : ι → ZZ 𝔉 → ℂ) (G : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v)
    (h : ∀ i, IsIntertwiningContinuation₂ 𝔉 (F i) (D i) (G i)) (hr : ∀ i, Rep Λ (G i)) :
    ∃ G', IsIntertwiningContinuation₂ 𝔉 (fun z => ∑ i ∈ s, c i z • F i z) (fun z => ∏ i ∈ s, D i z) G' ∧ Rep Λ G' ∧
      ∀ z, (∀ i ∈ s, D i z ≠ 0) → (∏ i ∈ s, D i z)⁻¹ • G' z = ∑ i ∈ s, c i z • ((D i z)⁻¹ • G i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact ⟨0, IsIntertwiningContinuation₂.zero.congr fun z => rfl, Rep.zero, fun z _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨G', h1, h2, h3⟩ := ih
    have lP : Laurent (residueCardAbove v) fun z => ∏ j ∈ s, D j z := LC.laurent_finset_prod₂ s fun j _ => (h j).1
    have A := ((h i).smul (hc i)).den' lP
    have B := h1.den (h i).1
    refine ⟨_, ?_, (((hr i).smul (hc i)).smul lP).add (h2.smul (h i).1), fun z hz => ?_⟩
    · have : (fun z => ∏ i ∈ insert i s, D i z) = fun z => D i z * ∏ j ∈ s, D j z :=
        funext fun z => Finset.prod_insert hi
      rw [this]
      exact (A.add B).congr fun z => by simp only [Finset.sum_insert hi, Pi.add_apply]
    · have h0 : D i z ≠ 0 := hz i (Finset.mem_insert_self _ _)
      have hs : ∀ j ∈ s, D j z ≠ 0 := fun j hj => hz j (Finset.mem_insert_of_mem hj)
      have hP : ∏ j ∈ s, D j z ≠ 0 := Finset.prod_ne_zero_iff.2 hs
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, Pi.add_apply]
      rw [← h3 z hs, smul_add]
      congr 1
      · rw [smul_smul, smul_smul, smul_smul]; congr 1; field_simp
      · rw [smul_smul]; congr 1; field_simp
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
instance localAlgebra_secondCountableTopology : SecondCountableTopology (SemilocalCompletion v) := inferInstanceAs (SecondCountableTopology ((w : Ov v) → Fv E w.1))
instance glSecondCountable {ι : Type} [Fintype ι] [DecidableEq ι] : SecondCountableTopology (GL ι (SemilocalCompletion v)) :=
  have : SecondCountableTopology (Matrix ι ι (SemilocalCompletion v))ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix ι ι (SemilocalCompletion v))).symm.isEmbedding.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
variable (𝔉 Λ) in
def Good (y : ZZ 𝔉) : Prop := ∀ f, FlatSec 𝔉 Λ true f → ∃ D G, IsIntertwiningContinuation₂ 𝔉 f D G ∧ Rep Λ G ∧ D y ≠ 0
variable (𝔉 Λ) in
def DualFlatSectionsOfLevel (J : Subgroup (LocalEvenUnitary n v)) : Submodule ℂ (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) where
  carrier := {f | FlatSec 𝔉 Λ true f ∧ ∀ j ∈ J, ∀ z, SymplecticTransfer.rt j (f z) = f z}
  zero_mem' := ⟨flat_zero, fun _ _ _ => by simp [SymplecticTransfer.rt]⟩
  add_mem' := fun {a b} ha hb => ⟨flat_add ha.1 hb.1, fun j hj z => by
    simp only [Pi.add_apply, rightTranslate_add, ha.2 j hj z, hb.2 j hj z]⟩
  smul_mem' := fun c f hf => ⟨flat_smul hf.1 c, fun j hj z => by
    simp only [Pi.smul_apply, rightTranslate_smul, hf.2 j hj z]⟩
theorem level_den (api : FlatFamilyAndSectionProperties ψ 𝔉 Λ)
    (rat : ∀ f, FlatSec 𝔉 Λ true f → ∃ D m, ∃ (ρ : Fin m → ZZ 𝔉 → ℂ), ∃ g, IsIntertwiningExpansion₂ 𝔉 Λ true f D ρ g)
    (J : Subgroup (LocalEvenUnitary n v)) (hJ : IsOpen (J : Set (LocalEvenUnitary n v))) :
    ∃ D, Laurent (residueCardAbove v) D ∧ NonzeroOnDiagonalLines D ∧ ∀ f ∈ DualFlatSectionsOfLevel 𝔉 Λ J, ∃ G, IsIntertwiningContinuation₂ 𝔉 f D G ∧ Rep Λ G := by
  obtain ⟨X, hX, hsub⟩ := (api true).2.adm J hJ
  have hle : DualFlatSectionsOfLevel 𝔉 Λ J ≤ X := fun f hf => hsub f hf.1 fun z j hj => hf.2 j hj z
  haveI : FiniteDimensional ℂ (DualFlatSectionsOfLevel 𝔉 Λ J) := Submodule.finiteDimensional_of_le hle
  let bs := Module.finBasis ℂ (DualFlatSectionsOfLevel 𝔉 Λ J)
  have hl := (api false).2.lau
  have : ∀ i, ∃ D G, IsIntertwiningContinuation₂ 𝔉 (bs i).1 D G ∧ Rep Λ G ∧ NonzeroOnDiagonalLines D := fun i => by
    obtain ⟨D, m, ρ, g, hM⟩ := rat _ (bs i).2.1
    exact ⟨D, _, (IsIntertwiningContinuation₂.of hl hM).1, (IsIntertwiningContinuation₂.of hl hM).2, hM.2.1⟩
  choose D G hM hR hN using this
  refine ⟨fun z => ∏ i, D i z, LC.laurent_finset_prod₂ _ fun i _ => (hM i).1,
    nonzeroOnDiagonalLines_prod (hq v) _ (fun i => (hM i).1) fun i _ => hN i, fun f hf => ?_⟩
  obtain ⟨G', h1, h2, -⟩ := IsIntertwiningContinuation₂.sum Finset.univ (fun i _ => bs.repr ⟨f, hf⟩ i) (fun i => Laurent.const _)
    (fun i => (bs i).1) D G hM hR
  refine ⟨G', h1.congr fun z => ?_, h2⟩
  have := congrFun (congrArg Subtype.val (bs.sum_repr ⟨f, hf⟩)) z
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at this
  exact this.symm
theorem good_ae (api : FlatFamilyAndSectionProperties ψ 𝔉 Λ)
    (rat : ∀ f, FlatSec 𝔉 Λ true f → ∃ D m, ∃ (ρ : Fin m → ZZ 𝔉 → ℂ), ∃ g, IsIntertwiningExpansion₂ 𝔉 Λ true f D ρ g)
    (z : ZZ 𝔉) : {t : ℝ | ¬ Good 𝔉 Λ fun j => z j + (t : ℂ)}.Countable := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis (LocalEvenUnitary n v)
  have key : ∀ B ∈ b, (1 : LocalEvenUnitary n v) ∈ B → ∃ D, Laurent (residueCardAbove v) D ∧ NonzeroOnDiagonalLines D ∧
      ∀ f ∈ DualFlatSectionsOfLevel 𝔉 Λ (Subgroup.closure B), ∃ G, IsIntertwiningContinuation₂ 𝔉 f D G ∧ Rep Λ G := fun B hB h1 =>
    level_den api rat _ (Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset ((hb.isOpen hB).mem_nhds h1) Subgroup.subset_closure))
  choose! D hD using key
  refine (hbc.biUnion (t := fun B _ => {t : ℝ | (1 : LocalEvenUnitary n v) ∈ B ∧ D B (fun j => z j + (t : ℂ)) = 0})
    fun B hB => ?_).mono ?_
  · by_cases h1 : (1 : LocalEvenUnitary n v) ∈ B
    · obtain ⟨lD, nD, -⟩ := hD B hB h1
      have hz := SymplecticTransfer.GlobalIntertwining.zeros_count (ldiff (hq v) lD z) fun h => by
        obtain ⟨s, hs⟩ := nD z; exact hs (congrFun h s)
      exact (hz.preimage Complex.ofReal_injective).mono fun t ht => ht.2
    · exact Set.countable_empty.mono fun t ht => h1 ht.1
  · intro t ht
    by_contra hc
    simp only [Set.mem_iUnion, not_exists] at hc
    refine ht fun f hf => ?_
    obtain ⟨B, hB, h1, hsub⟩ := hb.exists_subset_of_mem_open (a := (1 : LocalEvenUnitary n v))
      (mem_sectionFamilyStabilizer_iff.2 fun z => rightTranslate_one₃ _) (isOpen_sectionFamilyStabilizer hf.2.2)
    have hJ : Subgroup.closure B ≤ stF f := (Subgroup.closure_le _).2 hsub
    obtain ⟨G, hG, hR⟩ := (hD B hB h1).2.2 f ⟨hf, fun j hj z => mem_sectionFamilyStabilizer_iff.1 (hJ hj) z⟩
    exact ⟨D B, G, hG, hR, fun e => hc B hB ⟨h1, e⟩⟩
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
variable {f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {D D' : ZZ 𝔉 → ℂ} {G G' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
theorem IsIntertwiningContinuation₂.comb (h : IsIntertwiningContinuation₂ 𝔉 f D G) (h' : IsIntertwiningContinuation₂ 𝔉 f' D' G') :
    IsIntertwiningContinuation₂ 𝔉 (f + f') (fun z => D z * D' z) (fun z => D' z • G z + D z • G' z) :=
  (h.den' h'.1).add (h'.den h.1)
variable (Λ) in
def Lop (y : ZZ 𝔉) (φ : LocalEvenUnitary n v → FnL n v) : LocalEvenUnitary n v → FnL n v := by
  classical
  exact if h : ∃ p : (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) × (ZZ 𝔉 → ℂ) × (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      FlatSec 𝔉 Λ true p.1 ∧ p.1 y = φ ∧ IsIntertwiningContinuation₂ 𝔉 p.1 p.2.1 p.2.2 ∧ Rep Λ p.2.2 ∧ p.2.1 y ≠ 0
    then (h.choose.2.1 y)⁻¹ • h.choose.2.2 y else 0
variable (hIw : IwasawaProperties n v) (api : FlatFamilyAndSectionProperties ψ 𝔉 Λ)
include hIw api
theorem Lop_eq {y : ZZ 𝔉} {φ} (hf : FlatSec 𝔉 Λ true f) (e : f y = φ) (hM : IsIntertwiningContinuation₂ 𝔉 f D G) (hR : Rep Λ G)
    (hD : D y ≠ 0) : Lop Λ y φ = (D y)⁻¹ • G y := by
  classical
  have h : ∃ p : (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) × (ZZ 𝔉 → ℂ) × (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      FlatSec 𝔉 Λ true p.1 ∧ p.1 y = φ ∧ IsIntertwiningContinuation₂ 𝔉 p.1 p.2.1 p.2.2 ∧ Rep Λ p.2.2 ∧ p.2.1 y ≠ 0 :=
    ⟨(f, D, G), hf, e, hM, hR, hD⟩
  rw [Lop, dif_pos h]
  obtain ⟨hf', e', hM', -, hD'⟩ := h.choose_spec
  have ln := sec_line hIw (api true).2 (api true).2 hf' hf (e.trans e'.symm)
  funext x a
  have := IsIntertwiningContinuation₂.eq_line ln hM' hM x a
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this
theorem Lop_ex {y : ZZ 𝔉} (hG : Good 𝔉 Λ y) {φ} (hφ : IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 φ) :
    ∃ f D G, FlatSec 𝔉 Λ true f ∧ f y = φ ∧ IsIntertwiningContinuation₂ 𝔉 f D G ∧ Rep Λ G ∧ D y ≠ 0 := by
  obtain ⟨f, hf, e⟩ := (api true).2.ext y φ hφ
  obtain ⟨D, G, hM, hR, hD⟩ := hG f hf
  exact ⟨f, D, G, hf, e, hM, hR, hD⟩
theorem Lop_add {y : ZZ 𝔉} (hG : Good 𝔉 Λ y) {φ φ'} (hφ : IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 φ)
    (hφ' : IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 φ') : Lop Λ y (φ + φ') = Lop Λ y φ + Lop Λ y φ' := by
  obtain ⟨f, D, G, hf, e, hM, hR, hD⟩ := Lop_ex hIw api hG hφ
  obtain ⟨f', D', G', hf', e', hM', hR', hD'⟩ := Lop_ex hIw api hG hφ'
  rw [Lop_eq hIw api hf e hM hR hD, Lop_eq hIw api hf' e' hM' hR' hD',
    Lop_eq hIw api (flat_add hf hf') (by rw [Pi.add_apply, e, e']) (hM.comb hM')
      ((hR.smul hM'.1).add (hR'.smul hM.1)) (mul_ne_zero hD hD')]
  simp only [Pi.add_apply, smul_add, smul_smul]
  congr 2 <;> field_simp
theorem Lop_smul {y : ZZ 𝔉} (hG : Good 𝔉 Λ y) {φ} (hφ : IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 φ) (c : ℂ) :
    Lop Λ y (c • φ) = c • Lop Λ y φ := by
  obtain ⟨f, D, G, hf, e, hM, hR, hD⟩ := Lop_ex hIw api hG hφ
  rw [Lop_eq hIw api hf e hM hR hD, Lop_eq hIw api (flat_smul hf c) (by rw [Pi.smul_apply, e])
    ((hM.smul (Laurent.const c)).congr fun z => rfl) (hR.smul (Laurent.const c)) hD, smul_comm]
theorem Lop_rep {y : ZZ 𝔉} (hG : Good 𝔉 Λ y) {φ} (hφ : IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 φ) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℂ) (g : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      (∀ l, FlatSec 𝔉 Λ false (g l)) ∧ Lop Λ y φ = ∑ l, c l • g l y := by
  obtain ⟨f, D, G, hf, e, hM, hR, hD⟩ := Lop_ex hIw api hG hφ
  obtain ⟨κ, _, ρ, g, hg, eG⟩ := hR
  refine ⟨κ, inferInstance, fun l => (D y)⁻¹ * ρ l y, g, fun l => (hg l).2, ?_⟩
  rw [Lop_eq hIw api hf e hM ⟨κ, inferInstance, ρ, g, hg, eG⟩ hD, eG, Finset.smul_sum]
  simp only [smul_smul]
theorem sectionOperator_rightTranslate {y : ZZ 𝔉} (hG : Good 𝔉 Λ y) {φ} (hφ : IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 φ) (x : LocalEvenUnitary n v) :
    Lop Λ y (SymplecticTransfer.rt x φ) = SymplecticTransfer.rt x (Lop Λ y φ) := by
  obtain ⟨f, D, G, hf, e, hM, hR, hD⟩ := Lop_ex hIw api hG hφ
  obtain ⟨m, r, f', h1, h2⟩ := (api true).2.tr f hf x
  have : ∀ l, ∃ D G, IsIntertwiningContinuation₂ 𝔉 (f' l) D G ∧ Rep Λ G ∧ D y ≠ 0 := fun l => hG _ (h1 l).2
  choose Dl Gl hMl hRl hDl using this
  obtain ⟨GA, hA, -, vA⟩ := IsIntertwiningContinuation₂.sum Finset.univ r (fun l => (h1 l).1) f' Dl Gl hMl hRl
  obtain ⟨GB, hB, rB, vB⟩ := IsIntertwiningContinuation₂.sum Finset.univ (fun l _ => r l y) (fun l => Laurent.const _) f' Dl Gl hMl hRl
  have hD0 : ∏ l, Dl l y ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hDl l
  have fB : FlatSec 𝔉 Λ true fun z => ∑ l, r l y • f' l z := by
    have : (fun z => ∑ l, r l y • f' l z) = ∑ l, r l y • f' l := by
      funext z; simp [Finset.sum_apply]
    rw [this]; exact flat_sum _ fun l => flat_smul (h1 l).2 _
  rw [Lop_eq hIw api fB (by rw [← h2 y, e]) hB rB hD0, vB y fun l _ => hDl l,
    Lop_eq hIw api hf e hM hR hD]
  have eq := IsIntertwiningContinuation₂.eq_line (y := y) (fun s => (h2 _).symm) (hM.trans x) hA
  rw [← vA y fun l _ => hDl l]
  funext x' a
  have := eq x' a
  simp only [Pi.smul_apply, smul_eq_mul, SymplecticTransfer.rt] at this ⊢
  field_simp
  linear_combination -this
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}
theorem absDet_mul₃ (g a : LocalSiegelLevi n v) : abA (g * a) = abA g * abA a := by
  simp only [abA, Units.val_mul, Matrix.det_mul, map_mul, norm_mul, Finset.prod_mul_distrib]
theorem absDet_levi_pos (a : LocalSiegelLevi n v) : 0 < abA a := by
  refine Finset.prod_pos fun w _ => norm_pos_iff.2 ?_
  have : IsUnit a.val.det := (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit
  exact ((this.map (evO w)).ne_zero)
def tw (t : ℝ) (φ : LocalEvenUnitary n v → FnL n v) : LocalEvenUnitary n v → FnL n v := fun x g => (abA g : ℂ) ^ (t : ℂ) * φ x g
theorem twist_rightTranslate₂ (t : ℝ) (x : LocalEvenUnitary n v) (φ : LocalEvenUnitary n v → FnL n v) : tw t (SymplecticTransfer.rt x φ) = SymplecticTransfer.rt x (tw t φ) := rfl
theorem tw_add (t : ℝ) (φ φ' : LocalEvenUnitary n v → FnL n v) : tw t (φ + φ') = tw t φ + tw t φ' := by
  funext x g; simp [tw, mul_add]
theorem tw_smul (t : ℝ) (c : ℂ) (φ : LocalEvenUnitary n v → FnL n v) : tw t (c • φ) = c • tw t φ := by
  funext x g; simp [tw]; ring
theorem cpow_absDet_mul (g a : LocalSiegelLevi n v) (r : ℂ) : ((abA (g * a) : ℝ) : ℂ) ^ r = (abA g : ℂ) ^ r * (abA a : ℂ) ^ r := by
  rw [absDet_mul₃, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (absDet_levi_pos g).le (absDet_levi_pos a).le]
theorem tw_sec (api : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {z : ZZ 𝔉} {t : ℝ} {φ} (h : IsSec (WhittakerModelOverPlaces 𝔉 ψ true z) t φ) :
    IsSec (WhittakerModelOverPlaces 𝔉 ψ true fun j => z j + ((-t : ℝ) : ℂ)) 0 (tw t φ) := by
  have fl := (api true).1
  refine ⟨fun x => ?_, fun a b x => ?_, smooth_iff_exists_open_subgroup.2 ⟨stab φ, h.2.2, fun j hj => by
    rw [← twist_rightTranslate₂, mem_stab.1 hj]⟩⟩
  · obtain ⟨F, hF, e⟩ := fl.surj z _ (h.1 x)
    have := fl.line F hF z ((-t : ℝ) : ℂ)
    have e2 : boolSignComplex true * ((-t : ℝ) : ℂ) = t := by simp [boolSignComplex]
    have : tw t φ x = F fun j => z j + ((-t : ℝ) : ℂ) := by
      funext g; rw [fl.line F hF z _ g, e2, e]; rfl
    rw [this]; exact fl.mem F hF _
  · funext g
    have e1 := congrFun (h.2.1 a b x) g
    simp only [tw, Pi.smul_apply, smul_eq_mul, SymplecticTransfer.rt] at e1 ⊢
    rw [e1, cpow_absDet_mul, zero_add,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (absDet_levi_pos a).ne')]
    ring
def ZetaConverges (W : LocalOddUnitary n v → ℂ) (F : LocalEvenUnitary n v → FnL n v) : Prop := ZetaIntegrableOnCosets W F ∧ zetaIntegrandNorm W F < ⊤
variable {W W' : LocalOddUnitary n v → ℂ} {F F' : LocalEvenUnitary n v → FnL n v}
theorem ZetaConverges.add (h : ZetaConverges W F) (h' : ZetaConverges W F') : ZetaConverges W (F + F') ∧ EvenUnitaryZetaIntegral W (F + F') = EvenUnitaryZetaIntegral W F + EvenUnitaryZetaIntegral W F' := by
  have e : (fun x => W (emb x) * (F + F') x 1) = fun x => W (emb x) * F x 1 + W (emb x) * F' x 1 := by
    funext x; simp [mul_add]
  unfold ZetaConverges ZetaIntegrableOnCosets EvenUnitaryZetaIntegral zetaIntegrandNorm at *
  rw [e]
  exact ⟨⟨h.1.add h'.1, quotientNorm_add_lt_top h.1 h.2 h'.2⟩, quotientIntegral_add_of_integrableOnCosets h.1 h'.1 h.2 h'.2⟩
theorem ZetaConverges.smul (h : ZetaConverges W F) (c : ℂ) : ZetaConverges W (c • F) ∧ EvenUnitaryZetaIntegral W (c • F) = c * EvenUnitaryZetaIntegral W F := by
  have e : (fun x => W (emb x) * (c • F) x 1) = fun x => c * (W (emb x) * F x 1) := by
    funext x; simp; ring
  unfold ZetaConverges ZetaIntegrableOnCosets EvenUnitaryZetaIntegral zetaIntegrandNorm at *
  rw [e]
  exact ⟨⟨h.1.mul c, quotientNorm_const_mul_lt_top c h.2⟩, quotientIntegral_mul_left c _⟩
theorem ZetaConverges.evenUnitaryZetaIntegral_add_left (h : ZetaConverges W F) (h' : ZetaConverges W' F) : EvenUnitaryZetaIntegral (W + W') F = EvenUnitaryZetaIntegral W F + EvenUnitaryZetaIntegral W' F := by
  have e : (fun x => (W + W') (emb x) * F x 1) = fun x => W (emb x) * F x 1 + W' (emb x) * F x 1 := by
    funext x; simp [add_mul]
  unfold ZetaConverges ZetaIntegrableOnCosets EvenUnitaryZetaIntegral zetaIntegrandNorm at *
  rw [e]
  exact quotientIntegral_add_of_integrableOnCosets h.1 h'.1 h.2 h'.2
theorem ZH_smul_left (c : ℂ) (W : LocalOddUnitary n v → ℂ) (F : LocalEvenUnitary n v → FnL n v) : EvenUnitaryZetaIntegral (c • W) F = c * EvenUnitaryZetaIntegral W F := by
  have e : (fun x => (c • W) (emb x) * F x 1) = fun x => c * (W (emb x) * F x 1) := by
    funext x; simp; ring
  unfold EvenUnitaryZetaIntegral; rw [e]; exact quotientIntegral_mul_left c _
theorem ZetaConverges.sum {κ : Type} [Fintype κ] (c : κ → ℂ) {F : κ → LocalEvenUnitary n v → FnL n v} (h : ∀ l, ZetaConverges W (F l)) :
    ZetaConverges W (∑ l, c l • F l) := by
  classical
  have : ∀ s : Finset κ, ZetaConverges W (∑ l ∈ s, c l • F l) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => by simpa using integrable_zero _ _ _, by simp [zetaIntegrandNorm, doubleCosetNormIntegral]⟩
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact (((h i).smul _).1.add ih).1
  exact this _
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem q1 (v : V E) : 1 < residueCardAbove v := one_lt_residueCard₇ _
theorem absDet_pos₄ {ι : Type} [Fintype ι] [DecidableEq ι] (a : GL ι (SemilocalCompletion v)) : 0 < abA a := by
  refine Finset.prod_pos fun w _ => norm_pos_iff.2 ?_
  have h : IsUnit a.val.det := by rw [← GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  exact (h.map (evO w)).ne_zero
@[simp] theorem absDet_one₄ {ι : Type} [Fintype ι] [DecidableEq ι] : abA (1 : GL ι (SemilocalCompletion v)) = 1 := by simp [abA]
theorem siegelUnipotent_semilocal_zero : nH (0 : Skew n (SemilocalCompletion v)) = 1 := Subtype.ext (Units.ext (by simp [nH, mkU, fromBlocks_one]))
section ht
variable (hI : IwasawaProperties n v)
include hI
theorem ht_K {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) : LocalSiegelHeight k = 1 := by
  have := hI.2.2.2.1 1 0 k hk
  rw [map_one, siegelUnipotent_semilocal_zero, one_mul, one_mul] at this
  rw [this, absDet_one₄]
theorem ht_pos (x : LocalEvenUnitary n v) : 0 < LocalSiegelHeight x := by
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  rw [hI.2.2.2.1 a b k hk]; exact absDet_pos₄ a
theorem height_mul_of_mem_integralPoints (x : LocalEvenUnitary n v) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) : LocalSiegelHeight (x * k) = LocalSiegelHeight x := by
  obtain ⟨a, b, k', hk', rfl⟩ := hI.2.1 x
  rw [mul_assoc (mH a * nH b), hI.2.2.2.1 a b _ ((EvenUnitaryIntegralPoints n v).mul_mem hk' hk), hI.2.2.2.1 a b k' hk']
end ht
theorem fin_reps {X : Type} {ι : Type} [Finite ι] {K : Set (LocalEvenUnitary n v)} (hK : IsCompact K) {f : ι → LocalEvenUnitary n v → X}
    (hf : ∀ i, FSmooth (f i)) : ∃ T : Finset (LocalEvenUnitary n v), (∀ t ∈ T, t ∈ K) ∧ ∀ k ∈ K, ∃ t ∈ T, ∀ i, f i k = f i t := by
  classical
  let U : Set (LocalEvenUnitary n v) := ⋂ i, {h | rt h (f i) = f i}
  have hU : IsOpen U := isOpen_iInter_of_finite hf
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun t : K => {x | t.1⁻¹ * x ∈ U})
    (fun t => hU.preimage (continuous_const.mul continuous_id)) (fun k hk => Set.mem_iUnion.2 ⟨⟨k, hk⟩, by
      simp only [Set.mem_setOf_eq, inv_mul_cancel, U, Set.mem_iInter]; intro i; exact rightTranslate_one₃ _⟩)
  refine ⟨T.image Subtype.val, fun t ht => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ht; exact t.2, fun k hk => ?_⟩
  obtain ⟨t, ht, hkt⟩ := Set.mem_iUnion₂.1 (hT hk)
  refine ⟨t.1, Finset.mem_image_of_mem _ ht, fun i => ?_⟩
  have h1 : rt (t.1⁻¹ * k) (f i) = f i := Set.mem_iInter.1 hkt i
  have := congrFun h1 t.1
  simp only [rightTranslate_apply₂, mul_inv_cancel_left] at this
  exact this
theorem fs_add {X : Type} [Add X] {f g : LocalEvenUnitary n v → X} (hf : FSmooth f) (hg : FSmooth g) : FSmooth (f + g) := by
  apply smooth_of_eventually_rightTranslate_eq
  filter_upwards [hf.mem_nhds (show (1 : LocalEvenUnitary n v) ∈ {h | rt h f = f} from rightTranslate_one₃ f),
    hg.mem_nhds (show (1 : LocalEvenUnitary n v) ∈ {h | rt h g = g} from rightTranslate_one₃ g)] with j a b
  funext x; have := congrFun a x; have := congrFun b x; simp_all [rt]
theorem fs_smul {f : LocalEvenUnitary n v → FnL n v} (hf : FSmooth f) (c : ℂ) : FSmooth (c • f) := by
  apply smooth_of_eventually_rightTranslate_eq
  filter_upwards [hf.mem_nhds (show (1 : LocalEvenUnitary n v) ∈ {h | rt h f = f} from rightTranslate_one₃ f)] with j a
  funext x; have := congrFun a x; simp_all [rt]
theorem fs_zero : FSmooth (0 : LocalEvenUnitary n v → FnL n v) := by
  apply smooth_of_eventually_rightTranslate_eq; exact Eventually.of_forall fun j => rfl
variable {P : Submodule ℂ (FnL n v)} {s : ℂ}
theorem sec_add {f g} (hf : IsSec P s f) (hg : IsSec P s g) : IsSec P s (f + g) :=
  ⟨fun x => P.add_mem (hf.1 x) (hg.1 x), fun a b x => by
    funext c; simp [rt, hf.2.1 a b x, hg.2.1 a b x, mul_add], fs_add hf.2.2 hg.2.2⟩
theorem sec_smul {f} (hf : IsSec P s f) (c : ℂ) : IsSec P s (c • f) :=
  ⟨fun x => P.smul_mem c (hf.1 x), fun a b x => by
    funext g; simp [rt, hf.2.1 a b x]; ring, fs_smul hf.2.2 c⟩
theorem sec_zero : IsSec P s 0 := ⟨fun _ => P.zero_mem, fun a b x => by funext g; simp [rt], fs_zero⟩
theorem sec_sum {ι : Type} (t : Finset ι) {f : ι → LocalEvenUnitary n v → FnL n v} (h : ∀ l, IsSec P s (f l)) (r : ι → ℂ) :
    IsSec P s (∑ l ∈ t, r l • f l) :=
  Finset.sum_induction _ _ (fun _ _ a b => sec_add a b) sec_zero fun l _ => sec_smul (h l) _
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
def boolSignInt (du : Bool) : ℤ := if du then -1 else 1
theorem intCast_boolSignInt (du : Bool) : ((boolSignInt du : ℤ) : ℂ) = boolSignComplex du := by cases du <;> simp [boolSignInt, boolSignComplex]
variable (𝔉) in
def holomorphicSectionCombination (du : Bool) (y : ZZ 𝔉) {ι : Type} [Fintype ι] (r : ι → ZZ 𝔉 → ℂ) (f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (s : ℂ) :
    LocalEvenUnitary n v → FnL n v := fun x => ((LocalSiegelHeight x : ℂ) ^ (boolSignComplex du * s)) • ∑ l, r l (fun j => y j + s) • f l y x
theorem sectionCombination_of_mem_maximalCompact (hI : IwasawaProperties n v) {du y} {ι : Type} [Fintype ι] {r f s} {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    holomorphicSectionCombination 𝔉 du y (ι := ι) r f s k = ∑ l, r l (fun j => y j + s) • f l y k := by
  simp [holomorphicSectionCombination, ht_K hI hk]
theorem sectionCombination_one (hI : IwasawaProperties n v) {du y} {ι : Type} [Fintype ι] {r f s} :
    holomorphicSectionCombination 𝔉 du y (ι := ι) r f s 1 = ∑ l, r l (fun j => y j + s) • f l y 1 := sectionCombination_of_mem_maximalCompact hI (one_mem _)
theorem holomorphicSectionCombination_isHolomorphic (hI : IwasawaProperties n v) (hKo : IsOpen (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v))) (hKc : IsCompact (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)))
    {du : Bool} (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (hS : FlatSectionProperties ψ 𝔉 Λ du) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0)
    {ι : Type} [Fintype ι] {r : ι → ZZ 𝔉 → ℂ} (hr : ∀ l, LocalFactorsTheory.Laurent (residueCardAbove v) (r l)) {f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf : ∀ l, FlatSec 𝔉 Λ du (f l)) : HolSec (WhittakerModelOverPlaces 𝔉 ψ du y) b0 (boolSignInt du) (holomorphicSectionCombination 𝔉 du y r f) := by
  classical
  refine ⟨fun s _ => ?_, fun x a => ?_, ?_, fun ς hς => ?_⟩
  · have e : holomorphicSectionCombination 𝔉 du y r f s = ∑ l ∈ Finset.univ, r l (fun j => y j + s) •
        fun x => (LocalSiegelHeight x : ℂ) ^ (boolSignComplex du * s) • f l y x := by
      funext x; simp only [holomorphicSectionCombination, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
    rw [e, intCast_boolSignInt]
    exact sec_sum _ (fun l => (hS.line (f l) (hf l) y s).1) _
  · refine Differentiable.differentiableOn fun s => ?_
    simp only [holomorphicSectionCombination, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine ((differentiableAt_id.const_mul _).const_cpow (Or.inl ?_)).mul ?_
    · exact_mod_cast (ht_pos hI x).ne'
    · exact DifferentiableAt.fun_sum fun l _ => ((LF.line_ent (q1 v) (hr l) y).1 s).mul_const _
  · let J : Subgroup (LocalEvenUnitary n v) := ⨅ s : {s : ℂ // b0 + 1 < boolSignInt du * s.re}, stab (holomorphicSectionCombination 𝔉 du y r f s.1)
    have e : (J : Set (LocalEvenUnitary n v)) = {k | ∀ s : ℂ, b0 + 1 < boolSignInt du * s.re → rt k (holomorphicSectionCombination 𝔉 du y r f s) = holomorphicSectionCombination 𝔉 du y r f s} := by
      ext k; simp [J, Subgroup.mem_iInf, mem_stab]
    rw [← e]
    refine J.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [hKo.mem_nhds (one_mem _), eventually_all.2 fun l => (hf l).2.2.mem_nhds
      (show (1 : LocalEvenUnitary n v) ∈ {h | ∀ z, rt h (f l z) = f l z} from fun z => rightTranslate_one₃ _)] with k hk hl
    refine Subgroup.mem_iInf.2 fun s => mem_stab.2 (funext fun x => ?_)
    simp only [rightTranslate_apply₂, holomorphicSectionCombination, height_mul_of_mem_integralPoints hI x hk]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← rightTranslate_apply₂ k (f l y) x, hl l y]
  · obtain ⟨T, hT, hTK⟩ := fin_reps hKc (f := fun l x => f l y x) fun l => by
      apply smooth_of_eventually_rightTranslate_eq
      filter_upwards [(hf l).2.2.mem_nhds (show (1 : LocalEvenUnitary n v) ∈ {h | ∀ z, rt h (f l z) = f l z}
        from fun z => rightTranslate_one₃ _)] with k hl
      exact hl y
    have hb : ∀ p : T × ι, ∃ C c D, SemilocalWhittakerBound b0 C c D (f p.2 y p.1) := fun p => by
      obtain ⟨C, c, D, h⟩ := hF.bd _ ((hf p.2).2.1 p.1 (hT p.1 p.1.2)) b0
      exact ⟨C, c, D, h y hy⟩
    obtain ⟨C, c, D, C0, hC⟩ := exists_common_whittakerBound hb
    have hB : ∀ l, ∃ B, ∀ s : ℂ, (boolSignInt du : ℝ) * s.re = ς → ‖r l (fun j => y j + s)‖ ≤ B := fun l => by
      obtain ⟨B, hB⟩ := (LF.line_ent (q1 v) (hr l) y).2 (boolSignInt du * ς) (boolSignInt du * ς)
      refine ⟨B, fun s hs => hB s ?_ ?_⟩ <;> cases du <;> simp [boolSignInt] at hs ⊢ <;> linarith
    choose B hB using hB
    refine ⟨(∑ l, B l) * C, c, D, fun s hs k hk => ?_⟩
    obtain ⟨t, ht, htk⟩ := hTK k hk
    rw [sectionCombination_of_mem_maximalCompact hI hk]
    simp only [htk]
    exact whittakerBound_sum_smul _ C0 (fun l => hC (⟨t, ht⟩, l)) fun l => hB l s (by exact_mod_cast hs)
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
def StSecCutG : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v),
  1 ≤ n → IsUnramifiedAdditiveDatum ψ → ∀ 𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ), IsUnitaryWhittakerModel ψ 𝒲 → ∀ W₀ ∈ 𝒲, ∀ L : ℝ, 0 < L →
  ∃ W ∈ 𝒲, ∃ c : ℂ, c ≠ 0 ∧ ∀ b : LocalSiegelLevi n v, W (mG b) = open Classical in
    if ∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ L → semilocalAddChar₂ ψ ((eA n _ ᵥ* b.val - eA n _) ⬝ᵥ y) = 1 then c * W₀ (mG b) else 0
def StSecPsiCut : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v),
  IsUnramifiedAdditiveDatum ψ → ∃ T : ℝ, 0 < T ∧ ∀ L : ℝ, 0 < L → ∀ r : Fin n → SemilocalCompletion v,
    (∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ L → semilocalAddChar₂ ψ (r ⬝ᵥ y) = 1) → ‖r‖ ≤ T / L
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.S0
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def wF (ψ : Psi v) (m : LocalOddUnitary n v → ℂ) (g : LocalOddUnitary n v) : ℂ :=
  ∫ x : OddUnitaryBorelRadical n (SemilocalCompletion v), m (x.1 * g) * (semilocalAddChar₂ ψ (whittakerArgument x.1))⁻¹ ∂normalizedHaar (OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v}
def StWF : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v), IsUnramifiedAdditiveDatum ψ →
  ∀ m : LocalOddUnitary n v → ℂ, IsLocallyConstant m → HasCompactSupport m →
  (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, wF ψ m (x * g) = semilocalAddChar₂ ψ (whittakerArgument x) * wF ψ m g) ∧
  (∀ g, wF ψ m g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ tsupport m) ∧
  ((∃ J : Subgroup (LocalOddUnitary n v), IsOpen (J : Set (LocalOddUnitary n v)) ∧ ∀ g, ∀ k ∈ J, m (g * k) = m g) → FSmooth (wF ψ m)) ∧
  (∀ W : LocalOddUnitary n v → ℂ, Continuous W → (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, W (x * g) = (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹ * W g) →
    OddUnitaryWhittakerIntegral W (wF ψ m) = ∫ g, W g * m g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) ∧
  ∀ m0 : LocalOddUnitary n v → ℂ, IsLocallyConstant m0 → HasCompactSupport m0 →
    (∀ g, ∫ y, m0 y * m (g * y) ∂haarAny (LocalOddUnitary n v) = m g) →
    ∀ g, ∫ y, m0 y * wF ψ m (g * y) ∂haarAny (LocalOddUnitary n v) = wF ψ m g
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
def UnitaryMultiplicityOneLastStage : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v),
  1 ≤ n → IsUnramifiedAdditiveDatum ψ → ∀ (P : Submodule ℂ (FnL n v)) (hP : IsAdmissibleWhittakerSpace ψ P) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (hW : IsUnitaryWhittakerModel ψ 𝒲)
    (B : P →ₗ[ℂ] 𝒲 →ₗ[ℂ] (Fin 2 → ℂ)),
    (∀ u : LocalSiegelLevi n v, UniT u → ∀ y W, B (hP.rinv.rep u y) W = semilocalAddChar₂ ψ (supA u.val) • B y W) →
    (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ y W, B y (hW.1.1.rep x W) = (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹ • B y W) →
    ∃ l : (Fin 2 → ℂ) →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y W, l (B y W) = 0
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N K : Subgroup G}
theorem normalizedHaar_isHaarMeasure_and_eq_one (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) :
    (normalizedHaar N {x | x.1 ∈ K}).IsHaarMeasure ∧ normalizedHaar N {x | x.1 ∈ K} {x | x.1 ∈ K} = 1 :=
  have := locallyCompactSpace_closed_subgroup hN
  normalizedHaar_spec_of_isCompact_isOpen (hN.isClosedEmbedding_subtypeVal.isCompact_preimage hc) (ho.preimage continuous_subtype_val)
    ⟨1, K.one_mem⟩
theorem doubleCosetVolume_ne_zero (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (t : G) :
    doubleCosetVolume N K t ≠ 0 :=
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  (IsOpen.measure_pos _ (ho.preimage (f := fun x : N => t⁻¹ * x.1 * t) (by fun_prop)) ⟨1, by simp⟩).ne'
theorem doubleCosetVolume_ne_top (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (t : G) :
    doubleCosetVolume N K t ≠ ⊤ :=
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  ((((Homeomorph.mulLeft t⁻¹).trans (Homeomorph.mulRight t)).isClosedEmbedding.comp
    hN.isClosedEmbedding_subtypeVal).isCompact_preimage hc).measure_lt_top.ne
theorem doubleCosetVolume_one (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) :
    doubleCosetVolume N K 1 = 1 := by simpa [doubleCosetVolume] using (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).2
theorem exists_eq_mul_doubleCoset_out_mul (g : G) : ∃ x ∈ N, ∃ k ∈ K, g = x * (DoubleCoset.mk N K g).out * k := by
  obtain ⟨x, k, hx, hk, e⟩ := CompatibilityTheory.DoubleCoset.mk_out_eq_mul N K g
  exact ⟨x⁻¹, N.inv_mem hx, k⁻¹, K.inv_mem hk, by rw [e]; group⟩
theorem doubleCoset_eq_of_out_eq_mul {a b : DoubleCoset.Quotient (N : Set G) K} {x k} (hx : x ∈ N) (hk : k ∈ K)
    (e : a.out = x * b.out * k) : a = b := by
  rw [← a.out_eq', ← b.out_eq']
  exact ((DoubleCoset.eq (H := N) (K := K)).2 ⟨x, hx, k, hk, e⟩).symm
theorem existsUnique_doubleCoset_out (g : G) : ∃! d : DoubleCoset.Quotient (N : Set G) K, ∃ x ∈ N, ∃ k ∈ K, g = x * d.out * k :=
  ⟨_, exists_eq_mul_doubleCoset_out_mul g, fun d ⟨x, hx, k, hk, e⟩ => by
    rw [← d.out_eq']; exact (DoubleCoset.eq (H := N) (K := K)).2 ⟨x, hx, k, hk, e⟩⟩
theorem pairwise_disjoint_doubleCosets {I : Type} {t : I → G} (h : ∀ g, ∃! i, ∃ x ∈ N, ∃ k ∈ K, g = x * t i * k) :
    Pairwise (Function.onFun Disjoint fun a => {g | ∃ x ∈ N, ∃ k ∈ K, g = x * t a * k}) :=
  fun _ _ hab => disjoint_left.2 fun g a b => hab ((h g).unique a b)
theorem countable_doubleCoset_quotient_of_isOpen (ho : IsOpen (K : Set G)) : Countable (DoubleCoset.Quotient (N : Set G) K) :=
  (pairwise_disjoint_doubleCosets existsUnique_doubleCoset_out).countable_of_isOpen_disjoint (fun _ => WhittakerFunctionals.cell_open ho _)
    fun d => ⟨d.out, 1, N.one_mem, 1, K.one_mem, by simp⟩
variable (N K) in
def mQ : Measure G := Measure.sum fun d : DoubleCoset.Quotient (N : Set G) K =>
  (doubleCosetVolume N K d.out)⁻¹ • (normalizedHaar K univ).map fun k => d.out * k.1
theorem measurable_const_mul_subtype_val (t : G) : Measurable fun k : K => t * k.1 := Continuous.measurable (by fun_prop)
theorem lintegral_quotientMeasure_eq_tsum {φ : G → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ y, φ y ∂mQ N K =
    ∑' d : DoubleCoset.Quotient (N : Set G) K, (doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, φ (d.out * k.1) ∂normalizedHaar K univ := by
  rw [mQ, lintegral_sum_measure]
  exact tsum_congr fun d => by rw [lintegral_smul_measure, lintegral_map hφ (measurable_const_mul_subtype_val _)]; rfl
theorem quotientNorm_eq_lintegral {f : G → ℂ} (hf : Measurable f) : doubleCosetNormIntegral N K f = ∫⁻ y, ‖f y‖ₑ ∂mQ N K :=
  (lintegral_quotientMeasure_eq_tsum hf.enorm).symm
theorem integrable_quotientMeasure_of_norm_lt_top {f : G → ℂ} (hf : Measurable f) (h : doubleCosetNormIntegral N K f < ⊤) : Integrable f (mQ N K) :=
  ⟨hf.aestronglyMeasurable, (quotientNorm_eq_lintegral hf).symm.trans_lt h⟩
theorem quotientIntegral_eq_integral (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    {f : G → ℂ} (hf : Integrable f (mQ N K)) : doubleCosetIntegral N K f = ∫ y, f y ∂mQ N K := by
  rw [mQ, integral_sum_measure hf]
  refine tsum_congr fun d => ?_
  have h1 := (integrable_smul_measure (ENNReal.inv_ne_zero.2 (doubleCosetVolume_ne_top hN ho hc d.out))
    (ENNReal.inv_ne_top.2 (doubleCosetVolume_ne_zero hN ho hc d.out))).1 (hf.mono_measure (Measure.le_sum
      (fun d : DoubleCoset.Quotient (N : Set G) K => (doubleCosetVolume N K d.out)⁻¹ • (normalizedHaar K univ).map fun k => d.out * k.1) d))
  rw [integral_smul_measure, integral_map (measurable_const_mul_subtype_val _).aemeasurable h1.1, Complex.real_smul]
  simp
theorem sfinite_quotientMeasure (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) : SFinite (mQ N K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  have := countable_doubleCoset_quotient_of_isOpen (N := N) ho
  unfold mQ; infer_instance
theorem unfold_l (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hG : (normalizedHaar G K).IsMulRightInvariant) (φ : G → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ g, φ g ∂normalizedHaar G K = ∑' d : DoubleCoset.Quotient (N : Set G) K, (doubleCosetVolume N K d.out)⁻¹ *
      ∫⁻ k : K, ∫⁻ x : N, φ (x.1 * (d.out * k.1)) ∂normalizedHaar N {x | x.1 ∈ K} ∂normalizedHaar K univ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  have := countable_doubleCoset_quotient_of_isOpen (N := N) ho
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  obtain ⟨_, h1⟩ := normalizedHaar_spec_of_isCompact_isOpen hc ho ⟨1, K.one_mem⟩
  have u : (⋃ a : DoubleCoset.Quotient (N : Set G) K, {g | ∃ x ∈ N, ∃ k ∈ K, g = x * a.out * k}) = univ :=
    eq_univ_of_forall fun g => mem_iUnion.2 (existsUnique_doubleCoset_out g).exists
  rw [← setLIntegral_univ, ← u, lintegral_iUnion (fun a => (WhittakerFunctionals.cell_open ho _).measurableSet) (pairwise_disjoint_doubleCosets existsUnique_doubleCoset_out)]
  refine tsum_congr fun d => ?_
  have := WhittakerFunctionals.lintegral_iwasawa_cell (normalizedHaar G K) (normalizedHaar N {x | x.1 ∈ K}) (normalizedHaar K univ) hN hc ho d.out φ hφ
  rw [h1, one_mul] at this
  simp only [← mul_assoc _ d.out, ← this]
  exact (ENNReal.inv_mul_cancel_left (doubleCosetVolume_ne_zero hN ho hc _) (doubleCosetVolume_ne_top hN ho hc _)).symm
theorem haar_eq_map_quotientMeasure_prod (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hG : (normalizedHaar G K).IsMulRightInvariant) :
    normalizedHaar G K = ((mQ N K).prod (normalizedHaar N {x | x.1 ∈ K})).map fun p => p.2.1 * p.1 := by
  have := locallyCompactSpace_closed_subgroup hN
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  have m : Measurable fun p : G × N => p.2.1 * p.1 := Continuous.measurable (by fun_prop)
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ m, lintegral_prod (fun p : G × N => φ (p.2.1 * p.1)) (hφ.comp m).aemeasurable,
    unfold_l hN ho hc hG φ hφ]
  exact (lintegral_quotientMeasure_eq_tsum (hφ.comp m).lintegral_prod_right').symm
theorem doubleCosetVolume_mul_mul (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) {x k} (hx : x ∈ N) (hk : k ∈ K) (t : G) :
    doubleCosetVolume N K (x * t * k) = doubleCosetVolume N K t := by
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  unfold doubleCosetVolume
  rw [← measure_preimage_mul_right _ (⟨x, hx⟩ : N) {y : N | t⁻¹ * y.1 * t ∈ K},
    ← measure_preimage_mul _ (⟨x, hx⟩ : N) {y : N | (x * t * k)⁻¹ * y.1 * (x * t * k) ∈ K}]
  congr 1; ext y
  change (x * t * k)⁻¹ * (x * y.1) * (x * t * k) ∈ K ↔ t⁻¹ * (y.1 * x) * t ∈ K
  rw [show (x * t * k)⁻¹ * (x * y.1) * (x * t * k) = k⁻¹ * (t⁻¹ * (y.1 * x) * t) * k by group,
    K.mul_mem_cancel_right hk, K.mul_mem_cancel_left (K.inv_mem hk)]
theorem quotientIntegral_eq_tsum_representatives (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant) {ι : Type} (t : ι → G)
    (h : ∀ g, ∃! i, ∃ x ∈ N, ∃ k ∈ K, g = x * t i * k) (f : G → ℂ) (hf : ∀ x ∈ N, ∀ g, f (x * g) = f g) :
    doubleCosetNormIntegral N K f = (∑' i, (doubleCosetVolume N K (t i))⁻¹ * ∫⁻ k : K, ‖f (t i * k.1)‖ₑ ∂normalizedHaar K univ) ∧
    doubleCosetIntegral N K f = ∑' i, ((doubleCosetVolume N K (t i)).toReal : ℂ)⁻¹ * ∫ k : K, f (t i * k.1) ∂normalizedHaar K univ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  let e : ι ≃ DoubleCoset.Quotient (N : Set G) K := Equiv.ofBijective (fun i => DoubleCoset.mk N K (t i))
    ⟨fun i j e => (h (t j)).unique ((DoubleCoset.eq (H := N) (K := K)).1 e) ⟨1, N.one_mem, 1, K.one_mem, by simp⟩,
      fun d => let ⟨i, hi⟩ := (h d.out).exists; ⟨i, ((DoubleCoset.eq (H := N) (K := K)).2 hi).trans d.out_eq'⟩⟩
  unfold doubleCosetNormIntegral doubleCosetIntegral
  rw [← e.tsum_eq, ← e.tsum_eq]
  constructor <;> refine tsum_congr fun i => ?_ <;>
    obtain ⟨x, k, hx, hk, e1⟩ := CompatibilityTheory.DoubleCoset.mk_out_eq_mul N K (t i) <;>
    rw [show (e i).out = _ from e1, doubleCosetVolume_mul_mul hN ho hc hR hx hk] <;> simp only [mul_assoc, hf x hx] <;> congr 1
  · exact lintegral_mul_left_eq_self (fun y : K => ‖f (t i * y.1)‖ₑ) ⟨k, hk⟩
  · exact integral_mul_left_eq_self (fun y : K => f (t i * y.1)) ⟨k, hk⟩
theorem quotientIntegral_rightTranslate (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hG : (normalizedHaar G K).IsMulRightInvariant) (hR : (normalizedHaar N {x | x.1 ∈ K}).IsMulRightInvariant)
    (f : G → ℂ) (hf : Measurable f) (hi : ∀ x ∈ N, ∀ g, f (x * g) = f g) (g : G) :
    doubleCosetNormIntegral N K (rt g f) = doubleCosetNormIntegral N K f ∧ (doubleCosetNormIntegral N K f < ⊤ → doubleCosetIntegral N K (rt g f) = doubleCosetIntegral N K f) := by
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  obtain ⟨_, -⟩ := normalizedHaar_spec_of_isCompact_isOpen hc ho ⟨1, K.one_mem⟩
  have inv : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → ∫⁻ y, ψ (f (y * g)) ∂mQ N K = ∫⁻ y, ψ (f y) ∂mQ N K := fun ψ hψ => by
    have h1 := hψ.comp hf
    rw [lintegral_quotientMeasure_eq_tsum (φ := fun y => ψ (f (y * g))) (h1.comp (measurable_mul_const g)),
      lintegral_quotientMeasure_eq_tsum (φ := fun y => ψ (f y)) h1]
    exact WhittakerFunctionals.quot_inv (normalizedHaar G K) (normalizedHaar N {x | x.1 ∈ K}) hN
      (fun Φ => ∑' d : DoubleCoset.Quotient (N : Set G) K, (doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, Φ (d.out * k.1) ∂normalizedHaar K univ)
      (unfold_l hN ho hc hG) _ h1 (fun x hx y => congrArg ψ (hi x hx y)) g
  have hg : Measurable (rt g f) := hf.comp (measurable_mul_const g)
  have e1 : doubleCosetNormIntegral N K (rt g f) = doubleCosetNormIntegral N K f := by
    rw [quotientNorm_eq_lintegral hg, quotientNorm_eq_lintegral hf]; exact inv _ measurable_enorm
  refine ⟨e1, fun h => ?_⟩
  rw [quotientIntegral_eq_integral hN ho hc (integrable_quotientMeasure_of_norm_lt_top hg (e1 ▸ h)), quotientIntegral_eq_integral hN ho hc (integrable_quotientMeasure_of_norm_lt_top hf h),
    ← integral_map (f := fun z => z) hg.aemeasurable aestronglyMeasurable_id,
    ← integral_map (f := fun z => z) hf.aemeasurable aestronglyMeasurable_id]
  congr 1
  ext s hs
  rw [map_apply hg hs, map_apply hf hs, ← lintegral_indicator_one (hg hs), ← lintegral_indicator_one (hf hs)]
  exact inv (s.indicator 1) (measurable_one.indicator hs)
theorem unfold_int (hN : IsClosed (N : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hG : (normalizedHaar G K).IsMulRightInvariant) (f : G → ℂ) (hf : Integrable f (normalizedHaar G K)) :
    Integrable (fun g => ∫ x : N, f (x.1 * g) ∂normalizedHaar N {x | x.1 ∈ K}) (mQ N K) ∧
    ∫ g, f g ∂normalizedHaar G K = doubleCosetIntegral N K fun g => ∫ x : N, f (x.1 * g) ∂normalizedHaar N {x | x.1 ∈ K} := by
  have := locallyCompactSpace_closed_subgroup hN
  have := (normalizedHaar_isHaarMeasure_and_eq_one hN ho hc).1
  have := sfinite_quotientMeasure (N := N) ho hc
  have m : Measurable fun p : G × N => p.2.1 * p.1 := Continuous.measurable (by fun_prop)
  rw [haar_eq_map_quotientMeasure_prod hN ho hc hG] at hf ⊢
  have h1 := (integrable_map_measure hf.1 m.aemeasurable).1 hf
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [integral_map m.aemeasurable hf.1, integral_prod (fun p : G × N => f (p.2.1 * p.1)) h1]
  exact (quotientIntegral_eq_integral hN ho hc h1.integral_prod_left).symm
theorem tQ : QuotientIntegralFormula := fun _ _ _ _ _ _ _ _ _ _ _ hN ho hc hG hR =>
  ⟨fun _ hf => unfold_l hN ho hc hG _ hf.enorm, fun f hf => (unfold_int hN ho hc hG f hf).2,
    fun f hf => quotientIntegral_rightTranslate hN ho hc hG hR f hf.measurable, fun _ t h f _ => quotientIntegral_eq_tsum_representatives hN ho hc hR t h f⟩
end UnitaryLift
end
end
