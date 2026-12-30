import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.CharacterStatements
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
instance (priority := high) localAlgebra_measurableSpace : MeasurableSpace (SemilocalCompletion v) := borel _
instance (priority := high) skMeas : MeasurableSpace (Skew n (SemilocalCompletion v)) := borel _
def residueCardAbove (v : V E) : ℝ := qv (chosenPlaceAbove₂ v).1
def gw (w : Ov v) : GL ι (SemilocalCompletion v) →* GL ι (Fv E w.1) := GeneralLinearGroup.map (evO w)
def SemilocalIntegralGL (ι : Type) [Fintype ι] [DecidableEq ι] (v : V E) : Subgroup (GL ι (SemilocalCompletion v)) := ⨅ w, (IntegralGLSubgroup w.1 ι).comap (gw w)
abbrev LocalOddUnitary (n : ℕ) (v : V E) := GG n (SemilocalCompletion v)
abbrev LocalEvenUnitary (n : ℕ) (v : V E) := EvenUnitaryGroup n (SemilocalCompletion v)
abbrev LocalSiegelLevi (n : ℕ) (v : V E) := GL (Fin n) (SemilocalCompletion v)
def OddUnitaryIntegralPoints (n : ℕ) (v : V E) : Subgroup (LocalOddUnitary n v) := (SemilocalIntegralGL _ v).subgroupOf _
def EvenUnitaryIntegralPoints (n : ℕ) (v : V E) : Subgroup (LocalEvenUnitary n v) := (SemilocalIntegralGL _ v).subgroupOf _
def PrincipalCongruenceOddUnitary (n : ℕ) (v : V E) (N : ℕ) : Subgroup (LocalOddUnitary n v) := Subgroup.closure
  {g | g ∈ OddUnitaryIntegralPoints n v ∧ ∀ a b w, ‖evO w ((mat g - 1) a b)‖ ≤ ‖(N : Fv E w.1)‖}
def abA (a : GL ι (SemilocalCompletion v)) : ℝ := ∏ w, ‖evO w a.val.det‖
abbrev LocalCocharacter (n : ℕ) (v : V E) := Ov v → Fin n → ℤ
def tA (μ : LocalCocharacter n v) : LocalSiegelLevi n v :=
  dg fun i => (MulEquiv.piUnits (M := fun w : Ov v => Fv E w.1)).symm fun w => unif w.1 ^ μ w i
def toGL (w : Ov v) : LocalOddUnitary n v →* GL (Fin (2 * n + 1)) (Fv E w.1) :=
  (Units.map (reindexAlgEquiv (Fv E w.1) (Fv E w.1) (ixE n)).toMulEquiv.toMonoidHom).comp ((gw w).comp (UG _).subtype)
abbrev Psi (v : V E) := ∀ w : Ov v, AddChar (Fv E w.1) Circle
def semilocalAddChar₂ (ψ : Psi v) (x : SemilocalCompletion v) : ℂ := ∏ w, (ψ w (evO w x) : ℂ)
structure IsUnramifiedAdditiveDatum (ψ : Psi v) : Prop where
  cont : ∀ w, Continuous (ψ w)
  ne : ∀ w, ψ w ≠ 1
  cj : ∀ (w : Ov v) x, ψ (cO w) (cL rfl x) = ψ w x
  unr : ∃ x : SemilocalCompletion v, ‖x‖ ≤ 1 ∧ ∀ w : Ov v, cP w.1 = w.1 → ‖evO w (star x - x)‖ = 1
def Odd (ψ : Psi v) : Prop := ∀ w : Ov v, OddUnram w.1 (ψ w)
def IsUnitaryWhittakerFunction (ψ : Psi v) (W : LocalOddUnitary n v → ℂ) : Prop := ∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, W (x * g) = (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹ * W g
def IsUnitaryWhittakerModel (ψ : Psi v) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) : Prop := IrrAdmFn 𝒲 ∧ (∀ W ∈ 𝒲, IsUnitaryWhittakerFunction ψ W) ∧
  ∀ lam : (LocalOddUnitary n v → ℂ) →ₗ[ℂ] ℂ, (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ W ∈ 𝒲, lam (rt x W) = (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹ * lam W) →
    ∃ c : ℂ, ∀ W ∈ 𝒲, lam W = c * W 1
def IsNormalizedSphericalOddUnitary (W : LocalOddUnitary n v → ℂ) : Prop := W 1 = 1 ∧ ∀ k ∈ OddUnitaryIntegralPoints n v, rt k W = W
def δG (μ : LocalCocharacter n v) : ℝ := ∏ w, ∏ i : Fin n, qv w.1 ^ (-((n : ℤ) - i) * μ w i)
def wtM (μ : LocalCocharacter n v) (w : Ov v) : OddUnitaryIndex n → ℤ := wG (Sum.elim (μ w) (-μ (cO w)))
def contractedUnipotentRadical (μ : LocalCocharacter n v) : Subgroup (LocalOddUnitary n v) := ⨅ w, (unipotentRadicalGL (wtM μ w) _).comap ((gw w).comp (UG _).subtype)
open Classical in
def omV (w : Ov v) (n i : ℕ) : LocalCocharacter n v := Pi.single w (om n i)
def OddUnitaryExponentBound (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (θ : ℝ) : Prop := ∀ (w : Ov v) i lam, 1 ≤ i → i ≤ n →
  JacEig 𝒲 (contractedUnipotentRadical (omV w n i)) (mG (tA (omV w n i))) lam → ‖lam‖ ≤ δG (omV w n i) * qv w.1 ^ (i * θ)
def IsIsomorphicViaPlace (w : Ov v) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))) : Prop :=
  ∃ T : ρ.Y →ₗ[ℂ] (LocalOddUnitary n v → ℂ), Function.Injective T ∧ LinearMap.range T = 𝒲 ∧
    ∀ g y, T (ρ.π (toGL w g) y) = rt g (T y)
def unramifiedPrincipalSeriesInert (v : V E) (z : Fin n → ℂˣ) : Set (LocalOddUnitary n v → ℂ) := {f | FSmooth f ∧ ∀ u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ (μ : LocalCocharacter n v),
  ∀ k ∈ OddUnitaryIntegralPoints n v, (mat k).IsDiag → ∀ g, f (mG (tA μ) * k * u * g) = (∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * (δG μ : ℂ) * f g}
def uEig (z : Fin n → ℂˣ) : Fin (2 * n + 1) → ℂ := Sum.elim (symplecticEigenvalues z) (fun _ => 1) ∘ (ixE n).symm
def IsDominantCocharacter (μ : LocalCocharacter n v) : Prop := ∀ w, Antitone (μ w) ∧ 0 ≤ lastZ (μ w)
open Classical in
def UnitaryCasselmanShalikaFormula (t : Ov v → Fin (2 * n + 1) → ℂ) (W : LocalOddUnitary n v → ℂ) : Prop := if Split v then
    (∀ w a, t w a ≠ 0 ∧ t (cO w) a = (t w a)⁻¹) ∧ ∀ μ, W (mG (tA μ)) = if IsDominantCocharacter μ then
      δG μ * schur (mix (μ (chosenPlaceAbove₂ v)) (μ (cO (chosenPlaceAbove₂ v)))) (t (chosenPlaceAbove₂ v)) else 0
  else ∃ z, (∀ w, t w = uEig z) ∧ ∀ μ, W (mG (tA μ)) = if IsDominantCocharacter μ then δG μ * symplecticCharacter (μ (chosenPlaceAbove₂ v)) (symplecticEigenvalues z) else 0
abbrev FnL (n : ℕ) (v : V E) := LocalSiegelLevi n v → ℂ
def WhL (ψ : Psi v) (W : FnL n v) : Prop := ∀ u, UniT u → ∀ a, W (u * a) = semilocalAddChar₂ ψ (supA u.val) * W a
def IsSec (P : Submodule ℂ (FnL n v)) (s : ℂ) (f : LocalEvenUnitary n v → FnL n v) : Prop := (∀ x, f x ∈ P) ∧
  (∀ a b x, f (mH a * nH b * x) = ((abA a : ℂ) ^ (s + n / 2)) • rt a (f x)) ∧ FSmooth f
def EvenUnitaryZetaIntegral (W : LocalOddUnitary n v → ℂ) (f : LocalEvenUnitary n v → FnL n v) : ℂ := doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) fun h => W (emb h) * f h 1
def zetaIntegrandNorm (W : LocalOddUnitary n v → ℂ) (f : LocalEvenUnitary n v → FnL n v) : ENNReal := doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) fun h => W (emb h) * f h 1
def volU (n : ℕ) (v : V E) : Measure (Skew n (SemilocalCompletion v)) := normalizedAddHaar _ {b | ∀ i j, ‖b.1 i j‖ ≤ 1}
def semilocalVectorHaarMeasure (n : ℕ) (v : V E) : Measure (Fin n → SemilocalCompletion v) := normalizedAddHaar _ {x | ‖x‖ ≤ 1}
def SiegelIntertwiningIntegral (f : LocalEvenUnitary n v → FnL n v) (x : LocalEvenUnitary n v) (a : LocalSiegelLevi n v) : ℂ :=
  ∫ b, f ((w0 n _)⁻¹ * nH b * x) (dSign n _ * stU a) ∂volU n v
open Classical in
def sectionExtendByZero (J : Subgroup (LocalOddUnitary n v)) (f : LocalEvenUnitary n v → FnL n v) (g : LocalOddUnitary n v) : FnL n v :=
  if h : ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J then f h.choose else 0
def sectionWhittakerIntegral (ψ : Psi v) (ff : LocalOddUnitary n v → FnL n v) (g : LocalOddUnitary n v) : ℂ :=
  ∫ x, ff (uX x * g) 1 * (semilocalAddChar₂ ψ (whittakerArgument (uX x)))⁻¹ ∂semilocalVectorHaarMeasure n v
def OddUnitaryWhittakerIntegral (W w : LocalOddUnitary n v → ℂ) : ℂ := doubleCosetIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) fun g => W g * w g
def subgroupAverage (J : Subgroup (LocalOddUnitary n v)) (W : LocalOddUnitary n v → ℂ) (g : LocalOddUnitary n v) : ℂ := ∫ j : J, W (g * j.1) ∂normalizedHaar J Set.univ
abbrev FamilyOverPlaces (n : ℕ) (v : V E) := ∀ w : Ov v, Fam n w.1
def tensorOverPlaces (W : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ) : FnL n v := fun a => ∏ w, W w (gw w a)
def PlaceTensorSpan (P : ∀ w : Ov v, Submodule ℂ (GL (Fin n) (Fv E w.1) → ℂ)) : Submodule ℂ (FnL n v) :=
  Submodule.span ℂ (tensorOverPlaces '' {W | ∀ w, W w ∈ P w})
variable (𝔉 : FamilyOverPlaces n v)
abbrev FamilyBlockIndex := Σ w : Ov v, Fin (𝔉 w).β.r
abbrev ZZ := FamilyBlockIndex 𝔉 → ℂ
variable {𝔉} in
def zc (z : ZZ 𝔉) (w : Ov v) : (𝔉 w).Z := fun i => z ⟨w, i⟩
def WhittakerModelOverPlaces (ψ : Psi v) (du : Bool) (z : ZZ 𝔉) : Submodule ℂ (FnL n v) :=
  if du then dualWhittakerSpace (PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)) else PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)
abbrev FunctionalsOverPlaces := ∀ w, (𝔉 w).Lam
def IsJacquetFunctionalOverPlaces (ψ : Psi v) (Λ : FunctionalsOverPlaces 𝔉) : Prop := ∀ w, (𝔉 w).Jac (ψ w) (Λ w)
def flatWhittakerFamilies (Λ : FunctionalsOverPlaces 𝔉) (du : Bool) : Submodule ℂ (ZZ 𝔉 → FnL n v) := Submodule.span ℂ
  {F | ∃ ξ : ∀ w, (𝔉 w).Z → (𝔉 w).Fn, (∀ w, (𝔉 w).Flat (ξ w)) ∧ F = fun z => (if du then dualWhittakerFunction₂ else id)
    (tensorOverPlaces fun w a => Λ w (zc z w) (rt a (ξ w (zc z w))))}
def FlatSec (Λ : FunctionalsOverPlaces 𝔉) (du : Bool) (f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) : Prop := (∀ z, IsSec ⊤ 0 (f z)) ∧
  (∀ k ∈ EvenUnitaryIntegralPoints n v, (fun z => f z k) ∈ flatWhittakerFamilies 𝔉 Λ du) ∧ IsOpen {h | ∀ z, rt h (f z) = f z}
def dualSignReal (du : Bool) : ℝ := if du then -1 else 1
def IsIntertwiningExpansion₂ (Λ : FunctionalsOverPlaces 𝔉) (du : Bool) (f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (D : ZZ 𝔉 → ℂ) {m : ℕ}
    (ρ : Fin m → ZZ 𝔉 → ℂ) (f' : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) : Prop :=
  LocalFactorsTheory.Laurent (residueCardAbove v) D ∧ NonzeroOnDiagonalLines D ∧ (∀ l, LocalFactorsTheory.Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ (!du) (f' l)) ∧
  ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ x a,
    Integrable (fun b => f (fun j => z₀ j + s) ((w0 n _)⁻¹ * nH b * x) a) (volU n v) ∧
    D (fun j => z₀ j + s) * SiegelIntertwiningIntegral (f fun j => z₀ j + s) x a = ∑ l, ρ l (fun j => z₀ j + s) * f' l (fun j => z₀ j + s) x a
def IsGamma (Λ : FunctionalsOverPlaces 𝔉) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (a b : ZZ 𝔉 → ℂ) : Prop :=
  LocalFactorsTheory.Laurent (residueCardAbove v) a ∧ LocalFactorsTheory.Laurent (residueCardAbove v) b ∧ NonzeroOnDiagonalLines b ∧ ∃ η > 0, ∀ W ∈ 𝒲, ∀ f' D m (ρ : Fin m → ZZ 𝔉 → ℂ) f,
    FlatSec 𝔉 Λ true f' → IsIntertwiningExpansion₂ 𝔉 Λ true f' D ρ f → ∀ z : ZZ 𝔉, (∀ j, |(z j).re| < η) →
      b z * ∑ l, ρ l z * EvenUnitaryZetaIntegral W (f l z) = a z * D z * EvenUnitaryZetaIntegral W (f' z)
def IsUnramifiedFamily : Prop := ∀ w, (𝔉 w).Unr
def IsSat (χ : ZZ 𝔉) : Prop := ∀ w, (𝔉 w).IsSat (zc χ w)
def yV (χ z : ZZ 𝔉) (w : Ov v) : Fin n → ℂ := (𝔉 w).y (zc χ w) (zc z w)
def IsSupercuspidalFamily : Prop := ∀ w, (𝔉 w).IsSupercuspidalFamily₂
open Classical in
def invAsaiLValueAtOne (y : Ov v → Fin n → ℂ) : ℂ := if Split v then ∏ i, ∏ j, (1 - y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j / residueCardAbove v)
  else (∏ i, (1 - y (chosenPlaceAbove₂ v) i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ))) * ∏ i, ∏ j ∈ Finset.Ioi i, (1 - y (chosenPlaceAbove₂ v) i * y (chosenPlaceAbove₂ v) j / residueCardAbove v)
def yD (y : Ov v → Fin n → ℂ) : Ov v → Fin n → ℂ := fun w i => (y (cO w) i)⁻¹
def IsSph (W : FnL n v) (f : LocalEvenUnitary n v → FnL n v) : Prop := IsSec ⊤ 0 f ∧ ∀ k ∈ EvenUnitaryIntegralPoints n v, f k = W
def IsTensorCasselmanShalika (ψ : Psi v) (y : Ov v → Fin n → ℂ) (W : FnL n v) : Prop :=
  ∃ W', (∀ w, IsCasselmanShalika (ψ w) (y w) (W' w)) ∧ W = tensorOverPlaces W'
abbrev LTw (n : ℕ) (w : Pl E) := ∀ (β : Blocks n) (i : Fin β.r), SqInt w (β.B i) → LF
abbrev LTv (n : ℕ) (v : V E) := ∀ w : Ov v, LTw n w.1
variable (ℓ : LTv n v)
def lf (j : FamilyBlockIndex 𝔉) : LF := ℓ j.1 (𝔉 j.1).β j.2 ((𝔉 j.1).δ j.2)
def iL (z : ZZ 𝔉) : ℂ := ∏ j, (lf 𝔉 ℓ j).P.eval ((qv j.1.1 : ℂ) ^ (-z j))
def iLd (z : ZZ 𝔉) : ℂ := ∏ j, (lf 𝔉 ℓ j).Pd.eval ((qv j.1.1 : ℂ) ^ (-z j))
def eps (z : ZZ 𝔉) : ℂ := ∏ j, (lf 𝔉 ℓ j).c * (qv j.1.1 : ℂ) ^ (-((lf 𝔉 ℓ j).k * z j))
def gN (z : ZZ 𝔉) : ℂ := eps 𝔉 ℓ (fun j => z j + 1 / 2) * iL 𝔉 ℓ fun j => z j + 1 / 2
def gD (z : ZZ 𝔉) : ℂ := iLd 𝔉 ℓ fun j => 1 / 2 - z j
def IsUnramifiedLocalFactor (t : Ov v → Fin (2 * n + 1) → ℂ) : Prop := ∀ (𝔉 : FamilyOverPlaces n v) χ, IsUnramifiedFamily 𝔉 → IsSat 𝔉 χ → ∀ j,
  (lf 𝔉 ℓ j).c = 1 ∧ (lf 𝔉 ℓ j).k = 0 ∧ ∀ x : ℂ, (lf 𝔉 ℓ j).P.eval x = ∏ a, (1 - t j.1 a * χ j * x) ∧
    (lf 𝔉 ℓ j).Pd.eval x = ∏ a, (1 - (t j.1 a)⁻¹ * (χ j)⁻¹ * x)
def SemilocalWhittakerBound (b0 C : ℝ) (c : ℤ) (D : ℕ) (W : FnL n v) : Prop := ∀ μ : LocalCocharacter n v, ∀ k ∈ SemilocalIntegralGL (Fin n) v,
  (W (tA μ * k) ≠ 0 → ∀ w, ∀ i j : Fin n, (j : ℕ) = i + 1 → μ w j - c ≤ μ w i) ∧
  ‖W (tA μ * k)‖ ≤ C * (∏ w, δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) * (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ D
def HolSec (P : Submodule ℂ (FnL n v)) (b0 : ℝ) (sg : ℤ) (f : ℂ → LocalEvenUnitary n v → FnL n v) : Prop :=
  (∀ s : ℂ, b0 + 1 < sg * s.re → IsSec P (sg * s) (f s)) ∧
  (∀ x a, DifferentiableOn ℂ (fun s => f s x a) {s | b0 + 1 < sg * s.re}) ∧
  IsOpen {k : LocalEvenUnitary n v | ∀ s : ℂ, b0 + 1 < sg * s.re → rt k (f s) = f s} ∧
  ∀ ς, b0 + 1 < ς → ∃ C c D, ∀ s : ℂ, sg * s.re = ς → ∀ k ∈ EvenUnitaryIntegralPoints n v, SemilocalWhittakerBound b0 C c D (f s k)
def SphSec (b0 : ℝ) (sg : ℤ) (f : ℂ → LocalEvenUnitary n v → FnL n v) : Prop := ∃ W : FnL n v, W 1 = 1 ∧
  (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) ∧ SemilocalWhittakerBound b0 1 0 (n * (n - 1)) W ∧
  ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ k ∈ EvenUnitaryIntegralPoints n v, f s k = W
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryMatrixIdentities
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis.Jac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

section gen
variable {A : Type} [CommRing A] [StarRing A]
def sw : OddUnitaryIndex n → OddUnitaryIndex n := Sum.map Sum.swap id
@[simp] theorem oddIndex_swap_swap (x : OddUnitaryIndex n) : sw (sw x) = x := by rcases x with (x | x) | x <;> rfl
theorem oddIndex_swap_injective : Function.Injective (sw : OddUnitaryIndex n → OddUnitaryIndex n) := fun x y h => by simpa using congrArg sw h
theorem form_mul_mul_form_apply (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (a b) : (OddFormMatrix n A * M * OddFormMatrix n A) a b = M (sw a) (sw b) := by
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [OddFormMatrix, EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply, sw]
def sig (g : GL (OddUnitaryIndex n) A) : GL (OddUnitaryIndex n) A :=
  ⟨OddFormMatrix n A * (g⁻¹).valᴴ * OddFormMatrix n A, OddFormMatrix n A * g.valᴴ * OddFormMatrix n A, by
    have e : (g⁻¹).valᴴ * g.valᴴ = 1 := by rw [← conjTranspose_mul, Units.mul_inv]; simp
    calc _ = OddFormMatrix n A * ((g⁻¹).valᴴ * (OddFormMatrix n A * OddFormMatrix n A) * g.valᴴ) * OddFormMatrix n A := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [oddFormMatrix_mul_self, Matrix.mul_one, e, Matrix.mul_one, oddFormMatrix_mul_self], by
    have e : g.valᴴ * (g⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, Units.inv_mul]; simp
    calc _ = OddFormMatrix n A * (g.valᴴ * (OddFormMatrix n A * OddFormMatrix n A) * (g⁻¹).valᴴ) * OddFormMatrix n A := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [oddFormMatrix_mul_self, Matrix.mul_one, e, Matrix.mul_one, oddFormMatrix_mul_self]⟩
theorem sig_val (g : GL (OddUnitaryIndex n) A) : (sig g).val = OddFormMatrix n A * (g⁻¹).valᴴ * OddFormMatrix n A := rfl
theorem sig_mul (g h : GL (OddUnitaryIndex n) A) : sig (g * h) = sig g * sig h := Units.ext (by
  simp only [sig_val, Units.val_mul, _root_.mul_inv_rev, conjTranspose_mul]
  calc _ = OddFormMatrix n A * (g⁻¹).valᴴ * (OddFormMatrix n A * OddFormMatrix n A) * (h⁻¹).valᴴ * OddFormMatrix n A := by rw [oddFormMatrix_mul_self]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc])
theorem sig_inv (g : GL (OddUnitaryIndex n) A) : sig g⁻¹ = (sig g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← sig_mul, inv_mul_cancel]; exact Units.ext (by simp [sig_val, oddFormMatrix_mul_self]))
theorem sig_eq_iff (g : GL (OddUnitaryIndex n) A) : sig g = g ↔ g ∈ UG (OddFormMatrix n A) := by
  change sig g = g ↔ g.val * OddFormMatrix n A * g.valᴴ = OddFormMatrix n A
  constructor
  · intro h
    have hv : g.val = OddFormMatrix n A * (g⁻¹).valᴴ * OddFormMatrix n A := by rw [← sig_val, h]
    nth_rewrite 1 [hv]
    have e : (g⁻¹).valᴴ * g.valᴴ = 1 := by rw [← conjTranspose_mul, Units.mul_inv]; simp
    calc _ = OddFormMatrix n A * ((g⁻¹).valᴴ * (OddFormMatrix n A * OddFormMatrix n A) * g.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [oddFormMatrix_mul_self, Matrix.mul_one, e, Matrix.mul_one]
  · intro h
    refine Units.ext ?_
    have e : (g⁻¹).val = OddFormMatrix n A * g.valᴴ * OddFormMatrix n A := Units.inv_eq_of_mul_eq_one_right (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, oddFormMatrix_mul_self])
    rw [sig_val, e, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, oddFormMatrix_conjTranspose]
    calc _ = (OddFormMatrix n A * OddFormMatrix n A) * g.val * (OddFormMatrix n A * OddFormMatrix n A) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [oddFormMatrix_mul_self]; simp
end gen
def cw (w : Ov v) : LocalOddUnitary n v →* GL (OddUnitaryIndex n) (Fv E w.1) := (gw w).comp (UG (OddFormMatrix n (SemilocalCompletion v))).subtype
theorem unitaryComponent_val_apply (w : Ov v) (g : LocalOddUnitary n v) (a b) : (cw w g).val a b = mat g a b w := rfl
theorem star_apply (x : SemilocalCompletion v) (w : Ov v) : (star x) w = cL (AutomorphyLiftingStatement.cPl_cPl w.1) (x (cO w)) := rfl
theorem placeComponent_sig_apply (g : GL (OddUnitaryIndex n) (SemilocalCompletion v)) (w : Ov v) (a b) :
    (gw w (sig g)).val a b = cL (AutomorphyLiftingStatement.cPl_cPl w.1) ((gw (cO w) g⁻¹).val (sw b) (sw a)) := by
  show (sig g).val a b w = _
  rw [sig_val, form_mul_mul_form_apply]; rfl
theorem mat_leviEmbedding (a : LocalSiegelLevi n v) : mat (mG a) = fromBlocks (fromBlocks a.val 0 0 (a⁻¹).valᴴ) 0 0 1 := rfl
section comp
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem semilocal_one_apply (a b : ι) (w : Ov v) : (1 : Matrix ι ι (SemilocalCompletion v)) a b w = (1 : Matrix ι ι (Fv E w.1)) a b := by
  by_cases h : a = b
  · subst h; simp; rfl
  · simp [one_apply_ne h]; rfl
theorem semilocal_mul_apply (M N : Matrix ι ι (SemilocalCompletion v)) (a b : ι) (w : Ov v) :
    (M * N) a b w = ∑ c, M a c w * N c b w := by
  change evO w ((M * N) a b) = ∑ c, evO w (M a c) * evO w (N c b)
  rw [mul_apply, map_sum]; simp only [map_mul]
def glPi (u : ∀ w : Ov v, GL ι (Fv E w.1)) : GL ι (SemilocalCompletion v) :=
  ⟨of fun a b w => (u w).val a b, of fun a b w => (u w)⁻¹.val a b,
    Matrix.ext fun a b => funext fun w => by
      rw [semilocal_mul_apply, semilocal_one_apply, ← Units.mul_inv (u w), mul_apply]; rfl,
    Matrix.ext fun a b => funext fun w => by
      rw [semilocal_mul_apply, semilocal_one_apply, ← Units.inv_mul (u w), mul_apply]; rfl⟩
theorem component_glPi (u : ∀ w : Ov v, GL ι (Fv E w.1)) (w : Ov v) : gw w (glPi u) = u w := Units.ext rfl
theorem gl_ext {g h : GL ι (SemilocalCompletion v)} (e : ∀ w : Ov v, gw w g = gw w h) : g = h :=
  Units.ext (Matrix.ext fun a b => funext fun w => by
    have := congrArg (fun x : GL ι (Fv E w.1) => x.val a b) (e w)
    exact this)
end comp
def Odd (wt : Ov v → OddUnitaryIndex n → ℤ) : Prop := ∀ w x, wt (cO w) (sw x) = -wt w x
theorem odd_cocharacterWeight (μ : LocalCocharacter n v) : Odd (wtM μ) := by
  intro w x
  have e : cO (cO w) = w := Subtype.ext (AutomorphyLiftingStatement.cPl_cPl w.1)
  rcases x with (x | x) | x <;> simp [wtM, wG, sw, e]
theorem cL_one {w u : Pl E} (h : cP w = u) (a b : OddUnitaryIndex n) :
    cL h ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)) (sw b) (sw a)) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E u)) a b := by
  by_cases e : a = b
  · subst e; simp
  · rw [one_apply_ne (fun e' => e (oddIndex_swap_injective e').symm), one_apply_ne e, map_zero]
theorem sig_rad {wt : Ov v → OddUnitaryIndex n → ℤ} (hwt : Odd wt) {g : GL (OddUnitaryIndex n) (SemilocalCompletion v)}
    (hg : ∀ w, gw w g ∈ unipotentRadicalGL (wt w) (Fv E w.1)) (w : Ov v) : gw w (sig g) ∈ unipotentRadicalGL (wt w) (Fv E w.1) :=
  mem_unipotentRadicalGL.2 fun a b h => by
    rw [placeComponent_sig_apply, map_inv, mem_unipotentRadicalGL.1 (inv_mem (hg (cO w))) (sw b) (sw a) (by rw [hwt w a, hwt w b]; omega)]
    exact cL_one _ a b
theorem sig_par {wt : Ov v → OddUnitaryIndex n → ℤ} (hwt : Odd wt) {g : GL (OddUnitaryIndex n) (SemilocalCompletion v)}
    (hg : ∀ w, gw w g ∈ weightParabolicGL w.1 (-wt w)) (w : Ov v) : gw w (sig g) ∈ weightParabolicGL w.1 (-wt w) :=
  fun a b h => by
    rw [placeComponent_sig_apply, map_inv, (inv_mem (hg (cO w))) (sw b) (sw a) (by simp only [Pi.neg_apply] at h ⊢; rw [hwt w a, hwt w b]; omega)]
    exact map_zero _
def J (m : ℕ) : Subgroup (LocalOddUnitary n v) := ⨅ w : Ov v, (PrincipalCongruenceSubgroupGL w.1 (OddUnitaryIndex n) m).comap (cw w)
theorem mem_J {m : ℕ} {g : LocalOddUnitary n v} : g ∈ J m ↔ ∀ w, cw w g ∈ PrincipalCongruenceSubgroupGL w.1 (OddUnitaryIndex n) m := Subgroup.mem_iInf
theorem J_anti : Antitone (J (n := n) (v := v)) := fun _ _ h _ hg => mem_J.2 fun w => principalCongruenceSubgroupGL_anti h (mem_J.1 hg w)
theorem fac (μ : LocalCocharacter n v) {m : ℕ} (hm : 0 < m) {j : LocalOddUnitary n v} (hj : j ∈ J m) :
    ∃ u ∈ J m, (∀ w, cw w u ∈ unipotentRadicalGL (wtM μ w) (Fv E w.1)) ∧ ∀ w, cw w (u * j) ∈ weightParabolicGL w.1 (-wtM μ w) := by
  choose U hU1 hU2 hU3 using fun w : Ov v => LocalHarmonicAnalysis.Jac.iwahori (v := w.1) (hm := hm) (μ := wtM μ w) (hj := mem_J.1 hj w)
  set X := glPi U
  have hX : ∀ w, gw w X = U w := component_glPi U
  have hP : ∀ w, gw w (X * j.1) ∈ weightParabolicGL w.1 (-wtM μ w) := fun w => by rw [map_mul, hX]; exact hU3 w
  have hsj : sig j.1 = j.1 := (sig_eq_iff _).2 j.2
  have key : sig X * X⁻¹ = sig (X * j.1) * (X * j.1)⁻¹ := by rw [sig_mul, hsj]; group
  have h1 : sig X * X⁻¹ = 1 := gl_ext fun w => by
    rw [map_one]
    refine rad_opp (v := w.1) (μ := wtM μ w) ?_ ?_
    · rw [map_mul]
      exact mul_mem (sig_rad (odd_cocharacterWeight μ) (fun w => (hX w).symm ▸ hU1 w) w) (by rw [map_inv, hX]; exact inv_mem (hU1 w))
    · rw [key, map_mul]; exact mul_mem (sig_par (odd_cocharacterWeight μ) hP w) (by rw [map_inv]; exact inv_mem (hP w))
  have hXU : X ∈ UG (OddFormMatrix n (SemilocalCompletion v)) := (sig_eq_iff X).1 (mul_inv_eq_one.1 h1)
  refine ⟨⟨X, hXU⟩, mem_J.2 fun w => ?_, fun w => ?_, fun w => ?_⟩
  · show gw w X ∈ _; rw [hX]; exact hU2 w
  · show gw w X ∈ _; rw [hX]; exact hU1 w
  · exact hP w
end UnitaryLift.UnitaryMatrixIdentities
end
end
