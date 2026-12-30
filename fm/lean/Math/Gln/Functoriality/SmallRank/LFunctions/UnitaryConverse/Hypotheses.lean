import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Defs
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.MellinArgument
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {S : Finset (Pl E)}
def wF (ψ : UnramifiedTraceCharacter E) (N : ℕ) (f : LocalSectionFamilies₂ S n) (s : ℂ) (g : UnitaryLift.AdelicOddUnitary E n) : ℂ :=
  ∏ᶠ v : RealSubfieldPlacesOutside S, sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 g)
def Lvl (b0 : ℝ) (sg : ℤ) (f : LocalSectionFamilies₂ S n) (N : ℕ) : Prop := N ≠ 0 ∧ ∀ (v : RealSubfieldPlacesOutside S) (s : ℂ), b0 + 1 < sg * s.re →
  ∀ h, UnitaryLift.emb h ∈ PrincipalCongruenceOddUnitary n v.1 N → SymplecticTransfer.rt h (f v s) = f v s
def KX (ψ : UnramifiedTraceCharacter E) (f : LocalSectionFamilies₂ S n) (sg : ℤ) (ς : ℝ) (h : ℝ → ℂ) (N : ℕ) (γ : GG n E) (u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, h τ * (u : ℂ) ^ (sg * ς + τ * Complex.I : ℂ) *
    wF ψ N f (sg * ς + τ * Complex.I) (rationalPointsToAdelic₂ γ)
def h0 (s0 : ℝ) (j : ℕ) (s : ℂ) : ℂ := Complex.exp (s ^ 2) * ((s - s0) ^ j)⁻¹
structure SemilocalFunctionConditions (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) (κ : ℝ) (w : UnitaryLift.AdelicOddUnitary E n → ℂ) : Prop where
  cont : Continuous w
  dep : ∀ g g', (∀ x, archimedeanProjection x g = archimedeanProjection x g') → (∀ x ∈ S, pV (UnitaryLift.orb x) g = pV (UnitaryLift.orb x) g') → w g = w g'
  eqv : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), (∀ v : RealSubfieldPlacesOutside S, pV v.1 ν = 1) → ∀ g, w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * w g
  inf : ∃ C, ∀ g (t : AutomorphicRepresentationsGL.CP E → Fin n → ℂˣ), (∀ x, ∃ ν ∈ OddUnitaryBorelRadical n ℂ, ∃ ε, ∃ k : GG n ℂ, UnitaryLift.mat k * (UnitaryLift.mat k)ᴴ = 1 ∧
      (archimedeanProjection x g : GG n ℂ) = ν * mG (SymplecticTransfer.dg (t x)) * anisotropicDiagonalElement ε * k) →
    ‖w g‖ ≤ C * (∏ x, ∏ i, max ‖(t x i : ℂ)‖ ‖(t x i : ℂ)‖⁻¹) ^ (-κ)
  fin : ∀ x ∈ S, ∃ Ω : Set (GL (Fin (2 * n + 1)) (Fv E x)), IsCompact Ω ∧ ∀ g, w g ≠ 0 → ∃ ν, ∃ y ∈ Ω, SymplecticTransfer.UniT ν ∧
    (UnitaryLift.toGL (UnitaryLift.atO x) (pV (UnitaryLift.orb x) g) : GL (Fin (2 * n + 1)) (Fv E x)) = ν * y
def IsUnipotentCosetTransversal (Rp : Set (GG n E)) : Prop := ∀ γ, ∃! r, r ∈ Rp ∧ ∃ ν ∈ OddUnitaryBorelRadical n E, γ = ν * r
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}
def Ord {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) (g : ℂ → ℂ) (k : Pl E → ℤ) (s0 : ℝ) (j : ℕ) : Prop :=
  ∀ σ 𝒲 z L, InT m σ0 σ 𝒲 z → UnitaryLift.EntireFunctionalEquation ℒ φ σ (fun s => g s * UnitaryLift.monomialTwistFactor σ0 k z) L →
  ∀ (W : ∀ v : RealSubfieldPlacesOutside σ0.S, UnitaryLift.LocalOddUnitary n v.1 → ℂ) (R : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ), (∀ v, W v ∈ 𝒲 v.1 ∧ Differentiable ℂ (R v) ∧
    UnitaryLift.ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (d.fA v) (d.fB v) (W v) (R v)) →
    (j : ℕ∞) ≤ analyticOrderAt L (1 / 2 + s0) + ∑ v ∈ pk.T, analyticOrderAt (R v) s0
def SectionSeriesIdentity (pk : LocalPack m σ0 φ) (ℒ : LT E n) (g : ℂ → ℂ) (k : Pl E → ℤ) (κ' ς : ℝ) : Prop :=
  ∃ (wA wB : UnitaryLift.AdelicOddUnitary E n → ℂ) (γ : ℝ → ℂ), SemilocalFunctionConditions ψ σ0.S κ' wA ∧ SemilocalFunctionConditions ψ σ0.S κ' wB ∧ wA ≠ 0 ∧ Continuous γ ∧
    (∃ C c : ℝ, ∀ τ, ‖γ τ‖ ≤ C * Real.exp (c * |τ|)) ∧
    ∀ ξ (d : pk.AdmissibleSectionData ℒ ξ) (s0 : ℝ) (j : ℕ), |s0| ≤ 1 / 2 → Ord d g k s0 j → ∀ N, 2 ∣ N → Lvl b0 1 d.fA N → Lvl b0 (-1) d.fB N →
    ∀ Rp, IsUnipotentCosetTransversal Rp → ∀ x : UnitaryLift.AdelicOddUnitary E n, ∀ u > 0,
      ∑' y : Rp, wA (rationalPointsToAdelic₂ y.1 * x) * KX ψ d.fA 1 ς
        (fun τ => h0 s0 j (ς + τ * Complex.I) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) N y.1 u =
      ∑' y : Rp, wB (rationalPointsToAdelic₂ y.1 * x) * KX ψ d.fB (-1) ς
        (fun τ => h0 s0 j (-ς + τ * Complex.I) * γ τ * ∏' v, pk.ℓB v (-ς + τ * Complex.I)) N y.1 u
def UnitarySeriesHypotheses : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∀ κ' : ℝ,
  UnitaryLift.ForAllUnitaryLiftData n d n0 fun _ _ _ _ _ _ m σ0 ℒ => ∀ (φ : UnitaryLift.Datum σ0.S n b0) g k, UnitaryLift.IsNiceWithTwistFactor m σ0 ℒ φ g k →
    ∀ pk : LocalPack m σ0 φ, SectionSeriesIdentity pk ℒ g k κ' ς
section loc
variable {v : UnitaryLift.V E} (χ : UnitaryLift.Psi v) (s : ℂ) (f : UnitaryLift.LocalEvenUnitary n v → UnitaryLift.FnL n v) (N : ℕ)
structure IsWhittakerSectionOfLevel : Prop where
  ok : UnitaryLift.IsUnramifiedAdditiveDatum χ
  triv : ∀ w x, ‖x‖ ≤ 1 → χ w x = 1
  sec : UnitaryLift.IsSec ⊤ s f
  wh : ∀ x, UnitaryLift.WhL χ (f x)
  two : 2 ∣ N
  ne : N ≠ 0
  lvl : ∀ h, UnitaryLift.emb h ∈ PrincipalCongruenceOddUnitary n v N → SymplecticTransfer.rt h f = f
abbrev mW (w : UnitaryLift.Ov v) (g : UnitaryLift.LocalOddUnitary n v) := (UnitaryLift.toGL w g).val
end loc
def LocalSectionProperties : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : UnitaryLift.V E) (χ : UnitaryLift.Psi v), 1 ≤ n →
  (∀ s (f : UnitaryLift.LocalEvenUnitary n v → UnitaryLift.FnL n v) N, IsWhittakerSectionOfLevel χ s f N →
    (∀ ν ∈ OddUnitaryBorelRadical n (UnitaryLift.SemilocalCompletion v), ∀ g, sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (ν * g) = UnitaryLift.semilocalAddChar₂ χ (UnitaryLift.whittakerArgument ν) * sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g) ∧
    (∀ a, sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (mG a) = open Classical in
      if ∀ x : Fin n → UnitaryLift.SemilocalCompletion v, ‖x‖ ≤ 1 → UnitaryLift.semilocalAddChar₂ χ (N * ((SymplecticTransfer.eA n _ ᵥ* a.val) ⬝ᵥ x)) = 1 then
        ((∏ w : UnitaryLift.Ov v, ‖(N : Fv E w.1)‖ ^ n : ℝ) : ℂ) * (UnitaryLift.abA a : ℂ) ^ (s + 1 + n / 2) * f 1 a else 0) ∧
    (UnitaryLift.Odd χ → (∀ w : UnitaryLift.Ov v, ‖(N : Fv E w.1)‖ = 1) → (∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, f k 1 = 1) → ∀ g ∈ UnitaryLift.OddUnitaryIntegralPoints n v,
      sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g = 1) ∧
    ∀ R : ℝ, (∀ x, f x ≠ 0 → ∃ (a : UnitaryLift.LocalSiegelLevi n v) (b β : UnitaryLift.Skew n (UnitaryLift.SemilocalCompletion v)), (∀ i j, ‖β.1 i j‖ ≤ R) ∧ x = UnitaryLift.mH a * UnitaryLift.nH b * UnitaryLift.wH n _ * UnitaryLift.nH β) →
      (∀ w : UnitaryLift.Ov v, ‖(N : Fv E w.1)‖ * max 1 R < 1) → ∀ g, sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g ≠ 0 →
      ∀ w, ((mW w g).submatrix (hi n) (lo n)).det ≠ 0) ∧
  (∀ (b0 C : ℝ) (c : ℤ) (D : ℕ), 0 ≤ b0 → ∃ C' Cv : ℝ, 1 ≤ Cv ∧
    (UnitaryLift.Odd χ → C = 1 → c = 0 → D = n * (n - 1) → C' = 1 ∧ Cv = 1) ∧
    ∀ s (f : UnitaryLift.LocalEvenUnitary n v → UnitaryLift.FnL n v) N, IsWhittakerSectionOfLevel χ s f N → (∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, UnitaryLift.SemilocalWhittakerBound b0 C c D (f k)) →
    ∀ g, sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g ≠ 0 → (∀ w : UnitaryLift.Ov v, (∃ y : Fin (2 * n + 1) → Fv E w.1,
        ‖y - Pi.single (mid n) 1‖ ≤ ‖(N : Fv E w.1)‖ ∧ ∀ i : Fin (2 * n + 1), n ≤ i.1 →
          (mW w g *ᵥ y) i = if i = mid n then 1 else 0) ∧ rh (mW w g) n = rh (mW w g) (n + 1) ∧
        ∀ k, n < k → k ≤ 2 * n → ‖(N : Fv E w.1)‖ * rh (mW w g) (k + 1) ≤ Cv * rh (mW w g) k) ∧
      ‖sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g‖ ≤ C' * (∏ w, rh (mW w g) (n + 1)) ^ (-(s.re + 1 + n / 2)) *
        (∏ w, tau n (mW w g)) ^ (b0 + n ^ 2)) ∧
  ∀ (σ : ℝ → ℂ) (f : ℝ → UnitaryLift.LocalEvenUnitary n v → UnitaryLift.FnL n v) N, (∀ τ, IsWhittakerSectionOfLevel χ (σ τ) (f τ) N) → Continuous σ →
    (∀ x a, Continuous fun τ => f τ x a) → ∀ g, Continuous fun τ => sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) (f τ)) g
def AveragingDataFromIdentity : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ κ' b0 ς s0 : ℝ) (j : ℕ) (ψ : UnramifiedTraceCharacter E)
  (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) (φ : UnitaryLift.Datum σ0.S n b0) (pk : LocalPack m σ0 φ) g k,
  1 ≤ n → UnitaryLift.Unr E → 0 ≤ b0 → b0 + 2 ≤ ς → 0 ≤ κ' → |s0| ≤ 1 / 2 → SectionSeriesIdentity pk ℒ g k κ' ς →
  (∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, Ord d g k s0 j) → LocFam (φ.P ψ) ∧ CjS σ0.S ∧ ∃ 𝒢 : SemilocalUnitaryGroup σ0.S n,
    Nonempty (KernelIdentityFamily (φ.P ψ) 𝒢 b0 (b0 + n ^ 2) ς κ'
      (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => h0 s0 j s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s))
def LocalImpliesAveragingData : Prop := LocalSectionProperties → AveragingDataFromIdentity
end UnitaryConverseTheorem
end
end
section
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open UnitaryLift (UnramifiedTraceCharacter Sigma0 BorelRadicalQuotientMeasure LT LocalPack)
def UnitaryZetaEquation : Prop := ∀ n d n0 : ℕ, 1 ≤ n → UnitaryLift.ForAllUnitaryLiftData n d n0 fun _ _ _ _ _ _ m σ0 ℒ => UnitaryLift.GammaFactorProportionality m σ0 ℒ
def StPack : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n)
  (σ0 : Sigma0 ψ n κ) (ℒ : LT E n), 1 ≤ n → UnitaryLift.Unr E → UnitaryLift.Lift m σ0 ℒ → UnitaryLift.GammaFactorProportionality m σ0 ℒ →
  (∀ b0 : ℝ, 0 ≤ b0 → ∀ φ : UnitaryLift.Datum σ0.S n b0, ∃ pk : LocalPack m σ0 φ, pk.HasAdmissibleSections ℒ) ∧
  ∀ φ : UnitaryLift.Datum σ0.S n 0, UnitaryLift.InfGood ψ φ → ∃ pk : LocalPack m σ0 φ, pk.LocalPropertiesAtZero ℒ
def UnitaryConverseFromZetaEquation : Prop := UnitaryZetaEquation → StPack → UnitarySeriesHypotheses → AveragingDataFromIdentity → MainTheoremFromIdentity → NonvanishingFromIdentity → UnitaryLift.UnitaryLiftTheorem ∧ UnitaryLift.Lemma57 ∧ UnitaryLift.Lemma58
end UnitaryConverseTheorem
end
end
