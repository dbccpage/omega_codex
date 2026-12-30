import Gln.Functoriality.Icosahedral.ConverseTheoremAbstract
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.Cv
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG tG AdeleRingProduct ArchimedeanCompletionProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi χK)
open RankinSelbergTheory (em archimedeanEmbedding iT ad adI χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac AeS adelicBlockElement archimedeanBlockElement AdelicRowVector ArchimedeanGL₃)
open UnitaryConverseTheorem.Cp (IsGaugeBounded ser dualWhittaker₃ RationalUnipotentQuotient rho LocalWhittakerSpaces)
open UnitaryConverseTheorem (HasLocallyUniformModerateGrowth LocallyUniformAbsConv Pif AutFam LocFam GLFiniteAdeles)
theorem two_le_five : 2 ≤ 5 := by norm_num
section gen
variable {K : Type} [Field K] [NumberField K]
abbrev GG (K : Type) [Field K] [NumberField K] (n : ℕ) := RankinSelbergTheory.G K n
def bG (K : Type) [Field K] [NumberField K] : GG K 5 := rationalToAdelicGL₄ K _ (RankinSelbergTheory.wm K 5 2)
def ser2 (W : GG K 5 → ℂ) (g : GG K 5) : ℂ := ∑' q : RationalUnipotentQuotient K 2, W (em two_le_five (rationalToAdelicGL₄ K _ q.out) * g)
def DualWhittakerSum (B : GG K 5 → ℂ) (g : GG K 5) : ℂ := ser (n := 4) B (bG K * iT g)
def BlockIntegral (l : Measure (Fin 2 → AdelicRowVector K (Fin 2))) (B : GG K 5 → ℂ) (h : GG K 2) : ℂ := ∫ x, B (adelicBlockElement 5 h x * bG K) ∂l
def ArchMatrixIntegral (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct K)) (B : ArchimedeanGL₃ K 5 → ℂ) (h : ArchimedeanGL₃ K 2) : ℂ := ∫ x, B (archimedeanBlockElement 5 h x * (bG K).1) ∂l
def ContinuesZetaIntegralGL2 (ν : Measure (ArchimedeanGL₃ K 2)) (α : ℝ) (a : ArchimedeanGL₃ K 2 → ℂ) (M : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ M {s | α < s.re} ∧ (∀ p q : ℝ, α < p → ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q →
    ‖M s‖ ≤ C * (1 + |s.im|) ^ N) ∧ ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re →
    Integrable (fun h => a h * (adI h : ℂ) ^ (s - 3 / 2)) ν ∧ M s = ∫ h, a h * (adI h : ℂ) ^ (s - 3 / 2) ∂ν
def ArchFE5 (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct K)) (𝒲 : Set (ArchimedeanGL₃ K 5 → ℂ)) (ρ : Cusp K (Fin 2)) (α : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ w : ArchimedeanGL₃ K 2 → ℂ, Continuous w ∧ w ≠ 0 ∧ Fac false ρ w ∧ ∀ ν, RankinSelbergTheory.IsSec ν → ∀ W ∈ 𝒲, ∃ M Md : ℂ → ℂ,
    ContinuesZetaIntegralGL2 ν α (fun h => W (archimedeanEmbedding two_le_five h) * w h) M ∧ ContinuesZetaIntegralGL2 ν α (fun h => ArchMatrixIntegral l (TotallyRealFunctoriality.dualWhittakerArchimedean W) h * TotallyRealFunctoriality.dualWhittakerArchimedean w h) Md ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → Md (1 - s) = g s * M s
def localTypeCharacterGL2 (u : AdelicSymplecticBasics.Pl K) (j : GLv (Fin 2) u) : ℂ := psi u (characterArgumentGL2 (SymplecticTransfer.unif u) j)
def localTypeCharacterGL5 (u : AdelicSymplecticBasics.Pl K) (κ : GLv (Fin 5) u) : ℂ := psi u (characterArgumentGL5 (SymplecticTransfer.unif u) κ)
def HasInverseTypeVector (u : AdelicSymplecticBasics.Pl K) (ρ : Rp (GLv (Fin 2) u)) : Prop :=
  ∃ y : ρ.Y, y ≠ 0 ∧ ∀ j, InJ (SymplecticTransfer.unif u) j → ρ.π j y = (localTypeCharacterGL2 u j)⁻¹ • y
def TyJ (u : AdelicSymplecticBasics.Pl K) (X : GLv (Fin 5) u → ℂ) : Prop := ∀ j, InJ (SymplecticTransfer.unif u) j → ∀ g, X (g * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb two_le_five j) = localTypeCharacterGL2 u j * X g
def TyK (u : AdelicSymplecticBasics.Pl K) (r : ℕ) (X : GLv (Fin 5) u → ℂ) : Prop := ∀ κ, InLevelSubgroup (SymplecticTransfer.unif u) r κ → ∀ g, X (g * κ) = localTypeCharacterGL5 u κ * X g
def AllK (P : ∀ (K : Type) [Field K] [NumberField K], Prop) : Prop := ∀ (K : Type) [Field K] [NumberField K], P K
def AdelesAreAbstractData : Prop := AllK fun K _ _ => ∀ u : AdelicSymplecticBasics.Pl K, SymplecticTransfer.Unram u (psi u) → ∃ D : AD K (AdeleRingProduct K) (Fv K u), D.φ = φK K ∧ D.χ = χK K ∧
  D.ϖ = SymplecticTransfer.unif u ∧ (∀ g : GG K 5, D.loc (jG g) = cp u g.2) ∧ (∀ κ, D.jl κ = jG (finitePlaceEmbeddingGL u κ)) ∧ ∀ x, D.χ (D.ι x) = psi u x
def IteratedMeanEqWhittaker : Prop := AllK fun K _ _ => ∀ (u : AdelicSymplecticBasics.Pl K) (D : AD K (AdeleRingProduct K) (Fv K u)), D.φ = φK K → D.χ = χK K → ∀ f : GG K 5 → ℂ,
  Continuous f → (∀ γ, InP γ → InSubgroupQ γ → ∀ g, f (rationalToAdelicGL₄ K _ γ * g) = f g) → ∀ g, D.cfY (fun x => f (tG x)) (jG g) = PartialWhittakerCoefficient (χb K true) 3 f g
def LocalTypeVector : Prop := AllK fun K _ _ => ∀ (u : AdelicSymplecticBasics.Pl K) (ρ : Rp (GLv (Fin 5) u)), SymplecticTransfer.Unram u (psi u) → ρ.Good → Generic ρ (psi u) →
  ∃ (r : ℕ) (X : GLv (Fin 5) u → ℂ), 1 ≤ r ∧ X ∈ Wh ρ (psi u) ∧ TyK u r X ∧ X (y0 (SymplecticTransfer.unif u)) ≠ 0
def CuspidalTypeSupercuspidal : Prop := AllK fun K _ _ => ∀ (u : AdelicSymplecticBasics.Pl K) (ρ : Rp (GLv (Fin 2) u)), SymplecticTransfer.Unram u (psi u) → ρ.Good → HasInverseTypeVector u ρ → AutomorphicRepresentationsGL.SC ρ
def SeriesInvariance : Prop := AllK fun K _ _ => ∀ (b : Bool) (W : GG K 5 → ℂ), IsGaugeBounded (n := 4) b W →
  (∀ γ, InP γ → ∀ g, ser (n := 4) W (rationalToAdelicGL₄ K _ γ * g) = ser (n := 4) W g) ∧ (∀ γ, InSubgroupQ γ → ∀ g, DualWhittakerSum W (rationalToAdelicGL₄ K _ γ * g) = DualWhittakerSum W g) ∧
  Continuous (DualWhittakerSum W) ∧ HasLocallyUniformModerateGrowth (DualWhittakerSum W) ∧ ∀ g, PartialWhittakerCoefficient (χb K b) 1 (ser (n := 4) W) g = W g
def PeriodIdentityU : Prop := AllK fun K _ _ => ∀ W : GG K 5 → ℂ, IsGaugeBounded (n := 4) true W → ∀ g,
  Summable (fun q : RationalUnipotentQuotient K 2 => ‖W (em two_le_five (rationalToAdelicGL₄ K _ q.out) * g)‖) ∧ PartialWhittakerCoefficient (χb K true) 3 (ser (n := 4) W) g = ser2 W g
def PeriodIdentityV : Prop := AllK fun K _ _ => ∀ l : Measure (Fin 2 → AdelicRowVector K (Fin 2)), l.IsAddHaarMeasure → ∃ c : ℝ, 0 < c ∧
  ∀ B : GG K 5 → ℂ, IsGaugeBounded (n := 4) false B → ∀ h : GG K 2,
    (∀ q : RationalUnipotentQuotient K 2, Integrable (fun x => B (adelicBlockElement 5 (rationalToAdelicGL₄ K _ q.out * h) x * bG K)) l) ∧
    Summable (fun q : RationalUnipotentQuotient K 2 => ∫ x, ‖B (adelicBlockElement 5 (rationalToAdelicGL₄ K _ q.out * h) x * bG K)‖ ∂l) ∧
    PartialWhittakerCoefficient (χb K true) 3 (DualWhittakerSum B) (em two_le_five (iT h)) = c * (ad h : ℂ) ^ (-2 : ℂ) * ∑' q : RationalUnipotentQuotient K 2, BlockIntegral l B (rationalToAdelicGL₄ K _ q.out * h)
def UnfoldingGL2 : Prop := AllK fun K _ _ => ∀ (b : Bool) (a : GG K 2 → ℂ) (μ : Measure (GG K 2)) D DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 2 μ D → IsRationalFundamentalDomain 0 μ DN →
  Continuous a → (∀ u : GG K 2, SymplecticTransfer.UniT (jG u) → ∀ h, a (u * h) = χb K b (SymplecticTransfer.supA (jG u).val) * a h) →
  ∀ φ, Au φ → (∃ B, ∀ h, ‖φ h‖ ≤ B) → ∀ s : ℂ, IntegrableOn (fun h => ‖a h‖ * ad h ^ s.re) DN μ →
    IntegrableOn (fun h => (∑' q : RationalUnipotentQuotient K 2, a (rationalToAdelicGL₄ K _ q.out * h)) * φ h * (ad h : ℂ) ^ s) D μ ∧
    ∫ h in D, (∑' q : RationalUnipotentQuotient K 2, a (rationalToAdelicGL₄ K _ q.out * h)) * φ h * (ad h : ℂ) ^ s ∂μ =
      ∫ h in DN, a h * PartialWhittakerCoefficient (χb K !b) 1 φ h * (ad h : ℂ) ^ s ∂μ
def ConvergesFarRightZero : Prop := AllK fun K _ _ => ∀ (b : Bool) (W : GG K 5 → ℂ), IsGaugeBounded (n := 4) b W → ∀ (μ : Measure (GG K 2)) DN, μ.IsHaarMeasure →
  IsRationalFundamentalDomain 0 μ DN → ∃ x₀ : ℝ, ∀ σ > x₀, IntegrableOn (fun h => ‖W (em two_le_five h)‖ * ad h ^ σ) DN μ
def ConvergesFarRightTwo : Prop := AllK fun K _ _ => ∀ (l : Measure (Fin 2 → AdelicRowVector K (Fin 2))) (B : GG K 5 → ℂ), l.IsAddHaarMeasure → IsGaugeBounded (n := 4) false B →
  (∀ h, Integrable (fun x => B (adelicBlockElement 5 h x * bG K)) l) ∧ Continuous (BlockIntegral l B) ∧
  (∀ u : GG K 2, SymplecticTransfer.UniT (jG u) → ∀ h, BlockIntegral l B (u * h) = χb K false (SymplecticTransfer.supA (jG u).val) * BlockIntegral l B h) ∧
  ∀ (μ : Measure (GG K 2)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∃ x₀ : ℝ, ∀ σ > x₀,
    IntegrableOn (fun h => (∫ x, ‖B (adelicBlockElement 5 h x * bG K)‖ ∂l) * ad h ^ σ) DN μ
def FPr : Prop := AllK fun K _ _ => ∀ f : GG K 5 → ℂ, Continuous f → HasLocallyUniformModerateGrowth f → (∀ γ, InP γ → InSubgroupQ γ → ∀ g, f (rationalToAdelicGL₄ K _ γ * g) = f g) →
  Au (fun h => PartialWhittakerCoefficient (χb K true) 3 f (em two_le_five h)) ∧ HasLocallyUniformModerateGrowth fun h => PartialWhittakerCoefficient (χb K true) 3 f (em two_le_five h)
def Spec2 : Prop := AllK fun K _ _ => ∀ (f : GG K 2 → ℂ) (u : AdelicSymplecticBasics.Pl K) (μ : Measure (GG K 2)) D, SymplecticTransfer.Unram u (psi u) →
  μ.IsHaarMeasure → IsRationalFundamentalDomain 2 μ D → Au f → HasLocallyUniformModerateGrowth f → (∃ U : Subgroup (RankinSelbergTheory.GF K 2), IsOpen (U : Set (RankinSelbergTheory.GF K 2)) ∧ Fix U f) →
  (∀ j, InJ (SymplecticTransfer.unif u) j → ∀ h, f (h * finitePlaceEmbeddingGL u j) = localTypeCharacterGL2 u j * f h) →
  (∀ π : Cusp K (Fin 2), Cen π.1 0 → ∃ 𝒮 : Set (GG K 2 → ℂ), (∃ φ ∈ 𝒮, φ ≠ 0) ∧ ∀ φ ∈ 𝒮, φ ∈ π.1 ∧ IsSmoothBoundedCuspidal φ ∧ (∀ g, SymplecticTransfer.rt g φ ∈ 𝒮) ∧
    ∀ θ : ℝ → ℂ, Continuous θ → HasCompactSupport θ → IntegrableOn (fun h => f h * φ h * θ (Real.log (ad h))) D μ ∧
      ∫ h in D, f h * φ h * θ (Real.log (ad h)) ∂μ = 0) → f = 0
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
variable {k : Fld} [NumberField k]
def NiceForTypeTwists (u : AutomorphicTensorProduct.Pl k) (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)) (φ : CD (∅ : Finset (AutomorphicTensorProduct.Pl k)) 5) (𝒲 : Set (ArchimedeanGL₃ k 5 → ℂ)) (x₀ : ℝ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ ρ : Cusp k (Fin 2), ρ.Unitary → HasInverseTypeVector u (ρ.loc u) → ∃ (α : ℝ) (g E Ed : ℂ → ℂ),
  0 ≤ α ∧ α < 1 / 2 ∧ ArchFE5 l 𝒲 ρ α g ∧ Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
  ∀ P Pd ε, φ.LE ρ P Pd ε → (∀ s : ℂ, x₀ ≤ s.re →
      HasProd (fun v : AutomorphicTensorProduct.Pl k => ((φ.D v).map fun a => evq v (P v a) s).prod⁻¹) (E s) ∧
      HasProd (fun v : AutomorphicTensorProduct.Pl k => ((φ.D v).map fun a => evq v (Pd v a) s).prod⁻¹) (Ed s)) ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → E s = c * g s * (∏ᶠ v : AutomorphicTensorProduct.Pl k, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
structure Dat (k : Fld) [NumberField k] where
  u : AutomorphicTensorProduct.Pl k
  l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)
  φ : CD (∅ : Finset (AutomorphicTensorProduct.Pl k)) 5
  ω : Hecke k
  𝒲 : Set (ArchimedeanGL₃ k 5 → ℂ)
  x₀ : ℝ
  unr : SymplecticTransfer.Unram u (psi u)
  haar : l.IsAddHaarMeasure
  uh : UH ω
  loc : ∀ v, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v
  fam : TotallyRealFunctoriality.WhittakerFamily (n := 4) ω 𝒲
  nice : NiceForTypeTwists u l φ 𝒲 x₀
def ConverseTheoremGL5 : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k),
  ∃ A : Isob k, rank A = 5 ∧ ∀ v, v ≠ D.u → isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
def Dat.φu (D : Dat k) : CD ({D.u} : Finset (AutomorphicTensorProduct.Pl k)) 5 := ⟨D.φ.D, fun v _ => D.φ.gen v (by simp), D.φ.unr⟩
def Dat.IsPureWhittakerTensor (D : Dat k) (X : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin 5) v → ℂ) : Prop := (∀ v, X v ∈ Wh (rho (n := 4) D.φ v) (psi v)) ∧ AeS X
def ForAllConverseData (P : ∀ (k : Fld) [NumberField k], Dat k → Prop) : Prop := In → ∀ (k : Fld) [NumberField k] (D : Dat k), P k D
def ConverseLocalComponents : Prop := ForAllConverseData fun k _ D => LocFam (LocalWhittakerSpaces (n := 4) D.φu) ∧ (∀ v, rho (n := 4) D.φu v = rho (n := 4) D.φ v ∧ ψv v = psi v) ∧ ∀ v,
  (rho (n := 4) D.φ v).Good ∧ Generic (rho (n := 4) D.φ v) (ψv v) ∧
    supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (rho (n := 4) D.φ v)) = (D.φ.D v).bind supp ∧ IsLocalCentralCharacter (rho (n := 4) D.φ v) (lch D.ω v) ∧
    (Submodule.span ℂ (Wh (rho (n := 4) D.φ v) (ψv v)) : Set _) = Wh (rho (n := 4) D.φ v) (ψv v)
def ClassE : Prop := ForAllConverseData fun k _ D => UnitaryConverseTheorem.Concl (LocalWhittakerSpaces (n := 4) D.φu) →
  ∃ A : Isob k, rank A = 5 ∧ ∀ v, v ≠ D.u → isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
def WhittakerGaugeBounds : Prop := ForAllConverseData fun k _ D => ∀ W ∈ D.𝒲, ∀ X, D.IsPureWhittakerTensor X → IsGaugeBounded (n := 4) true (pW W X) ∧ IsGaugeBounded (n := 4) false (dualWhittaker₃ (pW W X)) ∧
  (∀ g : GG k 5, D.IsPureWhittakerTensor (fun v => SymplecticTransfer.rt (cp v g.2) (X v)) ∧ SymplecticTransfer.rt g (pW W X) = pW (SymplecticTransfer.rt g.1 W) fun v => SymplecticTransfer.rt (cp v g.2) (X v)) ∧
  ∀ (c : kˣ) g, pW W X (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ c) * g) = pW W X g
def Eul : Prop := ForAllConverseData fun k _ D => ∀ l : Measure (Fin 2 → AdelicRowVector k (Fin 2)), l.IsAddHaarMeasure → ∃ C : ℂ,
  ∀ (μ : Measure (GG k 2)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∀ π : Cusp k (Fin 2), π.Unitary → ∃ w : ArchimedeanGL₃ k 2 → ℂ, w ≠ 0 ∧ Fac false π w ∧
    ∀ W ∈ D.𝒲, ∀ X, D.IsPureWhittakerTensor X → TyJ D.u (X D.u) → ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧
      ∀ s : ℂ, x₁ < s.re → I s = ∫ h in DN, pW W X (em two_le_five h) * pW w W' h * (ad h : ℂ) ^ (s - 3 / 2) ∂μ ∧
        I (1 - s) = C * ∫ h in DN, BlockIntegral l (dualWhittaker₃ (pW W X)) h * dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 3 / 2) ∂μ
def PeriodIdentityAtOne : Prop := ForAllConverseData fun k _ D => ∃ C : ℂ, ∀ W ∈ D.𝒲, ∀ X, D.IsPureWhittakerTensor X → TyJ D.u (X D.u) →
  PartialWhittakerCoefficient (χb k true) 3 (ser (n := 4) (pW W X)) 1 = C * PartialWhittakerCoefficient (χb k true) 3 (DualWhittakerSum (dualWhittaker₃ (pW W X))) 1
def FirstSeriesInvariant : Prop := ForAllConverseData fun k _ D => ∀ W ∈ D.𝒲, ∀ X r, D.IsPureWhittakerTensor X → 1 ≤ r → TyK D.u r (X D.u) → ∀ g : GG k 5, InLevelSubgroup (SymplecticTransfer.unif D.u) r (cp D.u g.2) →
  ∀ γ, InLevelSubgroup (SymplecticTransfer.unif D.u) r (cp D.u (rationalToAdelicGL₄ k _ γ).2) → ser (n := 4) (pW W X) (rationalToAdelicGL₄ k _ γ * g) = ser (n := 4) (pW W X) g
def Aut : Prop := ForAllConverseData fun _ _ D => ∃ Ψ, AutFam (LocalWhittakerSpaces (n := 4) D.φu) Ψ
def LocalTypeVectorTheorem : Prop := Grp → LocalTypeVector
def WhittakerGaugeReduction₂ : Prop := ConverseLocalComponents → WhittakerGaugeBounds
def ConverseEulerProductTheorem : Prop := ConverseLocalComponents → WhittakerGaugeBounds → ConvergesFarRightZero → ConvergesFarRightTwo → Eul
def ConverseFirstAnalyticStatement : Prop := WhittakerGaugeBounds → UnitaryConverseTheorem.Cp.Conv → SeriesInvariance → PeriodIdentityU → PeriodIdentityV → UnfoldingGL2 → ConvergesFarRightZero → ConvergesFarRightTwo → FPr → UnitaryConverseTheorem.Cp.MellinInversion → Spec2 → Eul → PeriodIdentityAtOne
def ConverseInvarianceStatement : Prop := Grp → Core → AdelesAreAbstractData → IteratedMeanEqWhittaker → WhittakerGaugeBounds → UnitaryConverseTheorem.Cp.Conv → SeriesInvariance → PeriodIdentityAtOne → FirstSeriesInvariant
def ConverseAutomorphyTheorem : Prop := Grp → ConverseLocalComponents → LocalTypeVector → WhittakerGaugeBounds → UnitaryConverseTheorem.Cp.Conv → SeriesInvariance → FirstSeriesInvariant → Aut
def SeriesInvarianceTheorem : Prop := UnitaryConverseTheorem.Cp.Conv → SeriesInvariance
def ConverseSecondAnalyticStatement : Prop := UnitaryConverseTheorem.Cp.Conv → PeriodIdentityU
def ConverseThirdAnalyticStatement : Prop := UnitaryConverseTheorem.Cp.Conv → PeriodIdentityV
end IcosahedralArtin.Cv
