import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.GammaBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TemperedBlocks
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField Filter Complex MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS WhittakerFamily GoodAt)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (IsCyclicBaseChangePair IsSplitOrSphericalAt DwI AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange ForAllComplexCyclicSteps)
open ArchimedeanWhittakerTheory.R (PsI DualZetaIntegral₃ IsDiscreteSeriesBlockData bp cn EntireWhittakerFamily₂ Str cZ)
def iLC (φ φ' : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (φ.bind fun x => φ'.map fun y => RankinSelbergTheory.iC (x.1 + y.1) (s + (x.2 + y.2))).prod
def iLR (φ φ' : Multiset (SymmetricPowerDeduction.RI × ℝ)) (s : ℂ) : ℂ := SymmetricPowerDeduction.Loc.ParameterLFactorInv (SymmetricPowerDeduction.Loc.tenP (l := locR) φ φ') s
section
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def invArchLFactorOfParameters (φ ψ : RP K → Multiset (SymmetricPowerDeduction.RI × ℝ)) (φ' ψ' : CP K → Multiset (ℤ × ℂ)) (s : ℂ) : ℂ :=
  (∏ w, iLR (φ w) (ψ w) s) * ∏ w, iLC (φ' w) (ψ' w) s
def invArchRankinSelbergL (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) : ℂ → ℂ := invArchLFactorOfParameters π.parR π'.parR π.parC π'.parC
def blockRealParameter (e k : Fin m → ℕ) (c : Fin m → ℂ) : Multiset (SymmetricPowerDeduction.RI × ℝ) :=
  (Finset.univ.filter fun i => ¬ UnitaryWhittaker.GammaStripBound.sc k i).val.map fun i =>
    (if h : 0 < k i then .inr (⟨k i, h⟩, (c i).im) else .inl (decide (Odd (e i)), (c i).im), (c i).re)
def prC (l : Fin m → ℤ) (z : Fin m → ℂ) : Multiset (ℤ × ℂ) := Finset.univ.val.map fun i => (l i, z i)
def OrderLeInCriticalStrip (a f : ℂ → ℂ) : Prop := ∀ s : ℂ, 0 < s.re → s.re < 1 → analyticOrderAt a s ≤ analyticOrderAt f s
def IAb (a b : ℂ → ℂ) : Prop := Differentiable ℂ a ∧ Differentiable ℂ b ∧ (∀ s : ℂ, 1 ≤ s.re → a s ≠ 0) ∧ ∀ s : ℂ, s.re ≤ 0 → b s ≠ 0
def ArchEntireContinuation (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ)) (ρ : Cusp K (Fin n)) (a b : ℂ → ℂ) : Prop :=
  ∃ w : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ, Continuous w ∧ w ≠ 0 ∧ RankinSelbergTheory.Fac false ρ w ∧ ∀ ν, RankinSelbergTheory.IsSec ν → ∀ W ∈ 𝒲, ∃ (G : ℂ → ℂ) (x T : ℝ),
    Differentiable ℂ G ∧ (∀ s : ℂ, x < s.re → G s = PsI ν W w s * a s ∧ G (1 - s) = DualZetaIntegral₃ ν W w s * b (1 - s)) ∧
    (∀ s : ℂ, T ≤ |s.im| → a s ≠ 0 ∧ b s ≠ 0) ∧
    ∀ p q : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q → T ≤ |s.im| → ‖G s / a s‖ ≤ C * (1 + |s.im|) ^ N
end
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
def NiceX {S : Finset (AutomorphicTensorProduct.Pl k)} (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (φ : CD S (n + 1)) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ))
    (x₀ : ℝ) : Prop := ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ), c ≠ 0 ∧ ∀ ρ l, TwS S t ρ l → ∃ a b E Ed : ℂ → ℂ,
  ArchEntireContinuation 𝒲 ρ a b ∧ IAb a b ∧ OrderLeInCriticalStrip a E ∧ Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
  ∀ P Pd ε, φ.LE ρ P Pd ε → (∀ s : ℂ, x₀ ≤ s.re →
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s) ∧
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (Ed s)) ∧
    MeromorphicEq (fun s => E s * b s) fun s => c * (∏ u ∈ S, (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) * a s *
      (∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
def ArchAtX (h : k ≤ k') (η : Hecke k) (d : ℕ) : Prop :=
  ∀ (b : CF k') (n : ℕ) (hn : 0 < n), b.f.Unitary → n + 1 = d * b.rk →
  ∃ (ω : Hecke k) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (C₀ : ℂ), UH ω ∧ WhittakerFamily ω 𝒲 ∧ C₀ ≠ 0 ∧
    (∀ v, GoodAt h b v → ccM ((Ai.Dat h η d b v).bind supp) = lch ω v) ∧
    ∀ (ρ : Cusp k (Fin n)) T c x y, IsCyclicBaseChangePair h η d hn ρ T c → RankinSelbergTheory.Gam T b.f x y → ∃ a a', ArchEntireContinuation 𝒲 ρ a a' ∧ IAb a a' ∧
      OrderLeInCriticalStrip a (invArchRankinSelbergL T b.f) ∧ MeromorphicEq (fun s => (∏ᶠ v, c v) ^ b.rk * x s * a' s) fun s => C₀ * a s * y s
def ArchBAtX (h : k ≤ k') : Prop := ∀ (A : Isob k) (n : ℕ) (hn : 0 < n), AutomorphicTensorProduct.Unit A → rank A = n + 1 →
  ∃ (ω : Hecke k') (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k' (n + 1) → ℂ)) (C₀ : ℂ), UH ω ∧ WhittakerFamily ω 𝒲 ∧ C₀ ≠ 0 ∧
    (∀ w, IsSplitOrSphericalAt h A (und h w) → ccM ((DwI h A w).bind supp) = lch ω w) ∧
    ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c G, TotallyRealFunctoriality.IsExactInductionWithConstants h (cf τ hn) X c → IsIsobaricArchimedeanGamma X A G → ∃ a a', ArchEntireContinuation 𝒲 τ a a' ∧ IAb a a' ∧
      OrderLeInCriticalStrip a (fun s => (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod) ∧
      MeromorphicEq G fun s => (∏ᶠ v, c v) ^ (n + 1) * C₀ * (a s / a' s)
end
def CriticalStripHolomorphy (k : Fld) [NumberField k] : Prop := ∀ (n m : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) P Pd ε f, m < n → 0 < m →
  π.Unitary → π'.Unitary → RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε → Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f → OrderLeInCriticalStrip (invArchRankinSelbergL π π') f
def ConverseTheoremEntire : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (φ : CD S (n + 1))
  (ω : Hecke k) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (x₀ : ℝ), 2 ≤ n → S.Nonempty → UH ω →
  (∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v) → WhittakerFamily ω 𝒲 → NiceX t φ 𝒲 x₀ →
  ∃ A : Isob k, rank A = n + 1 ∧ ∀ v ∉ S, isobaricSupport A v = (φ.D v).bind supp ∧ (UnrS (φ.D v) → SphI A v)
def BlockParityCondition {K : Type} [Field K] [NumberField K] {m : ℕ} (e k : RP K → Fin m → ℕ) : Prop :=
  ∀ v (i j : Fin m), 0 < k v i → j.val = i.val + 1 → (e v i + e v j + k v i + 1) % 2 = 0
def CuspFormFamilyExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (ρ : Cusp K (Fin m)) (lN : Measure (RankinSelbergTheory.ArchUnipotent K m)) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)),
  0 < m → ρ.Unitary → lN.IsHaarMeasure → ν.IsHaarMeasure → ∃ e l k w c, IsDiscreteSeriesBlockData k ∧ EntireWhittakerFamily₂ lN ν e l k w ∧ BlockParityCondition e k ∧
    (∀ v, ρ.parR v = blockRealParameter (e v) (k v) (c.1 v)) ∧ (∀ v, ρ.parC v = prC (l v) (c.2 v)) ∧
    (∀ i, (∀ v, |((cn k c).1 v i).re| < 1 / 2) ∧ ∀ v, |(c.2 v i).re| < 1 / 2) ∧
    RankinSelbergTheory.Ind ρ e (bp k c).1 l c.2 ∧ w (bp k c) ≠ 0 ∧ RankinSelbergTheory.Fac false ρ (w (bp k c))
def ArchLFactorsWithZeros : Prop := ∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) e l k e' l' k', IsDiscreteSeriesBlockData k → IsDiscreteSeriesBlockData k' → BlockParityCondition e k → BlockParityCondition e' k' →
  ∃ iL iL' : ℂ → ArchimedeanWhittakerTheory.Par K m × ArchimedeanWhittakerTheory.Par K n → ℂ, (∀ s, Differentiable ℂ (iL s) ∧ Differentiable ℂ (iL' s)) ∧
    (∀ R : ℝ, ∃ C : ℝ, ∀ s p, |s.re| ≤ R → ‖p‖ ≤ R → ‖iL s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖iL' s p‖ ≤ C * Real.exp (C * |s.im|)) ∧
    ∀ p : ArchimedeanWhittakerTheory.Par K m × ArchimedeanWhittakerTheory.Par K n, Differentiable ℂ (iL · p) ∧ Differentiable ℂ (iL' · p) ∧
      (∀ s, Str 0 ⊤ s (cn k p.1) (cn k' p.2) → iL s p ≠ 0) ∧ (∀ s, Str ⊥ 1 s (cn k p.1) (cn k' p.2) → iL' s p ≠ 0) ∧
      BaseChangeAndInduction.MeromorphicEq (fun s => iL s p / iL' s p) (ArchimedeanWhittakerTheory.TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2)) ∧
      (∀ s : ℂ, 1 + 2 * ‖p‖ ≤ |s.im| → iL s p ≠ 0 ∧ iL' s p ≠ 0) ∧
      (∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 + 2 * ‖p‖ ≤ |s.im| →
        ‖(iL s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖(iL' s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|)) ∧
      (∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → 1 + 2 * ‖p‖ ≤ |s.im| →
        ‖iL s p / iL' s p‖ ≤ C * |s.im| ^ N ∧ ‖iL' s p / iL s p‖ ≤ C * |s.im| ^ N) ∧
      ∀ s, analyticOrderAt (iL · p) s = analyticOrderAt (invArchLFactorOfParameters (fun w => blockRealParameter (e w) (k w) (p.1.1 w)) (fun w => blockRealParameter (e' w) (k' w) (p.2.1 w))
        (fun w => prC (l w) (p.1.2 w)) fun w => prC (l' w) (p.2.2 w)) s
def ArchimedeanBoundAllTwists : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) e l (k : RP K → Fin (n + 1) → ℕ) (c : ArchimedeanWhittakerTheory.Par K (n + 1))
  (ω : Hecke K), 0 < n → ArchimedeanWhittakerTheory.UHe ω → IsDiscreteSeriesBlockData k → BlockParityCondition e k →
  (∀ i, (∀ w, |((cn k c).1 w i).re| < 1 / 2) ∧ ∀ w, |(c.2 w i).re| < 1 / 2) →
  (∀ z : IdeleGroup₃ K, (ω.χ (z.1, 1) : ℂ) = cZ e l (bp k c) z) → ∃ 𝒲, WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp K (Fin n)), ρ.Unitary → ∃ e' u' l' z' a a', RankinSelbergTheory.Ind ρ e' u' l' z' ∧
    BaseChangeAndInduction.MeromorphicEq (fun s => a s / a' s) (ArchimedeanWhittakerTheory.TateGammaProduct e l (bp k c) e' l' (u', z')) ∧ ArchEntireContinuation 𝒲 ρ a a' ∧ IAb a a' ∧
    ∀ s, analyticOrderAt a s = analyticOrderAt
      (invArchLFactorOfParameters (fun w => blockRealParameter (e w) (k w) (c.1 w)) ρ.parR (fun w => prC (l w) (c.2 w)) ρ.parC) s
def SmallParametersDetermined : Prop := (∀ X Y : Multiset (ℤ × ℂ), (∀ x ∈ X + Y, |x.2.re| < 1 / 2) → pz X = pz Y → antiholomorphicExponents X = antiholomorphicExponents Y → X = Y) ∧
  (∀ φ ψ, Differentiable ℂ (iLC φ ψ) ∧ iLC φ ψ ≠ 0 ∧ iLC φ ψ = iLC ψ φ ∧
    iLC (φ.map fun x => (-x.1, x.2)) (ψ.map fun x => (-x.1, x.2)) = iLC φ ψ ∧ ∀ χ s, iLC (φ + χ) ψ s = iLC φ ψ s * iLC χ ψ s) ∧
  (∀ φ ψ, Differentiable ℂ (iLR φ ψ) ∧ iLR φ ψ ≠ 0 ∧ iLR φ ψ = iLR ψ φ ∧ ∀ χ s, iLR (φ + χ) ψ s = iLR φ ψ s * iLR χ ψ s) ∧
  ∀ φ ψ s, analyticOrderAt (iLR (weilInductionComplexReal φ) ψ) s = analyticOrderAt (iLC φ (restrictRealParameterToComplex ψ)) s
def ArchInductionComplexBase : Prop := Cyc fun k _ _ _ d _ _ η C => IsTotallyComplex k → ArchAtX C.le η d
def ArchInductionComplexQuadratic : Prop := Cyc fun _ k' _ _ d _ _ η C => d = 2 → IsTotallyComplex k' → ArchAtX C.le η d
def ArchBaseChangeComplexBase : Prop := Cyc fun k _ _ _ _ _ _ _ C => IsTotallyComplex k → ArchBAtX C.le
def ArchBaseChangeComplexQuadratic : Prop := Cyc fun _ k' _ _ d _ _ _ C => d = 2 → IsTotallyComplex k' → ArchBAtX C.le
def AIx : Prop := ForAllComplexCyclicSteps fun _ k' _ _ d _ _ η C => ArchAtX C.le η d → CriticalStripHolomorphy k' → AllAutomorphicInduction C.le
def BCx : Prop := ForAllComplexCyclicSteps fun k _ _ _ _ _ _ _ C => ArchBAtX C.le → CriticalStripHolomorphy k → AllAutomorphicInduction C.le → AllUnitaryCuspFormsHaveBaseChange C.le
def Up (𝒜 : Fld → Prop) : Prop := ∀ k K : Fld, k ≤ K → FiniteDimensional ℚ K → 𝒜 k → 𝒜 K
def TCx (k : Fld) : Prop := ∀ φ : k →+* ℂ, ¬ ComplexEmbedding.IsReal φ
def ForallCyclicOverClass (𝒜 : Fld → Prop) (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → Prop) : Prop :=
  Cyc fun k k' _ _ d s σ η C => 𝒜 k → P k k' d s σ η C
def ArthurClozelTotallyComplex (𝒜 : Fld → Prop) : Prop := ForallCyclicOverClass 𝒜 fun k k' _ _ d _ _ _ C => IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k') →
  AllAutomorphicInduction C.le ∧ AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C
def ArthurClozel₂ (𝒜 : Fld → Prop) : Prop := ForallCyclicOverClass 𝒜 fun _ _ _ _ _ _ _ _ C => AllAutomorphicInduction C.le ∧ AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C
def InfCharCompatibility (𝒜 : Fld → Prop) : Prop := ForallCyclicOverClass 𝒜 fun k k' _ _ _ _ _ _ C => ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le))) ∧ (IsWeakAutomorphicInduction C.le A' A →
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = φ), isobaricInfinitesimalCharacter A' φ')
end CyclicBaseChange.C
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev G (K : Type) [Field K] [NumberField K] (n : ℕ) := RankinSelbergTheory.G K n
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
structure Dat (k : Fld) [NumberField k] (n : ℕ) where
  S : Finset (AutomorphicTensorProduct.Pl k)
  t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n
  φ : CD S (n + 1)
  ω : Hecke k
  𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)
  x₀ : ℝ
  hn : 2 ≤ n
  ne : S.Nonempty
  uh : UH ω
  loc : ∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v
  fam : TotallyRealFunctoriality.WhittakerFamily ω 𝒲
  nice : NiceX t φ 𝒲 x₀
variable {k : Fld} [NumberField k] {n : ℕ}
def Dat.f (D : Dat k n) : AutomorphicTensorProduct.Pl k → ℤ := D.nice.choose_spec.choose
abbrev Dat.L (D : Dat k n) := ∀ u : AutomorphicTensorProduct.Pl k, RamifiedLocalData (D.t u) (lch D.ω u) (D.f u)
def GlobalWhittakerTensor {D : Dat k n} (L : D.L) (b : Bool) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (g : G k (n + 1)) : ℂ :=
  W g.1 * ξ g.2 * ∏ u ∈ D.S, (L u).w b (cp u g.2)
def InLevelAtPlaces {D : Dat k n} (L : D.L) (g : G k (n + 1)) : Prop := ∀ u ∈ D.S, cp u g.2 ∈ (L u).K'
def ForallConverseData (P : ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), D.L → Prop) : Prop :=
  In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n) (L : D.L), P k n D L
def LocalFamilyOfDatum : Prop := In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), LocFam (LocalWhittakerSpaces D.φ) ∧ ∀ v (hv : v ∉ D.S),
  (rho D.φ v).Good ∧ Generic (rho D.φ v) (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (rho D.φ v)) = (D.φ.D v).bind supp ∧
    IsLocalCentralCharacter (rho D.φ v) (lch D.ω v) ∧ (LocalWhittakerSpaces D.φ ⟨v, hv⟩ : Set _) = Wh (rho D.φ v) (ψv v)
def ClassE : Prop := In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), Concl (LocalWhittakerSpaces D.φ) →
  ∃ A : Isob k, rank A = n + 1 ∧ ∀ v ∉ D.S, isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
def WhittakerGaugeBounds₂ : Prop := ForallConverseData fun _ _ _ D L => ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ b, IsGaugeBounded true (GlobalWhittakerTensor L b W ξ) ∧ IsGaugeBounded false (dualWhittaker₃ (GlobalWhittakerTensor L b W ξ))
def Eul : Prop := ForallConverseData fun k _ n D L => ∃ C : ℂ, ∀ (μ : Measure (G k n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN →
  ∀ π : Cusp k (Fin n), π.Unitary → ∃ w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ, w ≠ 0 ∧ Fac false π w ∧ ∀ W ∈ D.𝒲, ∀ ξ, Pure (LocalWhittakerSpaces D.φ) ξ →
    ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerTensor L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerTensor L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ
def UV : Prop := ForallConverseData fun _ _ _ D L => ∃ C : ℂ, ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, InLevelAtPlaces L g →
  ser (GlobalWhittakerTensor L true W ξ) g = C * ser (dualWhittaker₃ (GlobalWhittakerTensor L false W ξ)) (iT g)
def Aut : Prop := ForallConverseData fun _ _ _ D _ => ∃ Ψ, AutFam (LocalWhittakerSpaces D.φ) Ψ
def GaugeImplication : Prop := LocalFamilyOfDatum → WhittakerGaugeBounds₂
def EulerProductImplication : Prop := SimpleTraceFormula.SimpleSupercuspidalProperties → LocalFamilyOfDatum → WhittakerGaugeBounds₂ → Unfolding₂ → Eul
def SeriesEqualityImplication : Prop := LocalFamilyOfDatum → WhittakerGaugeBounds₂ → UnitaryConverseTheorem.Cp.Conv → Unfolding₂ → MellinInversion → Spec → Eul → UV
def AutomorphyImplication : Prop := LocalFamilyOfDatum → WhittakerGaugeBounds₂ → UnitaryConverseTheorem.Cp.Conv → UV → Aut
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse

end
end
section
open NumberField Matrix Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.C.BlockParameterFamily
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.BlockParameterCone
open SymmetricPowerDeduction (RI)
section blocks
variable {m : ℕ} (β : SymplecticTransfer.Blocks m) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ)
def cB (i : Fin m) : ℂ := ((a (β.blk i)).2 : ℂ) + (tB β a i : ℂ) * Complex.I
variable {β a ε}
theorem re_cB_eq_snd (i : Fin m) : (cB β a i).re = (a (β.blk i)).2 := by simp [cB]
theorem im_cB_eq_tB (i : Fin m) : (cB β a i).im = tB β a i := by simp [cB]
theorem cB_eq_of_block_eq {i j : Fin m} (h : β.blk i = β.blk j) : cB β a i = cB β a j := by
  simp only [cB, tB_eq_of_blk_eq (a := a) h, h]
variable (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim)
include hc
theorem stdCharReal_eq_block (i : Fin m) :
    realInducingCharacter β a ε i = chR (eB β a ε i) (cB β a (st (kB β a) i) + off (kB β a) i) := by
  rw [cB_eq_of_block_eq (st_blk hc i)]
  obtain ⟨x, hx0⟩ : ∃ x, (a (β.blk i)).2 = x := ⟨_, rfl⟩
  by_cases h : ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < kB β a j
  · obtain ⟨j, h1, h2⟩ := h
    obtain ⟨⟨b, hb, e⟩, c, hx, hk⟩ := fst_and_exists_inr_of_kB_pos h2
    obtain rfl : b = i := Fin.ext ((next hc hb e).trans h1)
    have hF := not_fst hc hb e
    have hxi : (a (β.blk b)).1 = .inr c := e.symm ▸ hx
    have hst := st_snd h1 h2
    have hoff : off (kB β a) b = -((c.1 : ℕ) : ℂ) / 2 := by
      simp only [off]
      rw [if_neg (by rw [hst]; exact hb.ne), hst, hk]
    rw [hoff, eB_eq_of_inr_of_not_fst hxi hF]
    have hp : a (β.blk b) = (.inr c, x) := Prod.ext hxi hx0
    have hF' : ¬ ∃ b', b < b' ∧ β.blk b' = β.blk b := hF
    simp only [realInducingCharacter, cB, hp, tB]
    rw [if_neg hF']
    congr 1
    push_cast
    ring
  · have hst := st_fst hc h
    have hoff : off (kB β a) i = ((kB β a i : ℕ) : ℂ) / 2 := by
      simp only [off]; rw [if_pos hst]
    rw [hoff]
    rcases hx : (a (β.blk i)).1 with c | c
    · have hp : a (β.blk i) = (.inl c, x) := Prod.ext hx hx0
      have hk : kB β a i = 0 := by simp [kB, hx]
      simp only [realInducingCharacter, cB, hp, eB, tB, hk, hx]
      congr 1
      simp
    · have hp : a (β.blk i) = (.inr c, x) := Prod.ext hx hx0
      by_cases hF : Fst β i
      · rw [kB_eq_of_inr_of_fst hx hF, eB_eq_of_inr_of_fst hx hF]
        simp only [realInducingCharacter, cB, hp, tB]
        have hF' : ∃ b, i < b ∧ β.blk b = β.blk i := hF
        rw [if_pos hF']
      · obtain ⟨j, hj, e⟩ := other hc hx hF
        have hn := next hc hj e.symm
        have hFj : Fst β j := ⟨i, hj, e.symm⟩
        have hxj : (a (β.blk j)).1 = .inr c := by rw [e]; exact hx
        exact absurd ⟨j, hn.symm, by rw [kB_eq_of_inr_of_fst hxj hFj]; exact c.1.pos⟩ h
theorem sc_blk {i j : Fin m} (h1 : j.val + 1 = i.val) (h2 : 0 < kB β a j) : Fst β j ∧ β.blk i = β.blk j := by
  obtain ⟨⟨b, hb, e⟩, -⟩ := fst_and_exists_inr_of_kB_pos h2
  obtain rfl : b = i := Fin.ext ((next hc hb e).trans h1)
  exact ⟨⟨b, hb, e⟩, e⟩
theorem ex_first (i : Fin m) : ∃ j, β.blk j = β.blk i ∧ ¬ UnitaryWhittaker.GammaStripBound.sc (kB β a) j := by
  by_cases h : UnitaryWhittaker.GammaStripBound.sc (kB β a) i
  · obtain ⟨j, h1, h2⟩ := h
    obtain ⟨hF, e⟩ := sc_blk hc h1 h2
    refine ⟨j, e.symm, ?_⟩
    rintro ⟨j', h1', h2'⟩
    obtain ⟨-, e'⟩ := sc_blk hc h1' h2'
    exact not_fst hc (show j' < j from by show j'.val < j.val; omega) e' hF
  · exact ⟨i, rfl, h⟩
theorem inj_first {i j : Fin m} (hj : ¬ UnitaryWhittaker.GammaStripBound.sc (kB β a) j) (hl : i < j) (e : β.blk j = β.blk i) : False := by
  obtain ⟨c, hx⟩ := isInr hc hl e
  have hF : Fst β i := ⟨j, hl, e⟩
  exact hj ⟨i, (next hc hl e).symm, by rw [kB_eq_of_inr_of_fst hx hF]; exact c.1.pos⟩
theorem one (i : Fin m) (h : ¬ UnitaryWhittaker.GammaStripBound.sc (kB β a) i) :
    ((if h : 0 < kB β a i then (.inr (⟨kB β a i, h⟩, (cB β a i).im) : RI)
      else .inl (decide (Odd (eB β a ε i)), (cB β a i).im)), (cB β a i).re) = a (β.blk i) := by
  rw [re_cB_eq_snd, im_cB_eq_tB]
  obtain ⟨x, hx0⟩ : ∃ x, (a (β.blk i)).2 = x := ⟨_, rfl⟩
  rcases hx : (a (β.blk i)).1 with c | c
  · have hk : kB β a i = 0 := by simp [kB, hx]
    have he : eB β a ε i = c.1.toNat := by simp [eB, hx]
    have ht : tB β a i = c.2 := by simp [tB, hx]
    rw [dif_neg (by omega), he, ht]
    refine Prod.ext ?_ rfl
    rw [hx]
    obtain ⟨b, t⟩ := c
    cases b <;> simp
  · have hF : Fst β i := by
      by_contra hF
      obtain ⟨j, hj, e⟩ := other hc hx hF
      have hn := next hc hj e.symm
      have hFj : Fst β j := ⟨i, hj, e.symm⟩
      have hxj : (a (β.blk j)).1 = .inr c := by rw [e]; exact hx
      exact h ⟨j, hn.symm, by rw [kB_eq_of_inr_of_fst hxj hFj]; exact c.1.pos⟩
    have hk := kB_eq_of_inr_of_fst hx hF
    have ht : tB β a i = c.2 := by simp [tB, hx]
    have h0 : 0 < kB β a i := by rw [hk]; exact c.1.pos
    have hq : (⟨kB β a i, h0⟩ : ℕ+) = c.1 := Subtype.ext hk
    rw [dif_pos h0, hq, ht]
    exact Prod.ext (by rw [hx]) rfl
theorem blockRealParameter_eq_map : blockRealParameter (eB β a ε) (kB β a) (cB β a) = Finset.univ.val.map a := by
  unfold blockRealParameter
  rw [Multiset.map_congr rfl fun i hi => one (ε := ε) hc i (by simpa using hi)]
  have e1 : (Finset.univ.filter fun i => ¬ UnitaryWhittaker.GammaStripBound.sc (kB β a) i).val.map β.blk = Finset.univ.val := by
    rw [← Finset.image_val_of_injOn]
    · congr 1
      refine Finset.eq_univ_iff_forall.2 fun b => ?_
      obtain ⟨i, rfl⟩ := β.surj b
      obtain ⟨j, e, hj⟩ := ex_first hc i
      exact Finset.mem_image.2 ⟨j, by simpa using hj, e⟩
    · intro i hi j hj e
      have hi' : ¬ UnitaryWhittaker.GammaStripBound.sc (kB β a) i := by simpa using hi
      have hj' : ¬ UnitaryWhittaker.GammaStripBound.sc (kB β a) j := by simpa using hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with q | q
      · exact inj_first hc hj' q e.symm
      · exact inj_first hc hi' q e
  calc _ = ((Finset.univ.filter fun i => ¬ UnitaryWhittaker.GammaStripBound.sc (kB β a) i).val.map β.blk).map a := by
        rw [Multiset.map_map]; rfl
    _ = _ := by rw [e1]
end blocks
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem params' (hMS : RankinSelbergTheory.ArchimedeanComponentProperty) (ρ : Cusp K (Fin m)) (hm : 0 < m) (hu : ρ.Unitary) :
    ∃ (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ)
    (c : Par K m) (MR : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)) (MC : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)), IsDiscreteSeriesBlockData k ∧
    (∀ i, (∀ v, |((cn k c).1 v i).re| < 1 / 2) ∧ ∀ v, |(c.2 v i).re| < 1 / 2) ∧
    BlockParityCondition e k ∧ (∀ v, ρ.parR v = blockRealParameter (e v) (k v) (c.1 v)) ∧ (∀ v, ρ.parC v = prC (l v) (c.2 v)) ∧
    (∀ w, MR w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e w i) ((bp k c).1 w i)) ∧ IsGK (MR w) ∧ Maps (jR w) (MR w) ρ.1 ∧
      ∀ f ∈ MR w, ∀ i j : Fin m, 0 < k w i → j.val = i.val + 1 → Four i j (k w i) f) ∧
    ∀ w, MC w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l w i) ((bp k c).2 w i)) ∧ IsGK (MC w) ∧ Maps (jC w) (MC w) ρ.1 := by
  have hS := hMS K m ρ hm hu
  have hR : ∀ w, ∃ (β : SymplecticTransfer.Blocks m) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ), (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧
      (∀ i, |(a i).2| < 1 / 2) ∧ ρ.parR w = Finset.univ.val.map a ∧ Maps (jR w) (realStandardModule β a ε) ρ.1 := fun w => by
    have p := (LocalHarmonicAnalysis.parR_iff ρ w _).2 rfl
    obtain ⟨β, a, ε, h1, -, h3, h4⟩ := id p
    exact ⟨β, a, ε, h1, fun i => hS.1 w _ p _ (by rw [h3]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)), h3, h4⟩
  have hC : ∀ w, ∃ a : Fin m → ℤ × ℂ, (∀ i, |(a i).2.re| < 1 / 2) ∧ ρ.parC w = Finset.univ.val.map a ∧
      Maps (jC w) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) ρ.1 := fun w => by
    have p := (LocalHarmonicAnalysis.parC_jC_iff_eq ρ w _).2 rfl
    obtain ⟨a, -, h3, h4⟩ := id p
    exact ⟨a, fun i => hS.2 w _ p _ (by rw [h3]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)), h3, h4⟩
  choose β a ε h1 h0 hP hM using hR
  choose z hz hQ hMz using hC
  refine ⟨fun w => eB (β w) (a w) (ε w), fun w i => (z w i).1, fun w => kB (β w) (a w),
    (fun w i => cB (β w) (a w) i, fun w i => (z w i).2), fun w => realStandardModule (β w) (a w) (ε w),
    fun w => Submodule.span ℂ (principalSeriesKFinite fun i => chC (z w i).1 (z w i).2), fun w i h => exists_succ_kB_eq_zero (h1 w) h,
    fun i => ⟨fun v => ?_, fun v => hz v i⟩, fun v i j h hj => eB_add_kB_parity (h1 v) h hj,
    fun v => (hP v).trans (blockRealParameter_eq_map (h1 v)).symm, fun v => hQ v,
    fun w => ⟨?_, by show IsGK (realStandardModule _ _ _); rw [realStandardModule_eq_span]; exact Loc.isLieKModule_span_standard, hM w,
      fun f hf i j h hj => four_std (h1 w) hf h hj⟩,
    fun w => ⟨le_rfl, by show IsGK (Submodule.span ℂ _); rw [BadulescuRenardClassification.span_principalSeriesKFinite]; exact LocalHarmonicAnalysis.Lr.E.gk _, hMz w⟩⟩
  · show |(cB (β v) (a v) (st (kB (β v) (a v)) i)).re| < 1 / 2
    rw [re_cB_eq_snd]
    exact h0 v _
  · have : (fun i => chR (eB (β w) (a w) (ε w) i) ((bp (fun w => kB (β w) (a w)) (fun w i => cB (β w) (a w) i,
        fun w i => (z w i).2)).1 w i)) = realInducingCharacter (β w) (a w) (ε w) := funext fun i => (stdCharReal_eq_block (h1 w) i).symm
    rw [this]
    exact Submodule.span_mono fun f h => h.1
end CyclicBaseChange.C.BlockParameterFamily
end
end
section
open Complex Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.C
namespace ArchimedeanLFactorLemmas
open WeilDeligneTheory SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.Ex AutomorphicRepresentationsGL
def IsEntireNonzeroRight (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∃ B : ℝ, ∀ s : ℂ, B < s.re → f s ≠ 0
theorem IsEntireNonzeroRight.mul {f g : ℂ → ℂ} (a : IsEntireNonzeroRight f) (b : IsEntireNonzeroRight g) : IsEntireNonzeroRight fun s => f s * g s := by
  obtain ⟨d, B, h⟩ := a
  obtain ⟨d', B', h'⟩ := b
  exact ⟨d.mul d', max B B', fun s hs => mul_ne_zero (h s ((le_max_left _ _).trans_lt hs)) (h' s ((le_max_right _ _).trans_lt hs))⟩
theorem IsEntireNonzeroRight.one : IsEntireNonzeroRight fun _ => 1 := ⟨differentiable_const _, 0, fun _ _ => one_ne_zero⟩
theorem invLComplex_zero (ψ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC 0 ψ s = 1 := by simp [iLC]
theorem invLComplex_add (φ χ ψ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC (φ + χ) ψ s = iLC φ ψ s * iLC χ ψ s := by
  simp [iLC, Multiset.add_bind]
theorem invLComplex_swap (φ ψ : Multiset (ℤ × ℂ)) : iLC φ ψ = iLC ψ φ := by
  funext s
  unfold iLC
  rw [Multiset.bind_map_comm]
  simp only [add_comm]
theorem invLComplex_comm (φ ψ : Multiset (ℤ × ℂ)) : iLC φ ψ = iLC ψ φ := invLComplex_swap φ ψ
theorem invLComplex_add_right (φ ψ χ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC φ (ψ + χ) s = iLC φ ψ s * iLC φ χ s := by
  rw [invLComplex_comm, invLComplex_add, invLComplex_comm ψ, invLComplex_comm χ]
theorem invLComplex_singleton (x y : ℤ × ℂ) (s : ℂ) : iLC {x} {y} s = RankinSelbergTheory.iC (x.1 + y.1) (s + (x.2 + y.2)) := by simp [iLC]
theorem isEntireNonzeroRight_invLComplex_singleton (x : ℤ × ℂ) (ψ : Multiset (ℤ × ℂ)) : IsEntireNonzeroRight (iLC {x} ψ) := by
  induction ψ using Multiset.induction_on with
  | empty =>
    have : iLC {x} 0 = fun _ => 1 := by rw [invLComplex_comm]; exact funext (invLComplex_zero _)
    rw [this]; exact IsEntireNonzeroRight.one
  | cons y ψ ih' =>
    have e' : iLC {x} (y ::ₘ ψ) = fun s => iLC {x} {y} s * iLC {x} ψ s := funext fun s => by
      rw [invLComplex_comm, ← Multiset.singleton_add, invLComplex_add, invLComplex_comm {y}, invLComplex_comm ψ]
    rw [e']
    refine IsEntireNonzeroRight.mul ?_ ih'
    have g := UnitaryWhittaker.GammaStripBound.gd_iC_one_sub (x.1 + y.1)
    have : iLC {x} {y} = fun s => RankinSelbergTheory.iC (x.1 + y.1) (s + (x.2 + y.2)) := funext (invLComplex_singleton x y)
    rw [this]
    refine ⟨g.dA.comp (differentiable_id.add_const _), -(x.2 + y.2).re, fun s hs => g.nA _ ?_⟩
    simp only [Complex.add_re] at hs ⊢
    linarith
theorem isEntireNonzeroRight_invLComplex (φ ψ : Multiset (ℤ × ℂ)) : IsEntireNonzeroRight (iLC φ ψ) := by
  induction φ using Multiset.induction_on with
  | empty =>
    have : iLC 0 ψ = fun _ => 1 := funext (invLComplex_zero ψ)
    rw [this]; exact IsEntireNonzeroRight.one
  | cons x φ ih =>
    have e : iLC (x ::ₘ φ) ψ = fun s => iLC {x} ψ s * iLC φ ψ s := funext fun s => by
      rw [← Multiset.singleton_add, invLComplex_add]
    rw [e]
    exact IsEntireNonzeroRight.mul (isEntireNonzeroRight_invLComplex_singleton x ψ) ih
theorem invLComplex_map_neg (φ ψ : Multiset (ℤ × ℂ)) :
    iLC (φ.map fun x => (-x.1, x.2)) (ψ.map fun x => (-x.1, x.2)) = iLC φ ψ := by
  funext s
  have h : ∀ l : ℤ, RankinSelbergTheory.iC (-l) = RankinSelbergTheory.iC l := fun l => by
    funext t; simp [RankinSelbergTheory.iC]
  simp only [iLC, Multiset.bind_map, Multiset.map_map, Function.comp]
  congr 2
  funext x
  congr 1
  funext y
  rw [show -x.1 + -y.1 = -(x.1 + y.1) by ring, h]
theorem invLReal_zero (ψ : Multiset (RI × ℝ)) (s : ℂ) : iLR 0 ψ s = 1 :=
  (congrArg (fun x => ParameterLFactorInv (l := locR) x s) (zero_tensorParameter (l := locR) ψ)).trans (parameterLFactorInv_zero₂ (l := locR) s)
theorem invLReal_add (φ χ ψ : Multiset (RI × ℝ)) (s : ℂ) : iLR (φ + χ) ψ s = iLR φ ψ s * iLR χ ψ s := by
  simp only [iLR]
  exact (congrArg (fun x => ParameterLFactorInv x s) (add_tensorParameter (l := locR) φ χ ψ)).trans (parameterLFactorInv_add (l := locR) _ _ s)
theorem invLReal_comm (φ ψ : Multiset (RI × ℝ)) : iLR φ ψ = iLR ψ φ := by
  funext s
  exact congrArg (fun x => ParameterLFactorInv (l := locR) x s) (laws_real.tensorComm₂ φ ψ)
theorem invLReal_add_right (φ ψ χ : Multiset (RI × ℝ)) (s : ℂ) : iLR φ (ψ + χ) s = iLR φ ψ s * iLR φ χ s := by
  rw [invLReal_comm, invLReal_add, invLReal_comm ψ, invLReal_comm χ]
theorem invLReal_differentiable (φ ψ : Multiset (RI × ℝ)) : Differentiable ℂ (iLR φ ψ) := (laws_real.diff_L _).1
theorem invLReal_ne_zero (φ ψ : Multiset (RI × ℝ)) : iLR φ ψ ≠ 0 := fun h => by
  obtain ⟨s, hs⟩ := ((laws_real.diff_L (tenP (l := locR) φ ψ)).2 0).exists
  exact hs (congrFun h s)
def RealInverseLFactorProduct (φ : Multiset (RI × ℝ)) (s : ℂ) : ℂ := (φ.map fun a => RI.RealWeilLFactorInv a.1 (s + a.2)).prod
def RealParameterTensor (φ ψ : Multiset (RI × ℝ)) : Multiset (RI × ℝ) :=
  φ.bind fun a => ψ.bind fun b => (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)
theorem invLReal_eq_realParameterTensor (φ ψ : Multiset (RI × ℝ)) (s : ℂ) : iLR φ ψ s = RealInverseLFactorProduct (RealParameterTensor φ ψ) s := rfl
theorem LP_add (φ ψ : Multiset (RI × ℝ)) (s : ℂ) : RealInverseLFactorProduct (φ + ψ) s = RealInverseLFactorProduct φ s * RealInverseLFactorProduct ψ s := by simp [RealInverseLFactorProduct]
theorem lD (n : ℕ) (t x : ℝ) (s : ℂ) : RealInverseLFactorProduct ((RI.D n t).map fun c => (c, x)) s =
    (Gammaℂ (s + x + t * I + (n : ℂ) / 2))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := Complex.Gammaℝ_mul_Gammaℝ_add_one (s + x + t * I)
    simp [RI.D, RealInverseLFactorProduct, RI.RealWeilLFactorInv, ← this]
    exact mul_comm _ _
  · simp [RI.D, h, RealInverseLFactorProduct, RI.RealWeilLFactorInv]
theorem realParameterTensor_discreteSeries (n : ℕ) (t y : ℝ) (r : RI) (x : ℝ) :
    RealParameterTensor ((RI.D n t).map fun c => (c, y)) {(r, x)} = ((RI.D n t).bind (RI.realWeilTensorDecomposition · r)).map fun c => (c, y + x) := by
  simp [RealParameterTensor, Multiset.bind_map, Multiset.map_bind, Multiset.singleton_bind]
theorem sing (a : ℤ × ℂ) (b : RI × ℝ) (s : ℂ) : iLR (weilInductionComplexReal {a}) {b} s = iLC {a} (restrictRealParameterToComplex {b}) s := by
  obtain ⟨l, u⟩ := a
  obtain ⟨r, x⟩ := b
  have ei : weilInductionComplexReal {(l, u)} = (RI.D l.natAbs u.im).map fun c => (c, u.re) := by simp [weilInductionComplexReal]
  have hZ : ∀ t : ℝ, s + ((u.re + x : ℝ) : ℂ) + ((u.im + t : ℝ) : ℂ) * I = s + (u + (x + t * I)) := fun t => by
    push_cast
    linear_combination Complex.re_add_im u
  rw [invLReal_eq_realParameterTensor, ei, realParameterTensor_discreteSeries]
  rcases r with ⟨ε, t⟩ | ⟨k, t⟩
  · rw [realWeilD_tensor_character, lD, hZ]
    simp [iLC, restrictRealParameterToComplex, RankinSelbergTheory.iC]
  · rw [realWeilD_tensor_twoDim, Multiset.map_add, LP_add, lD, lD, hZ]
    have e2 : restrictRealParameterToComplex {((Sum.inr (k, t) : RI), x)} = {(((k : ℕ) : ℤ), (x : ℂ) + t * I), (-((k : ℕ) : ℤ), (x : ℂ) + t * I)} := by
      simp [restrictRealParameterToComplex]
    rw [e2]
    have e3 : (l.natAbs + (k : ℕ)) = (l + (k : ℕ)).natAbs ∧ ((l.natAbs : ℤ) - (k : ℕ)).natAbs = (l + -((k : ℕ) : ℤ)).natAbs ∨
        (l.natAbs + (k : ℕ)) = (l + -((k : ℕ) : ℤ)).natAbs ∧ ((l.natAbs : ℤ) - (k : ℕ)).natAbs = (l + (k : ℕ)).natAbs := by omega
    have e4 : iLC {(l, u)} {(((k : ℕ) : ℤ), (x : ℂ) + t * I), (-((k : ℕ) : ℤ), (x : ℂ) + t * I)} s =
        RankinSelbergTheory.iC (l + (k : ℕ)) (s + (u + (x + t * I))) * RankinSelbergTheory.iC (l + -((k : ℕ) : ℤ)) (s + (u + (x + t * I))) := by
      simp [iLC]
    rw [e4]
    simp only [RankinSelbergTheory.iC]
    rcases e3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, mul_comm]
theorem invLReal_weilInductionComplexReal (φ : Multiset (ℤ × ℂ)) (ψ : Multiset (RI × ℝ)) : iLR (weilInductionComplexReal φ) ψ = iLC φ (restrictRealParameterToComplex ψ) := by
  funext s
  have a1 : ∀ (x : ℤ × ℂ) (φ : Multiset (ℤ × ℂ)), weilInductionComplexReal (x ::ₘ φ) = weilInductionComplexReal {x} + weilInductionComplexReal φ := fun x φ => by
    simp [weilInductionComplexReal, Multiset.cons_bind]
  have a2 : ∀ (x : RI × ℝ) (ψ : Multiset (RI × ℝ)), restrictRealParameterToComplex (x ::ₘ ψ) = restrictRealParameterToComplex {x} + restrictRealParameterToComplex ψ := fun x ψ => by
    simp [restrictRealParameterToComplex, Multiset.cons_bind]
  have one : ∀ (x : ℤ × ℂ) ψ, iLR (weilInductionComplexReal {x}) ψ s = iLC {x} (restrictRealParameterToComplex ψ) s := fun x ψ => by
    induction ψ using Multiset.induction_on with
    | empty =>
      rw [invLReal_comm, invLReal_zero, invLComplex_comm]
      simp [restrictRealParameterToComplex, invLComplex_zero]
    | cons y ψ ih =>
      rw [← Multiset.singleton_add, invLReal_add_right, sing, ih, Multiset.singleton_add, a2, invLComplex_add_right]
  induction φ using Multiset.induction_on with
  | empty => simp [weilInductionComplexReal, invLReal_zero, invLComplex_zero]
  | cons x φ ih => rw [a1, invLReal_add, one, ih, ← Multiset.singleton_add, invLComplex_add]
theorem pq' : SmallParametersDetermined := by
  refine ⟨fun X Y h p q => AutomorphicRepresentationsGL.ArchimedeanBaseChange.characters_eq_of_exponents_eq_of_abs_re_lt_half (fun a ha => h a (Multiset.mem_add.2 (.inl ha)))
      (fun a ha => h a (Multiset.mem_add.2 (.inr ha))) p q,
    fun φ ψ => ⟨(isEntireNonzeroRight_invLComplex φ ψ).1, ?_, invLComplex_comm φ ψ, invLComplex_map_neg φ ψ, fun χ s => invLComplex_add φ χ ψ s⟩,
    fun φ ψ => ⟨invLReal_differentiable φ ψ, invLReal_ne_zero φ ψ, invLReal_comm φ ψ, fun χ s => invLReal_add φ χ ψ s⟩,
    fun φ ψ s => by rw [invLReal_weilInductionComplexReal]⟩
  intro h
  obtain ⟨-, B, hB⟩ := isEntireNonzeroRight_invLComplex φ ψ
  exact hB ((B + 1 : ℝ) : ℂ) (by simp) (congrFun h _)
end ArchimedeanLFactorLemmas
end CyclicBaseChange.C
end
end
section
open Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange.C
namespace ArchimedeanLFactorLemmas
open SymmetricPowerDeduction SymmetricPowerDeduction.Ex UnitaryWhittaker.GammaStripBound BaseChangeAndInduction
open ArchimedeanWhittakerTheory.R (st off)
variable {m n : ℕ}
def bk (e kk : Fin m → ℕ) (c : Fin m → ℂ) (i : Fin m) : RI × ℝ :=
  (if h : 0 < kk i then .inr (⟨kk i, h⟩, (c i).im) else .inl (decide (Odd (e i)), (c i).im), (c i).re)
theorem blk_eq (e kk : Fin m → ℕ) (c : Fin m → ℂ) :
    blockRealParameter e kk c = (Finset.univ.filter fun i => ¬ sc kk i).val.map (bk e kk c) := rfl
theorem bk_of_eq_zero {e kk : Fin m → ℕ} {c : Fin m → ℂ} {i : Fin m} (h : kk i = 0) :
    bk e kk c i = (.inl (decide (Odd (e i)), (c i).im), (c i).re) := by simp [bk, h]
theorem bk_eq_inr_of_pos {e kk : Fin m → ℕ} {c : Fin m → ℂ} {i : Fin m} (h : 0 < kk i) :
    bk e kk c i = (.inr (⟨kk i, h⟩, (c i).im), (c i).re) := by simp [bk, h]
def BlockPairInverseLFactor (e : Fin m → ℕ) (e' : Fin n → ℕ) (kk : Fin m → ℕ) (kk' : Fin n → ℕ) (c₁ : Fin m → ℂ) (c₂ : Fin n → ℂ)
    (s : ℂ) (i : Fin m) (j : Fin n) : ℂ :=
  if sc kk i ∨ sc kk' j then 1 else iLR {bk e kk c₁ i} {bk e' kk' c₂ j} s
theorem invLReal_singleton_singleton (r r' : RI) (x x' : ℝ) (s : ℂ) :
    iLR {(r, x)} {(r', x')} s = RealInverseLFactorProduct ((RI.realWeilTensorDecomposition r r').map fun c => (c, x + x')) s := by
  simp [invLReal_eq_realParameterTensor, RealParameterTensor, Multiset.singleton_bind]
theorem add_re_add_add_im_mul_I (a b : ℂ) : ((a.re + b.re : ℝ) : ℂ) + ((a.im + b.im : ℝ) : ℂ) * I = a + b := by
  push_cast
  linear_combination Complex.re_add_im a + Complex.re_add_im b
theorem zs (s a b : ℂ) : s + ((a.re + b.re : ℝ) : ℂ) + ((a.im + b.im : ℝ) : ℂ) * I = s + (a + b) := by
  rw [add_assoc, add_re_add_add_im_mul_I]
theorem p00 (e₁ e₂ : ℕ) (a b s : ℂ) :
    iLR {(.inl (decide (Odd e₁), a.im), a.re)} {(.inl (decide (Odd e₂), b.im), b.re)} s = RankinSelbergTheory.iR (e₁ + e₂) (s + (a + b)) := by
  have par : (xor (decide (Odd e₁)) (decide (Odd e₂))).toNat = (e₁ + e₂) % 2 := by
    rcases Nat.even_or_odd e₁ with h₁ | h₁ <;> rcases Nat.even_or_odd e₂ with h₂ | h₂ <;>
      simp [Nat.not_odd_iff_even.2, h₁, h₂, Nat.add_mod, Nat.even_iff.1, Nat.odd_iff.1]
  rw [invLReal_singleton_singleton]
  simp only [RI.realWeilTensorDecomposition, RealInverseLFactorProduct, Multiset.map_singleton, Multiset.prod_singleton, RI.RealWeilLFactorInv, RankinSelbergTheory.iR]
  rw [zs, par]
theorem p10 (k : ℕ) (h : 0 < k) (ε : Bool) (a b s : ℂ) :
    iLR {(.inr (⟨k, h⟩, a.im), a.re)} {(.inl (ε, b.im), b.re)} s = RankinSelbergTheory.iC k (s + (a + b)) := by
  rw [invLReal_singleton_singleton]
  simp only [RI.realWeilTensorDecomposition, RealInverseLFactorProduct, Multiset.map_singleton, Multiset.prod_singleton, RI.RealWeilLFactorInv, RankinSelbergTheory.iC]
  rw [zs]
  simp
theorem p01 (k : ℕ) (h : 0 < k) (ε : Bool) (a b s : ℂ) :
    iLR {(.inl (ε, a.im), a.re)} {(.inr (⟨k, h⟩, b.im), b.re)} s = RankinSelbergTheory.iC k (s + (a + b)) := by
  rw [invLReal_comm, p10, add_comm a]
theorem p11 (k k' : ℕ) (h : 0 < k) (h' : 0 < k') (a b s : ℂ) :
    iLR {(.inr (⟨k, h⟩, a.im), a.re)} {(.inr (⟨k', h'⟩, b.im), b.re)} s =
      RankinSelbergTheory.iC ((k : ℤ) + k') (s + (a + b)) * RankinSelbergTheory.iC ((k : ℤ) - k') (s + (a + b)) := by
  rw [invLReal_singleton_singleton]
  simp only [RI.realWeilTensorDecomposition, Multiset.map_add]
  rw [LP_add, lD, lD, zs]
  simp only [RankinSelbergTheory.iC, PNat.mk_coe]
  have : ((k : ℤ) + k').natAbs = k + k' := by omega
  rw [this]
def LocalFactorProductRelation (e : Fin m → ℕ) (e' : Fin n → ℕ) (kk : Fin m → ℕ) (kk' : Fin n → ℕ) (i : Fin m) (j : Fin n) : Prop :=
  ∃ (c : ℂ) (A₁ B₁ A₂ B₂ : ℂ → ℂ), c ≠ 0 ∧ Gd A₁ B₁ ∧ Gd A₂ B₂ ∧ (∀ (c₁ : Fin m → ℂ) (c₂ : Fin n → ℂ),
    MeromorphicEq (fun s => BlockPairGammaFactor e e' kk kk' c₁ c₂ s i j) fun s => c * (A₁ (s + (c₁ (st kk i) + c₂ (st kk' j))) / B₁ (s + (c₁ (st kk i) + c₂ (st kk' j)))) *
      (A₂ (s + (c₁ (st kk i) + c₂ (st kk' j))) / B₂ (s + (c₁ (st kk i) + c₂ (st kk' j))))) ∧
    ∀ (c₁ : Fin m → ℂ) (c₂ : Fin n → ℂ) (s : ℂ), A₁ (s + (c₁ (st kk i) + c₂ (st kk' j))) * A₂ (s + (c₁ (st kk i) + c₂ (st kk' j))) =
      BlockPairInverseLFactor e e' kk kk' c₁ c₂ s i j
section
variable {e : Fin m → ℕ} {e' : Fin n → ℕ} {kk : Fin m → ℕ} {kk' : Fin n → ℕ} {i : Fin m} {j : Fin n}
theorem Lc_one (h : ∀ c₁ c₂ s, BlockPairGammaFactor e e' kk kk' c₁ c₂ s i j = 1) (h' : sc kk i ∨ sc kk' j) : LocalFactorProductRelation e e' kk kk' i j :=
  ⟨1, _, _, _, _, one_ne_zero, dualGammaFactorBounds_one, dualGammaFactorBounds_one, fun c₁ c₂ => MeromorphicEq.of_eq fun s => by simp [h], fun c₁ c₂ s => by simp [BlockPairInverseLFactor, h']⟩
theorem Lc_C {l : ℤ} {c : ℂ} (c0 : c ≠ 0) (h : ∀ c₁ c₂, MeromorphicEq (fun s => BlockPairGammaFactor e e' kk kk' c₁ c₂ s i j)
    fun s => c * TotallyRealFunctoriality.Rx.ComplexGammaRatio ((l.natAbs : ℂ) / 2) (c₁ (st kk i) + c₂ (st kk' j)) s)
    (h' : ∀ c₁ c₂ s, RankinSelbergTheory.iC l (s + (c₁ (st kk i) + c₂ (st kk' j))) = BlockPairInverseLFactor e e' kk kk' c₁ c₂ s i j) : LocalFactorProductRelation e e' kk kk' i j :=
  ⟨c, RankinSelbergTheory.iC l, fun t => RankinSelbergTheory.iC l (1 - t), fun _ => 1, fun _ => 1, c0, gd_iC_one_sub l, dualGammaFactorBounds_one, fun c₁ c₂ =>
    (h c₁ c₂).trans (MeromorphicEq.of_eq fun s => by rw [Kc_half_natAbs_eq_iC_div_iC_one_sub]; simp), fun c₁ c₂ s => by rw [mul_one, h']⟩
theorem localFactorProductRelation_zero_zero (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (z₁ : kk i = 0) (z₂ : kk' j = 0) : LocalFactorProductRelation e e' kk kk' i j := by
  refine ⟨I ^ ((e i + e' j) % 2), RankinSelbergTheory.iR (e i + e' j), fun t => RankinSelbergTheory.iR (e i + e' j) (1 - t), fun _ => 1, fun _ => 1,
    pow_ne_zero _ I_ne_zero, gd_iR_one_sub _, dualGammaFactorBounds_one, fun c₁ c₂ => MeromorphicEq.of_eq fun s => ?_, fun c₁ c₂ s => ?_⟩
  · rw [BlockPairGammaFactor, Gp_eq_self_of_eq_zero _ s₁ z₁, Gp_eq_self_of_eq_zero _ s₂ z₂, Fr, k0, bq_eq_add_half_of_not_sc _ s₁, bq_eq_add_half_of_not_sc _ s₂, blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, z₁, z₂]
    simp
  · rw [BlockPairInverseLFactor, if_neg (by tauto), blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, bk_of_eq_zero z₁, bk_of_eq_zero z₂, p00, mul_one]
theorem localFactorProductRelation_pos_zero (hk : HasDisjointPairBlocksAt kk) (par : ∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0)
    (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (p₁ : 0 < kk i) (z₂ : kk' j = 0) : LocalFactorProductRelation e e' kk kk' i j := by
  obtain ⟨c, c0, h⟩ := c1 (kk i) (e i + e' j) (e (nx i) + e' j) (by have := par i (nx i) p₁ (nextIndex_val hk p₁); omega)
  refine Lc_C (l := kk i) c0 (fun c₁ c₂ => ?_) fun c₁ c₂ s => ?_
  · refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h (c₁ i + c₂ j)).trans (MeromorphicEq.of_eq fun s => ?_))
    · rw [BlockPairGammaFactor, Gp_eq_mul_nx_of_pos _ s₁ p₁, Gp_eq_self_of_eq_zero _ s₂ z₂, Gp_eq_self_of_eq_zero _ s₂ z₂, Fr, Fr, bq_eq_add_half_of_not_sc _ s₁, bq_nx_eq_sub_half _ hk p₁, bq_eq_add_half_of_not_sc _ s₂, z₂]
      congr 2 <;> push_cast <;> ring
    · rw [blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂]; simp
  · rw [BlockPairInverseLFactor, if_neg (by tauto), blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, bk_eq_inr_of_pos p₁, bk_of_eq_zero z₂, p10]
theorem localFactorProductRelation_zero_pos (hk : HasDisjointPairBlocksAt kk') (par : ∀ i j : Fin n, 0 < kk' i → j.val = i.val + 1 → (e' i + e' j + kk' i + 1) % 2 = 0)
    (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (z₁ : kk i = 0) (p₂ : 0 < kk' j) : LocalFactorProductRelation e e' kk kk' i j := by
  obtain ⟨c, c0, h⟩ := c1 (kk' j) (e i + e' j) (e i + e' (nx j)) (by have := par j (nx j) p₂ (nextIndex_val hk p₂); omega)
  refine Lc_C (l := kk' j) c0 (fun c₁ c₂ => ?_) fun c₁ c₂ s => ?_
  · refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h (c₁ i + c₂ j)).trans (MeromorphicEq.of_eq fun s => ?_))
    · rw [BlockPairGammaFactor, Gp_eq_self_of_eq_zero _ s₁ z₁, Gp_eq_mul_nx_of_pos _ s₂ p₂, Fr, Fr, bq_eq_add_half_of_not_sc _ s₁, bq_eq_add_half_of_not_sc _ s₂, bq_nx_eq_sub_half _ hk p₂, z₁]
      congr 2 <;> push_cast <;> ring
    · rw [blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂]; simp
  · rw [BlockPairInverseLFactor, if_neg (by tauto), blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, bk_of_eq_zero z₁, bk_eq_inr_of_pos p₂, p01]
theorem localFactorProductRelation_pos_pos (hk : HasDisjointPairBlocksAt kk) (hk' : HasDisjointPairBlocksAt kk') (par : ∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0)
    (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (p₁ : 0 < kk i) (p₂ : 0 < kk' j) : LocalFactorProductRelation e e' kk kk' i j := by
  have q := par i (nx i) p₁ (nextIndex_val hk p₁)
  obtain ⟨c, c0, h⟩ := c2 (kk i) (kk' j) (e i + e' j) (e i + e' (nx j)) (e (nx i) + e' j) (e (nx i) + e' (nx j)) (by omega) (by omega)
  refine ⟨c, RankinSelbergTheory.iC ((kk i : ℤ) + kk' j), fun t => RankinSelbergTheory.iC ((kk i : ℤ) + kk' j) (1 - t), RankinSelbergTheory.iC ((kk i : ℤ) - kk' j),
    fun t => RankinSelbergTheory.iC ((kk i : ℤ) - kk' j) (1 - t), c0, gd_iC_one_sub _, gd_iC_one_sub _, fun c₁ c₂ => ?_, fun c₁ c₂ s => ?_⟩
  · refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h (c₁ i + c₂ j)).trans (MeromorphicEq.of_eq fun s => ?_))
    · rw [BlockPairGammaFactor, Gp_eq_mul_nx_of_pos _ s₁ p₁, Gp_eq_mul_nx_of_pos _ s₂ p₂, Gp_eq_mul_nx_of_pos _ s₂ p₂, Fr, Fr, Fr, Fr, bq_eq_add_half_of_not_sc _ s₁, bq_eq_add_half_of_not_sc _ s₂, bq_nx_eq_sub_half _ hk p₁, bq_nx_eq_sub_half _ hk' p₂]
      rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun a b c d => by ring]
      congr 3 <;> ring
    · rw [blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, Kc_half_natAbs_eq_iC_div_iC_one_sub, Kc_half_natAbs_eq_iC_div_iC_one_sub, mul_assoc]
  · rw [BlockPairInverseLFactor, if_neg (by tauto), blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, bk_eq_inr_of_pos p₁, bk_eq_inr_of_pos p₂, p11]
theorem loc (hk : HasDisjointPairBlocksAt kk) (hk' : HasDisjointPairBlocksAt kk') (par : ∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0)
    (par' : ∀ i j : Fin n, 0 < kk' i → j.val = i.val + 1 → (e' i + e' j + kk' i + 1) % 2 = 0) (i : Fin m) (j : Fin n) :
    LocalFactorProductRelation e e' kk kk' i j := by
  by_cases s₁ : sc kk i
  · exact Lc_one (fun c₁ c₂ s => Gp_eq_one_of_sc _ s₁) (.inl s₁)
  by_cases s₂ : sc kk' j
  · refine Lc_one (fun c₁ c₂ s => ?_) (.inr s₂)
    rw [BlockPairGammaFactor]
    simp only [Gp_eq_one_of_sc _ s₂]
    simp [PairBlockProduct]
  rcases Nat.eq_zero_or_pos (kk i) with z₁ | p₁ <;> rcases Nat.eq_zero_or_pos (kk' j) with z₂ | p₂
  · exact localFactorProductRelation_zero_zero s₁ s₂ z₁ z₂
  · exact localFactorProductRelation_zero_pos hk' par' s₁ s₂ z₁ p₂
  · exact localFactorProductRelation_pos_zero hk par s₁ s₂ p₁ z₂
  · exact localFactorProductRelation_pos_pos hk hk' par s₁ s₂ p₁ p₂
end
theorem invLReal_finset_map {ι : Type} (t : Finset ι) (f : ι → RI × ℝ) (ψ : Multiset (RI × ℝ)) (s : ℂ) :
    iLR (t.val.map f) ψ s = ∏ i ∈ t, iLR {f i} ψ s := by
  have : ∀ M : Multiset ι, iLR (M.map f) ψ s = (M.map fun i => iLR {f i} ψ s).prod := fun M => by
    induction M using Multiset.induction_on with
    | empty => simp [invLReal_zero]
    | cons a M ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, ← ih, ← Multiset.singleton_add, invLReal_add]
  exact this _
theorem invLReal_blockRealParameter (e : Fin m → ℕ) (e' : Fin n → ℕ) (kk : Fin m → ℕ) (kk' : Fin n → ℕ) (c₁ : Fin m → ℂ) (c₂ : Fin n → ℂ) (s : ℂ) :
    iLR (blockRealParameter e kk c₁) (blockRealParameter e' kk' c₂) s = ∏ i, ∏ j, BlockPairInverseLFactor e e' kk kk' c₁ c₂ s i j := by
  rw [blk_eq, blk_eq, invLReal_finset_map, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [invLReal_comm, invLReal_finset_map, Finset.prod_filter]
  by_cases h : sc kk i
  · simp [h, BlockPairInverseLFactor]
  · simp only [h, not_false_eq_true, if_true, BlockPairInverseLFactor, false_or]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h' : sc kk' j
    · simp [h']
    · simp only [h', not_false_eq_true, if_true, if_false]
      rw [invLReal_comm]
theorem invLComplex_prC_eq_prod (l : Fin m → ℤ) (z : Fin m → ℂ) (l' : Fin n → ℤ) (z' : Fin n → ℂ) (s : ℂ) :
    iLC (prC l z) (prC l' z') s = ∏ i, ∏ j, RankinSelbergTheory.iC (l i + l' j) (s + (z i + z' j)) := by
  simp only [iLC, prC, Multiset.bind_map, Multiset.map_map, Multiset.prod_bind, Function.comp]
  rfl
theorem ord_c {f g : ℂ → ℂ} {c : ℂ} (c0 : c ≠ 0) (hf : Differentiable ℂ f) (h : ∀ s, f s = c * g s) (s : ℂ) :
    analyticOrderAt f s = analyticOrderAt g s := by
  have hg : Differentiable ℂ g := by
    have : g = fun s => c⁻¹ * f s := funext fun s => by rw [h, inv_mul_cancel_left₀ c0]
    rw [this]; exact hf.const_mul _
  have e : f = (fun _ => c) * g := funext h
  rw [e, analyticOrderAt_mul analyticAt_const (hg.analyticAt s),
    (AnalyticAt.analyticOrderAt_eq_zero analyticAt_const).2 c0, zero_add]
end ArchimedeanLFactorLemmas
end CyclicBaseChange.C
end
end
section
open NumberField Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker UnitaryWhittaker.GammaStripBound BaseChangeAndInduction
theorem pQ : SmallParametersDetermined := ArchimedeanLFactorLemmas.pq'
theorem archLFactorsWithZeros_holds : ArchLFactorsWithZeros := by
  intro K _ _ m n e l k e' l' k' hB hB' par par'
  have LC := fun (w : RP K) (i : Fin m) (j : Fin n) => ArchimedeanLFactorLemmas.loc (e := e w) (e' := e' w) (kk := k w) (kk' := k' w) (hB w) (hB' w) (par w) (par' w) i j
  unfold ArchimedeanLFactorLemmas.LocalFactorProductRelation at LC
  choose cR A₁ B₁ A₂ B₂ c0 g₁ g₂ hE hP using LC
  let Q : ℂ → ArchimedeanWhittakerTheory.Par K m × ArchimedeanWhittakerTheory.Par K n → Prop := fun s p => Str 0 ⊤ s (cn k p.1) (cn k' p.2)
  let Q' : ℂ → ArchimedeanWhittakerTheory.Par K m × ArchimedeanWhittakerTheory.Par K n → Prop := fun s p => Str ⊥ 1 s (cn k p.1) (cn k' p.2)
  have q1 : ∀ w i j s p, Q s p → 0 < (s + xR (st (k w) i) (st (k' w) j) w p).re := fun w i j s p h => by
    have := ((h i j).1 w).1
    have e1 : (0 : ℝ) < (s + (cn k p.1).1 w i + (cn k' p.2).1 w j).re := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have q2 : ∀ w i j s p, Q' s p → (s + xR (st (k w) i) (st (k' w) j) w p).re < 1 := fun w i j s p h => by
    have := ((h i j).1 w).2
    have e1 : (s + (cn k p.1).1 w i + (cn k' p.2).1 w j).re < (1 : ℝ) := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have q3 : ∀ w i j s p, Q s p → 0 < (s + xC i j w p).re := fun w i j s p h => by
    have := ((h i j).2 w).1
    have e1 : (0 : ℝ) < (s + (cn k p.1).2 w i + (cn k' p.2).2 w j).re := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have q4 : ∀ w i j s p, Q' s p → (s + xC i j w p).re < 1 := fun w i j s p h => by
    have := ((h i j).2 w).2
    have e1 : (s + (cn k p.1).2 w i + (cn k' p.2).2 w j).re < (1 : ℝ) := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have hr := fun w i j => ((VerticalStripFactorBounds.const Q Q' (c0 w i j)).mul
    (VerticalStripFactorBounds.shift (g₁ w i j) (differentiable_xR (st (k w) i) (st (k' w) j) w) (norm_xR_le_two_mul _ _ w) (q1 w i j) (q2 w i j))).mul
    (VerticalStripFactorBounds.shift (g₂ w i j) (differentiable_xR (st (k w) i) (st (k' w) j) w) (norm_xR_le_two_mul _ _ w) (q1 w i j) (q2 w i j))
  have hc := fun (w : CP K) (i : Fin m) (j : Fin n) => (VerticalStripFactorBounds.const Q Q' (c := Complex.I ^ (l w i + l' w j).natAbs) (pow_ne_zero _ Complex.I_ne_zero)).mul
    (VerticalStripFactorBounds.shift (gd_iC_one_sub (l w i + l' w j)) (differentiable_xC i j w) (norm_xC_le_two_mul i j w) (q3 w i j) (q4 w i j))
  have hR := VerticalStripFactorBounds.prod Finset.univ fun w _ => VerticalStripFactorBounds.prod Finset.univ fun i _ => VerticalStripFactorBounds.prod Finset.univ fun j _ => hr w i j
  have hC := VerticalStripFactorBounds.prod Finset.univ fun w _ => VerticalStripFactorBounds.prod Finset.univ fun i _ => VerticalStripFactorBounds.prod Finset.univ fun j _ => hc w i j
  obtain ⟨L, L', T, hT, hO⟩ : ∃ L L', VerticalStripFactorBounds Q Q' L L' ∧ (∀ p : ArchimedeanWhittakerTheory.Par K m × ArchimedeanWhittakerTheory.Par K n,
      MeromorphicEq (fun s => L s p / L' s p) (TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2))) ∧ ∀ p : ArchimedeanWhittakerTheory.Par K m × ArchimedeanWhittakerTheory.Par K n, ∃ c : ℂ, c ≠ 0 ∧ ∀ s, L s p =
        c * invArchLFactorOfParameters (fun w => blockRealParameter (e w) (k w) (p.1.1 w)) (fun w => blockRealParameter (e' w) (k' w) (p.2.1 w))
          (fun w => prC (l w) (p.1.2 w)) (fun w => prC (l' w) (p.2.2 w)) s := by
    refine ⟨_, _, hR.mul hC, fun p => ?_, fun p => ⟨(∏ w, ∏ i, ∏ j, cR w i j) * ∏ w, ∏ i, ∏ j, Complex.I ^ (l w i + l' w j).natAbs,
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => c0 w i j)
        (Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
          pow_ne_zero _ Complex.I_ne_zero), fun s => ?_⟩⟩
    · have F : ∀ s, TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2) s =
          (∏ w, ∏ i, ∏ j, BlockPairGammaFactor (e w) (e' w) (k w) (k' w) (p.1.1 w) (p.2.1 w) s i j) *
          ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (p.1.2 w i + p.2.2 w j) s := fun s => by
        unfold TateGammaProduct
        congr 1
        exact Finset.prod_congr rfl fun w _ => prod_prod_eq_prod_prod_pairBlocks (hB w) (hB' w) (Fr (e w) (e' w) (k w) (k' w) (p.1.1 w) (p.2.1 w) s)
      have ER : ∀ w i j, MeromorphicEq (fun s => (cR w i j * A₁ w i j (s + xR (st (k w) i) (st (k' w) j) w p) * A₂ w i j (s + xR (st (k w) i) (st (k' w) j) w p)) /
          (1 * B₁ w i j (s + xR (st (k w) i) (st (k' w) j) w p) * B₂ w i j (s + xR (st (k w) i) (st (k' w) j) w p)))
          fun s => BlockPairGammaFactor (e w) (e' w) (k w) (k' w) (p.1.1 w) (p.2.1 w) s i j := fun w i j =>
        (MeromorphicEq.of_eq fun s => by simp only [xR]; ring).trans (hE w i j (p.1.1 w) (p.2.1 w)).symm
      have EC : ∀ w i j, MeromorphicEq (fun s => (Complex.I ^ (l w i + l' w j).natAbs * RankinSelbergTheory.iC (l w i + l' w j) (s + xC i j w p)) /
          (1 * RankinSelbergTheory.iC (l w i + l' w j) (1 - (s + xC i j w p))))
          fun s => gC (l w i + l' w j) (p.1.2 w i + p.2.2 w j) s := fun w i j => MeromorphicEq.of_eq fun s => by
        simp only [gC, xC]
        rw [sub_add_eq_sub_sub, one_mul]
      have M := MeromorphicEq.mul (MeromorphicEq.prod Finset.univ fun w _ => MeromorphicEq.prod Finset.univ fun i _ => MeromorphicEq.prod Finset.univ fun j _ => ER w i j)
        (MeromorphicEq.prod Finset.univ fun w _ => MeromorphicEq.prod Finset.univ fun i _ => MeromorphicEq.prod Finset.univ fun j _ => EC w i j)
      refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) (M.trans (MeromorphicEq.of_eq fun s => (F s).symm))
      exact (mul_div_mul_comm _ _ _ _).trans (by simp only [Finset.prod_div_distrib])
    · have RR : ∀ w, ∏ i, ∏ j, (cR w i j * A₁ w i j (s + xR (st (k w) i) (st (k' w) j) w p) * A₂ w i j (s + xR (st (k w) i) (st (k' w) j) w p)) =
          (∏ i, ∏ j, cR w i j) * iLR (blockRealParameter (e w) (k w) (p.1.1 w)) (blockRealParameter (e' w) (k' w) (p.2.1 w)) s := fun w => by
        rw [ArchimedeanLFactorLemmas.invLReal_blockRealParameter]
        have : ∀ i j, cR w i j * A₁ w i j (s + xR (st (k w) i) (st (k' w) j) w p) * A₂ w i j (s + xR (st (k w) i) (st (k' w) j) w p) =
            cR w i j * ArchimedeanLFactorLemmas.BlockPairInverseLFactor (e w) (e' w) (k w) (k' w) (p.1.1 w) (p.2.1 w) s i j := fun i j => by
          rw [mul_assoc, ← hP w i j (p.1.1 w) (p.2.1 w) s]
          rfl
        simp only [this, Finset.prod_mul_distrib]
      have CC : ∀ w, ∏ i, ∏ j, (Complex.I ^ (l w i + l' w j).natAbs * RankinSelbergTheory.iC (l w i + l' w j) (s + xC i j w p)) =
          (∏ i, ∏ j, Complex.I ^ (l w i + l' w j).natAbs) * iLC (prC (l w) (p.1.2 w)) (prC (l' w) (p.2.2 w)) s := fun w => by
        rw [ArchimedeanLFactorLemmas.invLComplex_prC_eq_prod]
        simp only [xC, Finset.prod_mul_distrib]
      simp only [invArchLFactorOfParameters, RR, CC]
      simp only [Finset.prod_mul_distrib]
      ring
  refine ⟨L, L', fun s => ⟨T.d1 s, T.d2 s⟩, fun R => ?_, fun p => ⟨T.e1 p, T.e2 p, fun s h => T.n1 s p h, fun s h => T.n2 s p h,
    hT p, fun s h => T.nI s p h, fun a b => ?_, fun σ => ?_, fun s => ?_⟩⟩
  · obtain ⟨C, _, h⟩ := T.up R
    exact ⟨C, h⟩
  · obtain ⟨C, _, h⟩ := T.lo p a b
    exact ⟨C, h⟩
  · obtain ⟨C, N, _, h⟩ := T.po p σ
    exact ⟨C, N, h⟩
  · obtain ⟨c, c₀, h⟩ := hO p
    exact ArchimedeanLFactorLemmas.ord_c c₀ (T.e1 p) h s
end CyclicBaseChange.C
end
end
