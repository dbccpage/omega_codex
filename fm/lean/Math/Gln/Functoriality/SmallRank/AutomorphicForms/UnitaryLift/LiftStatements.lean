import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.CocharacterExponents
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.ReducedHypotheses02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FlagCoordinates
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LPolynomialDegree
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.ExponentBound
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
def IsJacquetModuleEigenvalue {H : Type} [Group H] (ρ : Rp H) (U : Subgroup H) (t : H) (lam : ℂ) : Prop :=
  let VU := Submodule.span ℂ {x | ∃ u ∈ U, ∃ y, x = ρ.π u y - y}
  ∃ y, y ∉ VU ∧ ρ.π t y - lam • y ∈ VU
def HasJacquetExponentsBoundedBy {K : Type} [Field K] [NumberField K] {w : Pl K} {N : ℕ} (ρ : Rp (GLv (Fin N) w)) (θ : ℝ) : Prop :=
  ∀ (μ : Fin N → ℤ) lam, Antitone μ → IsJacquetModuleEigenvalue ρ (unipotentRadicalGL μ _) (tμ N w μ) lam →
    ‖lam‖ ≤ δnh w μ * qv w ^ (θ * ∑ a, |(μ a : ℝ)|)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def apL (n : ℕ) (a : ℤ) (k : ℕ) (i : Fin (2 * n + 1)) : ℂ := (a : ℂ) + (k : ℂ) * (i : ℕ)
structure IsLift (𝒲 : WMs E n) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ) (τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * n + 1))) : Prop where
  unit : τ.Unitary
  conjSelfDual₂ : τ.cj (IsCMField.complexConj E).toRingEquiv = τ.dual
  inf : ∀ w : AutomorphicRepresentationsGL.CP E, τ.inf w.1.embedding = AutomorphicRepresentationsGL.ms (apL n (a w) (k w)) ∧
    τ.inf (ComplexEmbedding.conjugate w.1.embedding) = AutomorphicRepresentationsGL.ms (-apL n (a w) (k w))
  split : ∀ v, Split v → ∀ w : Ov v, IsIsomorphicViaPlace w (𝒲 v) (τ.loc w.1)
  unr : ∀ᶠ v in cofinite, ¬ Split v → ∀ z, AutomorphicRepresentationsGL.Sp.SubFn (unramifiedPrincipalSeriesInert v z) (𝒲 v) → AutomorphicRepresentationsGL.HeckeM (τ.loc (chosenPlaceAbove₂ v).1) (uEig z)
  exp : ∀ v, ¬ Split v → ∀ θ, 0 ≤ θ → HasJacquetExponentsBoundedBy (τ.loc (chosenPlaceAbove₂ v).1) θ → OddUnitaryExponentBound (𝒲 v) θ
def ULift : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k0 : ℕ, ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E →
  ∀ (κ : ℝ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ), (∀ w, k0 ≤ k w) →
  (∀ w, UnitaryWhittaker.InfChar (σ0.re w) fun i => apL n (a w) (k w) (ixE n i)) →
  ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ τ, IsLift 𝒲 a k τ
def StandardAdditiveCharacterExists : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k], ∃ ψ : UnramifiedTraceCharacter k, (∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w) ∧
  ∀ (n : ℕ) w, ∃ c : ℂ, c ≠ 0 ∧ ψ.re (n := n) w = UnitaryWhittaker.unitaryGenericCharacter n c c
def UnramifiedCMComparison : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k], (AutomorphicTensorProduct.IsUnramifiedCMField k → Unr k) ∧ ∀ w : Pl k, AutomorphicTensorProduct.cv w = cP w
def FamBd {K : Type} [Field K] [NumberField K] {w : Pl K} {N : ℕ} (ρ : Rp (GLv (Fin N) w)) (θ : ℝ) : Prop :=
  ∃ (𝔣 : Fam N w) (s : Fin 𝔣.β.r → ℝ), Antitone s ∧ (∀ i, |s i| ≤ θ) ∧ ∑ a, s (𝔣.β.blk a) = 0 ∧
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicComparison.invariantSubrepresentation (AutomorphicComparison.ParabolicInducedSpace 𝔣.β (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) fun i => s i) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _))
def UnitaryCuspFamilyBoundExists : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (N : ℕ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (w : Pl k), 0 < N → π.Unitary →
  ∃ θ < (1 / 2 : ℝ), 0 ≤ θ ∧ FamBd (π.loc w) θ
def ExponentBoundOfFamilyBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : Pl K) (N : ℕ) (ρ : Rp (GLv (Fin N) w)) θ,
  0 < N → FamBd ρ θ → HasJacquetExponentsBoundedBy ρ θ
def SplitPlaceExponentBound : Prop := ForAllCMPlaces fun _ _ _ _ n v ψ => Split v → ∀ (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ))
  (ρ : ∀ w : Ov v, Rp (GLv (Fin (2 * n + 1)) w.1)) θ, (∀ w, IsIsomorphicViaPlace w 𝒲 (ρ w) ∧ HasJacquetExponentsBoundedBy (ρ w) θ) → OddUnitaryExponentBound 𝒲 θ
def IsRankinSelbergLocalFactor {K : Type} [Field K] [NumberField K] {w : Pl K} {N : ℕ} (ρ : Rp (GLv (Fin N) w)) (ψ : AddChar (Fv K w) Circle)
    {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt w ι) (l : LF) : Prop :=
  AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) ψ l.P l.Pd fun s => l.c * (qv w : ℂ) ^ (-(l.k * s))
def RankinSelbergLocalFactorProperties : Prop := ∀ (x : WeilDeligneTheory.Pt) (N : ℕ) (ρ : Rp (GLv (Fin N) x.v)) ψ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (δ : SqInt x.v ι) θ, 0 < N → WeilDeligneTheory.GoodPsi x ψ → ρ.Good → AutomorphicRepresentationsGL.Generic ρ ψ → θ < 1 / 2 → FamBd ρ θ →
  ∃ l, IsRankinSelbergLocalFactor ρ ψ δ l ∧ (∀ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) ψ P Pd ε → P = l.P ∧ Pd = l.Pd ∧
      ε = fun s : ℂ => l.c * (qv x.v : ℂ) ^ (-(l.k * s))) ∧ l.c ≠ 0 ∧
    ∀ Q ∈ ({l.P, l.Pd} : Set _), Q.eval 0 = 1 ∧ Q.natDegree ≤ N * Fintype.card ι ∧
      ∀ y, Q.eval y = 0 → qv x.v ^ (-1 / 2 : ℝ) ≤ ‖y‖
def LOf {κ : ℝ} {ψ : UnramifiedTraceCharacter E} (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ)
    (τ : Rep E n → AutomorphicRepresentationsGL.Cusp E (Fin (2 * n + 1))) (ℒ : LT E n) : Prop := ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z →
  IsLift 𝒲 a k (τ σ) ∧ ∀ w β i δ, IsRankinSelbergLocalFactor ((τ σ).loc w) (ψ.loc w) δ (ℒ σ w β i δ)
def AllL (Q : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter k), BorelRadicalQuotientMeasure k n → Sigma0 ψ n κ →
    LT k n → Prop) : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter k) (m : BorelRadicalQuotientMeasure k n)
  (σ0 : Sigma0 ψ n κ) a st τ (ℒ : LT k n), 1 ≤ n → Unr k → (∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w) → LOf m σ0 a st τ ℒ → Q k n κ ψ m σ0 ℒ
def LocalFactorsLiftProperties : Prop := AllL fun _ _ _ _ _ _ m σ0 ℒ => Lift m σ0 ℒ
def LocalComponentsDetermined : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) σ 𝒲 𝒲',
  1 ≤ n → Unr E → IsCusp m σ → Generic ψ m σ → IsComp ψ m σ 𝒲 → IsComp ψ m σ 𝒲' → 𝒲 = 𝒲'
def TMeasU : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → Nonempty (BorelRadicalQuotientMeasure E n)
def ofIsobaricDatum {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {S : Finset (Pl k)} {b0 : ℝ} (φ : AutomorphicTensorProduct.Datum S n b0) : Datum S n b0 :=
  ⟨φ.fam, φ.z, φ.lang, φ.bd, φ.unr⟩
def NonVan0 : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : AutomorphicTensorProduct.Types k (2 * n + 1)), AutomorphicTensorProduct.IsUnramifiedCMField k →
  1 ≤ n → (2 * n + 1).Prime → ∃ κ0 : ℕ, ∀ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ φ : AutomorphicTensorProduct.Datum T.S n 0, AutomorphicTensorProduct.Nice T l φ →
  (∀ ψ : UnramifiedTraceCharacter k, InfGood ψ (ofIsobaricDatum φ) ∧ AsaiLFunctionLowerBound ψ (ofIsobaricDatum φ)) →
  ∃ τ z, AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} (ψ : Psi v) (𝔉 : FamilyOverPlaces n v)
def IntertwinerSphericalSectionFormula (χ : ZZ 𝔉) (du : Bool) (mn md : ZZ 𝔉 → ℂ) : Prop := LocalFactorsTheory.Laurent (residueCardAbove v) mn ∧ LocalFactorsTheory.Laurent (residueCardAbove v) md ∧ mn ≠ 0 ∧
  NonzeroOnDiagonalLines md ∧ ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ W f f',
    IsTensorCasselmanShalika ψ (yS 𝔉 du χ fun j => z₀ j + s) W → IsSph W f → IsSph (dualWhittakerFunction₂ W) f' → ∀ x a,
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) ∧
    md (fun j => z₀ j + s) * SiegelIntertwiningIntegral f x a = mn (fun j => z₀ j + s) * f' x a
def StUnr' : Prop := Odd ψ → IsUnramifiedFamily 𝔉 → ∀ χ, IsSat 𝔉 χ → ∀ mn md, IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md →
  ∀ (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ℓ : LTv n v) Λ a b, ∀ θ < (1 / 2 : ℝ), IsUnitaryWhittakerModel ψ 𝒲 → OddUnitaryExponentBound 𝒲 θ →
    (∃ W ∈ 𝒲, ∃ t, IsNormalizedSphericalOddUnitary W ∧ UnitaryCasselmanShalikaFormula t W ∧ IsUnramifiedLocalFactor ℓ t) → IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → IsGamma 𝔉 Λ 𝒲 a b → ∀ z,
    a z * gN 𝔉 ℓ z * (md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) = mn z * invAsaiLValueAtOne (yV 𝔉 χ z) * (b z * gD 𝔉 ℓ z)
def UnramifiedFamilyComputation : Prop := AllF fun _ _ _ _ _ _ ψ 𝔉 _ => StUnr' ψ 𝔉
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
def NonvanishingStatement : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n)
  (σ0 : Sigma0 ψ n κ) (ℒ : LT E n), Unr E → 1 ≤ n → Lift m σ0 ℒ → ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v : V E,
  ∃ (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (a b : ZZ 𝔉 → ℂ), IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ ∧ IsGamma 𝔉 Λ (𝒲 v) a b ∧ a ≠ 0
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
theorem jac_transfer {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {ρ : Rp H} {A : Submodule ℂ (H → X)}
    (h : IsRightInvariantSpace A) (i : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicComparison.invariantSubrepresentation A h)) {U : Subgroup H} {t : H} {lam : ℂ} (j : IsJacquetModuleEigenvalue ρ U t lam) :
    JacEig A U t lam := by
  obtain ⟨e0, k⟩ := i
  obtain ⟨y, y1, y2⟩ := j
  let e : ρ.Y ≃ₗ[ℂ] A := e0
  have k' : ∀ g y, ((e (ρ.π g y) : A) : H → X) = rt g ((e y : A) : H → X) := fun g y =>
    congrArg (fun f : A => (f : H → X)) (k g y)
  let T : ρ.Y →ₗ[ℂ] (H → X) := A.subtype ∘ₗ e.toLinearMap
  have Ti : Function.Injective T := A.injective_subtype.comp e.injective
  have Tr : ∀ g y, T (ρ.π g y) = rt g (T y) := k'
  have hm : Submodule.span ℂ {x | ∃ u ∈ U, ∃ ξ ∈ A, x = rt u ξ - ξ} =
      (Submodule.span ℂ {x | ∃ u ∈ U, ∃ y, x = ρ.π u y - y}).map T := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨u, hu, ξ, hξ, rfl⟩
      refine ⟨ρ.π u (e.symm ⟨ξ, hξ⟩) - e.symm ⟨ξ, hξ⟩, ⟨u, hu, _, rfl⟩, ?_⟩
      have : T (e.symm ⟨ξ, hξ⟩) = ξ := by
        change ((e (e.symm ⟨ξ, hξ⟩) : A) : H → X) = ξ
        rw [e.apply_symm_apply]
      rw [map_sub, Tr, this]
    · rintro ⟨_, ⟨u, hu, y, rfl⟩, rfl⟩
      refine ⟨u, hu, T y, (e y).2, ?_⟩
      rw [map_sub, Tr]
  refine ⟨T y, (e y).2, ?_, ?_⟩
  · intro c
    change T y ∈ Submodule.span ℂ _ at c
    rw [hm] at c
    obtain ⟨y', h1, h2⟩ := c
    exact y1 (Ti h2 ▸ h1)
  · change rt t (T y) - lam • T y ∈ Submodule.span ℂ _
    rw [hm]
    exact ⟨_, y2, by rw [map_sub, map_smul, Tr]⟩
theorem exponentBoundOfFamilyBound_holds : ExponentBoundOfFamilyBound := by
  intro K _ _ w N ρ θ hN ⟨𝔣, s, _, hs, _, iso⟩ μ lam hμ hJ
  have h5 : PrimitiveLocalInputs w N := ⟨tGeo, WhittakerFunctionals.inBru w N, LocalHarmonicAnalysis.casselmanCriterionGL_holds w, LocalHarmonicAnalysis.inCassL w N, WhittakerFunctionals.gindikinKarpelevichConvergence_holds w N, WhittakerFunctionals.invariantIntegralParabolic_holds w N⟩
  have hc : JacEig (𝔣.InducedFamilySpace fun i => s i) (unipotentRadicalGL μ _) (tμ N w μ) lam :=
    jac_transfer (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) iso hJ
  obtain ⟨μ', h1, h2⟩ := CocharacterExponentBound.expMu h5 (G1.stMod N w) μ _ lam hc
  refine h2.trans ?_
  rw [← CocharacterExponentBound.δnh_anti hμ]
  have q1 : 1 ≤ qv w := (one_lt_residueCard₇ w).le
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 ?_) (show 0 < δnh w μ from Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (residueCard_pos₃ w) _).le
  have e : ∑ a, |(μ a : ℝ)| = ∑ a, |(μ' a : ℝ)| := by exact_mod_cast h1.symm
  rw [e, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have := hs (𝔣.β.blk a)
  simp only [Complex.ofReal_re]
  have h3 : |(μ' a : ℝ) * s (𝔣.β.blk a)| ≤ θ * |(μ' a : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  linarith [neg_abs_le ((μ' a : ℝ) * s (𝔣.β.blk a))]
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.La
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer Wh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem toGL_val (w : Ov v) (g : LocalOddUnitary n v) (a b) : (toGL w g).val a b = evO w (M g a b) := rfl
def cw (w : Ov v) : Fv E w.1 →+* Fv E (cO w).1 := cL rfl
theorem norm_conjugatePlaceMap (w : Ov v) (x) : ‖cw w x‖ = ‖x‖ := norm_cL _ _
theorem ev_cs (w : Ov v) (x : SemilocalCompletion v) : evO (cO w) (star x) = cw w (evO w x) := semilocalEval_conjPlaceOver_star w x
theorem ev_c (w : Ov v) (g : LocalOddUnitary n v) (a b) : evO (cO w) (M g a b) = cw w ((toGL w g)⁻¹.val b.rev a.rev) := by
  rw [← map_inv, toGL_val, M_inv_apply, ← ev_cs]; simp
theorem toGL_inj (w : Ov v) : Function.Injective (toGL (n := n) w) := fun g h e => M_inj (by
  ext a b
  refine localAlgebra_ext fun u => ?_
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · rw [← toGL_val, e, toGL_val]
  · rw [ev_c, ev_c, e])
open Classical in
def singleTerm₂ (w : Ov v) (c : Fv E w.1) : SemilocalCompletion v := mkA (Pi.single w c)
@[simp] theorem eval_single_self (w : Ov v) (c) : evO w (singleTerm₂ w c) = c := by simp [singleTerm₂]
theorem eval_single_of_ne {w u : Ov v} (h : u ≠ w) (c) : evO u (singleTerm₂ w c) = 0 := by simp [singleTerm₂, h]
theorem lift (hs : Split v) (w : Ov v) : Function.Surjective (toGL (n := n) w) := fun h => by
  have ne : ∀ c, evO w (star (singleTerm₂ w c)) = 0 := fun c =>
    (semilocalEval_star _ _).trans ((congrArg _ (eval_single_of_ne ((split_iff' w).1 hs) c)).trans (map_zero _))
  let X : MM n (SemilocalCompletion v) := of fun a b => singleTerm₂ w (h.val a b) + star (singleTerm₂ w (h⁻¹.val b.rev a.rev))
  have e1 : ∀ a b, evO w (X a b) = h.val a b := fun a b => by rw [show X a b = _ + _ from rfl, map_add, ne, eval_single_self, add_zero]
  have e2 : ∀ a b, evO w (sig X a b) = h⁻¹.val a b := fun a b => by
    rw [show sig X a b = star (_ + _) from rfl, star_add, star_star, map_add, ne, eval_single_self, zero_add, Fin.rev_rev, Fin.rev_rev]
  have e3 : ∀ a b, evO w ((X * sig X) a b) = (1 : Matrix _ _ _) a b := fun a b => by
    simp only [mul_apply, map_sum, map_mul, e1, e2]; rw [← mul_apply, Units.mul_inv]
  refine ⟨mkM X (Matrix.ext fun a b => localAlgebra_ext fun u => ?_), Units.ext (Matrix.ext fun a b => by
    rw [toGL_val, M_mk, e1])⟩
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · simp [e3, one_apply, apply_ite (evO u)]
  · rw [show X * sig X = sig (X * sig X) by rw [sig_mul, sig_sig], sig_apply, ev_cs, e3]
    by_cases z : a = b
    · rw [z, one_apply_eq, one_apply_eq, map_one, map_one]
    · rw [one_apply_ne z, one_apply_ne (by simpa [eq_comm] using z), map_zero, map_zero]
theorem norm_det_conjugatePlace (w : Ov v) (g : LocalOddUnitary n v) : ‖(toGL (cO w) g).val.det‖ = ‖((toGL w g)⁻¹).val.det‖ := by
  have e : (toGL (cO w) g).val = ((((toGL w g)⁻¹).val.map (cw w))ᵀ).submatrix Fin.revPerm Fin.revPerm := by
    ext a b; rw [toGL_val, ev_c]; simp only [submatrix_apply, transpose_apply, map_apply, Fin.revPerm_apply]
  have k := (cw w).map_det (((toGL w g)⁻¹).val)
  rw [RingHom.mapMatrix_apply] at k
  rw [e, det_submatrix_equiv_self, det_transpose, ← k, norm_conjugatePlaceMap]
theorem det_mul_inv {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] (h : GL ι K) :
    ‖h.val.det‖ * ‖(h⁻¹).val.det‖ = 1 := by
  rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
theorem det_pos {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] (h : GL ι K) : 0 < ‖h.val.det‖ :=
  norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
theorem norm_det_conjugatePlace_cpow (w : Ov v) (g : LocalOddUnitary n v) (d : ℂ) :
    ((‖(toGL (cO w) g).val.det‖ : ℝ) : ℂ) ^ (-d) = ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ d := by
  have h1 := det_mul_inv (toGL w g)
  have hp := det_pos (toGL w g)
  rw [norm_det_conjugatePlace, show ‖((toGL w g)⁻¹).val.det‖ = ‖(toGL w g).val.det‖⁻¹ from eq_inv_of_mul_eq_one_right h1,
    Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hp.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg, inv_inv]
theorem iso_of {G H : Type} [Group G] [Group H] {f : G →* H} {ρ : AutomorphicComparison.Rp H} {𝒲 : Submodule ℂ (G → ℂ)}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : G → Y →ₗ[ℂ] Y}
    (T : ρ.Y →ₗ[ℂ] (G → ℂ)) (hT : Function.Injective T) (rT : LinearMap.range T = 𝒲)
    (iT : ∀ g y, T (ρ.π (f g) y) = rt g (T y))
    (A : Y →ₗ[ℂ] (G → ℂ)) (hA : Function.Injective A) (rA : LinearMap.range A = 𝒲)
    (iA : ∀ g y, A (π g y) = rt g (A y)) : ∃ e : ρ.Y ≃ₗ[ℂ] Y, ∀ g y, e (ρ.π (f g) y) = π g (e y) := by
  let e : ρ.Y ≃ₗ[ℂ] Y := (LinearEquiv.ofInjective T hT).trans
    ((LinearEquiv.ofEq _ _ (rT.trans rA.symm)).trans (LinearEquiv.ofInjective A hA).symm)
  have he : ∀ y, A (e y) = T y := fun y => by
    have k := congrArg Subtype.val ((LinearEquiv.ofInjective A hA).apply_symm_apply
      (LinearEquiv.ofEq _ _ (rT.trans rA.symm) (LinearEquiv.ofInjective T hT y)))
    rw [LinearEquiv.ofInjective_apply] at k
    exact k
  exact ⟨e, fun g y => hA (by rw [he, iT, iA, he])⟩
end UnitaryLift.La
end
end
section
open NumberField Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

theorem La.lFactor_polynomial_degree_and_root_bounds (hL : RankinSelbergLocalFactorProperties) (hF : UnitaryCuspFamilyBoundExists) (hS : RankinSelbergTheory.Sha) {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} (hN : 0 < N)
    (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hu : π.Unitary) (w : Pl k) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (δ : SqInt w ι) (l : LF) (h : IsRankinSelbergLocalFactor (π.loc w) (AutomorphicTensorProduct.ψv w) δ l) : l.c ≠ 0 ∧
    ∀ Q ∈ ({l.P, l.Pd} : Set _), Q.eval 0 = 1 ∧ Q.natDegree ≤ N * Fintype.card ι ∧
      ∀ x, Q.eval x = 0 → qv w ^ (-1 / 2 : ℝ) ≤ ‖x‖ := by
  obtain ⟨θ, hθ, -, hb⟩ := hF k N π w hN hu
  obtain ⟨l', -, h2, h3, h4⟩ := hL (WeilDeligneTheory.ptV k w) N (π.loc w) (AutomorphicTensorProduct.ψv w) ι δ θ hN (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS π w hN) hθ hb
  obtain ⟨e1, e2, e3⟩ := h2 _ _ _ h
  have hc : l.c = l'.c := by simpa using congrFun e3 0
  refine ⟨hc ▸ h3, ?_⟩
  rw [e1, e2]; exact h4

theorem lift_basic (hL : RankinSelbergLocalFactorProperties) (hF : UnitaryCuspFamilyBoundExists) (hS : RankinSelbergTheory.Sha) : AllL fun _ _ _ n _ _ m σ0 ℒ =>
    ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ w β i δ, (ℒ σ w β i δ).c ≠ 0 ∧
    ∀ Q ∈ ({(ℒ σ w β i δ).P, (ℒ σ w β i δ).Pd} : Set _), Q.eval 0 = 1 ∧
      Q.natDegree ≤ (2 * n + 1) * Fintype.card (β.B i) ∧ ∀ x, Q.eval x = 0 → qv w ^ (-1 / 2 : ℝ) ≤ ‖x‖ := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL' σ 𝒲 z hT w β i δ
  obtain ⟨hl, hf⟩ := hL' σ 𝒲 z hT
  have : Nonempty (β.B i) := let ⟨a, ha⟩ := β.surj i; ⟨⟨a, ha⟩⟩
  have h := hf w β i δ
  rw [hψ] at h
  exact La.lFactor_polynomial_degree_and_root_bounds hL hF hS (by omega) _ hl.unit w δ _ h

end UnitaryLift
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.LPolynomialDegreeBound
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open AutomorphicRepresentationsGL.Red (du th rv rπ)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs lR GG)
variable {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ}
theorem repIso_symm₈ {H : Type} [Group H] {a b : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep a b) : AutomorphicRepresentationsGL.IsIsomorphicRep b a :=
  let ⟨e, k⟩ := h; ⟨e.symm, fun g y => e.injective (by simp [k])⟩
theorem rIso_th_of_rIso {a b : Rp (GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep a b) : AutomorphicRepresentationsGL.IsIsomorphicRep (th a) (th b) :=
  let ⟨e, k⟩ := h; ⟨e, fun g y => k _ y⟩
theorem unitaryFlagCoordinates_eq_of_iso {a b : Rp (GLv (Fin n) x.v)} (g : a.Good) (h : AutomorphicRepresentationsGL.IsIsomorphicRep a b) (χ) : Wh a χ = Wh b χ :=
  (Ld.eqv_iso (χ := χ) g (AutomorphicRepresentationsGL.CM.good_iso (repIso_symm₈ h) g) h).1
theorem good_th {a : Rp (GLv (Fin n) x.v)} (g : a.Good) : (th a).Good := Lc.good_reidx _ (Red.good_dual₂ g)
theorem fam_iso {N : ℕ} {ρ : Rp (GLv (Fin N) x.v)} (𝔣 : SymplecticTransfer.Fam N x.v) (s : Fin 𝔣.β.r → ℝ)
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicComparison.invariantSubrepresentation (AutomorphicComparison.ParabolicInducedSpace 𝔣.β (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) fun i => s i) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _))) :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicRepresentationsGL.parabolicProduct 𝔣.β fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (s i)) := by
  unfold AutomorphicRepresentationsGL.parabolicProduct
  rwa [invariantSubrepresentation_eq (Lc.induced_twist_zero_eq (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) fun i => (s i : ℂ)) _ (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)]
end UnitaryLift.LPolynomialDegreeBound
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.LPolynomialDegreeBound
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open AutomorphicRepresentationsGL.Red (du th rv rπ)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs lR GG)
theorem half_le {x : Pt} {θ : ℝ} (hθ : θ < 1 / 2) {y : ℂ} (h : SymplecticTransfer.qv x.v ^ (-θ) ≤ ‖y‖) :
    SymplecticTransfer.qv x.v ^ (-1 / 2 : ℝ) ≤ ‖y‖ :=
  (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ _).le (by linarith)).trans h
end UnitaryLift.LPolynomialDegreeBound
namespace UnitaryLift
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (dm_class_eq_card)
open AutomorphicRepresentationsGL.Red (du th rv rπ)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
theorem tLF : RankinSelbergLocalFactorProperties := by
  intro x N ρ ψ ι _ _ _ δ θ hN G g w hθ ⟨𝔣, s, sa, sb, s0, iso⟩
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  have g' : (reindexToFin (AutomorphicComparison.squareIntegrableRep δ)).Good := Lc.good_reidx _ (AutomorphicComparison.sq_good δ)
  have w' : AutomorphicRepresentationsGL.Generic (reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) ψ := gen_sq G δ
  have ig : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ := ⟨hN, g, w⟩
  have ig' : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) := ⟨hm, g', w'⟩
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x N _ ρ _ ψ hN hm g g' G w w'
  obtain ⟨c, f, c0, hε⟩ := Ja.mono_LE g g' G.1 G.2 w w' L
  obtain rfl : ε = fun s : ℂ => c * (SymplecticTransfer.qv x.v : ℂ) ^ (-((f : ℂ) * s)) := funext hε
  obtain ⟨lP, lPd⟩ := lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 g'.1 L
  have Δg : HasIrreducibleGenericBlocks (fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (s i)) ψ := fun i =>
    ⟨Lc.good_tw (AutomorphicComparison.sq_good _) _, gen_tw _ (gen_sq G _)⟩
  have π1g : HasIrreducibleGenericBlocks (fun j => reidx (Ld.e1 hm j) (reindexToFin (AutomorphicComparison.squareIntegrableRep δ))) ψ := fun j =>
    ⟨Lc.good_reidx _ g', generic_fin_reindex _ (.refl _) (by rwa [reindex_refl_rep])⟩
  have TΔ : ∀ i, SatisfiesTemperedBound ((AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (s i)) (s i) := fun i => by
    have : Nonempty (𝔣.β.B i) := Fintype.card_pos_iff.1 (card_B i)
    simpa using (tempered_squareIntegrableRep (𝔣.δ i)).tw (s i)
  have T1 : ∀ j, SatisfiesTemperedBound (reidx (Ld.e1 hm j) (reindexToFin (AutomorphicComparison.squareIntegrableRep δ))) 0 := fun j => ((tempered_squareIntegrableRep δ).rx _).rx _
  have i1 := fam_iso 𝔣 s iso
  have o1 := Ld.one_iso hm g'
  have go := AutomorphicRepresentationsGL.CM.good_iso o1 g'
  have LP := (LL_congr_of_Wh_eq (unitaryFlagCoordinates_eq_of_iso g i1) (fun χ => (unitaryFlagCoordinates_eq_of_iso go o1 χ).symm)).1 lP
  have LPd := (LL_congr_of_Wh_eq (fun χ => (unitaryFlagCoordinates_eq_of_iso (good_th g) (rIso_th_of_rIso i1) χ).trans (whittakerModel_induced_reverse χ))
    (fun χ => (unitaryFlagCoordinates_eq_of_iso (good_th go) (rIso_th_of_rIso o1) χ).symm.trans (whittakerModel_induced_reverse χ))).1 lPd
  have rP : ∀ y, P.eval y = 0 → SymplecticTransfer.qv x.v ^ (-θ) ≤ ‖y‖ := fun y z =>
    root_ind G hN hm Δg π1g sa antitone_const TΔ T1 (c := -θ)
      (fun i j => by have := (abs_le.1 (sb i)).1; simp only [add_zero]; linarith) LP z
  have rPd : ∀ y, Pd.eval y = 0 → SymplecticTransfer.qv x.v ^ (-θ) ≤ ‖y‖ := fun y z =>
    root_ind G hN hm Δg.rv π1g.rv (t := fun i => -s i.rev) (t' := fun _ => -(0 : ℝ))
      (fun i j e => neg_le_neg (sa (Fin.rev_le_rev.2 e))) antitone_const (fun i => (TΔ _).du.rx _)
      (fun j => (T1 _).du.rx _) (c := -θ) (fun i j => by have := (abs_le.1 (sb i.rev)).2; simp only [neg_zero, add_zero]; linarith) LPd z
  have dP := natDegree_lPolynomial_le G ⟨N, _, ρ, _, ig, ig', rfl, rfl, lP⟩
  have dPd := natDegree_lPolynomial_le G ⟨N, _, th ρ, th _, irreducibleGeneric_dual ig, irreducibleGeneric_dual ig', rfl, rfl, lPd⟩
  rw [dm_class_eq_card g, dm_class_eq_card g'] at dP
  rw [dm_class_eq_card (good_th g), dm_class_eq_card (good_th g')] at dPd
  simp only [Fintype.card_fin] at dP dPd
  refine ⟨⟨P, Pd, c, f⟩, L, fun P' Pd' ε' L' => ?_, c0, ?_⟩
  · obtain ⟨a, b, e⟩ := uniq_aux G ⟨N, _, ρ, _, ig, ig', rfl, rfl, L⟩ (.inl ⟨N, _, ρ, _, ig, ig', rfl, rfl, L'⟩)
    exact ⟨a.symm, b.symm, e.symm⟩
  · rintro Q (rfl | hQ)
    · exact ⟨(LE.one L).1, dP, fun y z => half_le hθ (rP y z)⟩
    · obtain rfl : Q = Pd := hQ
      exact ⟨(LE.one L).2, dPd, fun y z => half_le hθ (rPd y z)⟩
end UnitaryLift
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
variable {x : Pt} {ψ : AddChar x.K Circle} {n m : ℕ} {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)}
  {P Pd : ℂ[X]} {ε : ℂ → ℂ}
theorem twistByCharacter_det_one {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Rp (GLv ι x.v)) : twC σ (dC ι 1) = σ :=
  congrArg (Rp.mk σ.Y) (MonoidHom.ext fun g => by simp)
theorem tw_neg {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Rp (GLv ι x.v)) (y : ℂ) : (σ.tw y).tw (-y) = σ :=
  congrArg (Rp.mk σ.Y) (MonoidHom.ext fun g => LinearMap.ext fun v => by
    have : (‖g.val.det‖ : ℂ) ≠ 0 := by
      have := (isUnit_iff_ne_zero.1 (g.isUnit.map Matrix.detMonoidHom)); exact_mod_cast norm_ne_zero_iff.2 this
    simp [AutomorphicComparison.Rp.tw, smul_smul, ← Complex.cpow_add _ _ this])
theorem sh_sh (c c' : ℂ) (P : ℂ[X]) : Ld.sh x.v c (Ld.sh x.v c' P) = Ld.sh x.v (c + c') P :=
  WhittakerTypeLFactors.poly_ext (v := x.v) fun s => by
    show evq x.v _ s = evq x.v _ s
    rw [Ld.evalQPowNeg_shift, Ld.evalQPowNeg_shift, Ld.evalQPowNeg_shift, add_assoc]
theorem sh_zero (P : ℂ[X]) : Ld.sh x.v 0 P = P := WhittakerTypeLFactors.poly_ext (v := x.v) fun s => by
  show evq x.v _ s = evq x.v _ s
  rw [Ld.evalQPowNeg_shift, add_zero]
theorem localFactors_twist_left (G : GoodPsi x ψ) (g : ρ.Good) (g' : ρ'.Good) (y : ℂ) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    HasPairLAndEpsilonFactors (ρ.tw y) ρ' ψ (Ld.sh x.v y P) (Ld.sh x.v (-y) Pd) fun s => ε (s + y) := by
  have := le_tw (χ := nu x y) (χ' := 1) (z := y) (mul_one (nu x y)) g g' L
  rwa [twistByCharacter_det_one, ← Lc.tw_eq] at this
theorem le_tw_iff (G : GoodPsi x ψ) (g : ρ.Good) (g' : ρ'.Good) (y : ℂ) :
    HasPairLAndEpsilonFactors (ρ.tw y) ρ' ψ P Pd ε ↔ HasPairLAndEpsilonFactors ρ ρ' ψ (Ld.sh x.v (-y) P) (Ld.sh x.v y Pd) fun s => ε (s - y) := by
  constructor
  · intro L
    have := localFactors_twist_left G (Lc.good_tw g y) g' (-y) L
    rw [tw_neg] at this
    simpa [sub_eq_add_neg] using this
  · intro L
    have := localFactors_twist_left G g g' y L
    simpa [sh_sh, sh_zero] using this
theorem le_iso {τ : Rp (GLv (Fin n) x.v)} {τ' : Rp (GLv (Fin m) x.v)} (g : ρ.Good) (g' : ρ'.Good)
    (i : AutomorphicRepresentationsGL.IsIsomorphicRep ρ τ) (i' : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' τ') : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε ↔ HasPairLAndEpsilonFactors τ τ' ψ P Pd ε := by
  have gt := AutomorphicRepresentationsGL.CM.good_iso (repIso_symm₈ i) g
  have gt' := AutomorphicRepresentationsGL.CM.good_iso (repIso_symm₈ i') g'
  exact ⟨(Ld.Eqv.le (Ld.eqv_iso gt g (repIso_symm₈ i)) (Ld.eqv_iso gt' g' (repIso_symm₈ i'))).1,
    (Ld.Eqv.le (Ld.eqv_iso g gt i) (Ld.eqv_iso g' gt' i')).1⟩
end UnitaryLift
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.LPolynomialDegreeBound
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
variable {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem seg_data [Nonempty ι] {ρ : Rp (GLv ι x.v)} {m k : ℕ} {σ : Rp (GLv (Fin m) x.v)}
    (h : IsSeg σ k (reindexToFin ρ)) : ∃ t : ℝ, HasCentralExponent₄ σ t ∧ InD ρ t := by
  have s := h.1
  obtain ⟨e, ce⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_isCentralExponent s.2.1
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 s.1.ne'
  have hc := LocalHarmonicAnalysis.SquareIntegrableExponents.hc_cusp (c := e / m) (n := m) s.1 (Red.cusp_fin s.2.2) s.2.1
    (by rw [mul_div_cancel₀ _ m0]; exact LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.2 ce) ((1 : ℕ) : ℝ)
  have i := LocalHarmonicAnalysis.DescendingProductExponents.hc_d s.1 one_pos s.2.1 hc
  have ex : HasCentralExponent₄ σ (e / m) := fun ω c z => by simpa using AutomorphicRepresentationsGL.ZelevinskyClassification.d_cc s.2.1 c i z
  have d := (LocalHarmonicAnalysis.DescendingProductExponents.segD x _ m k σ (reindexToFin ρ) (e / m) h ex).2
  refine ⟨e / m, ex, LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso (Fintype.equivFin ι) ?_ d⟩
  rw [reindexToFin, LocalHarmonicAnalysis.WhittakerTypeLFactors.reindex_reindex_symm₂]; exact repIso_refl₂ _

theorem centralExponent_loc_zero_of_unitary {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (w : AdelicSymplecticBasics.Pl k) (u : π.Unitary) :
    LocalHarmonicAnalysis.BernsteinZelevinskyTheory.IsCentralExponent (π.loc w) 0 := by
  obtain ⟨ω, c⟩ := π.exists_cc
  have cc := (LocalHarmonicAnalysis.locAll.1 k N π w).2.2.2.2.2.1 ω c
  obtain ⟨⟨r, hr⟩, hl⟩ := (AutomorphicRepresentationsGL.heckeAbs k).2 ω
  obtain ⟨s, hs, cen⟩ := u
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((c φ p _ g).symm.trans (cen φ p 1 g))
  have r0 : r = 0 := by
    have := hr (aI 1)
    rw [a, ideleNorm_archimedeanScalar, Complex.norm_exp, ← Real.exp_mul] at this
    have e := Real.exp_injective this
    simp [hs] at e
    exact e.resolve_left (by exact_mod_cast (dK_pos (K := k)).ne')
  intro z
  refine ⟨(ω.loc w (SymplecticTransfer.unif w ^ z) : ℂ), fun y => ?_, ?_⟩
  · have := cc (SymplecticTransfer.unif w ^ z)
    rw [show LocalHarmonicAnalysis.Jac.tG w (fun _ : Fin N => z) = GeneralLinearGroup.scalar (Fin N) (SymplecticTransfer.unif w ^ z) from
      Units.ext (LocalHarmonicAnalysis.Jac.uniformizerTorus_val.trans <| Matrix.ext fun a b => by generalize SymplecticTransfer.unif w ^ z = u; simp [diagonal_apply]), this]; rfl
  · rw [(hl w).2, hr, r0]; simp
end UnitaryLift.LPolynomialDegreeBound
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.LPolynomialDegreeBound
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
section gen
variable {H X X' X'' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
  [AddCommGroup X''] [Module ℂ X'']
theorem irr_iso {P : Submodule ℂ (H → X)} (hP : SymplecticTransfer.IsRightInvariantSpace P) (h : IrrFn P) {ρ : Rp H} [Nontrivial ρ.Y]
    (q : AutomorphicComparison.Quo P ρ) : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicComparison.invariantSubrepresentation P hP) ρ := by
  obtain ⟨T, a, b⟩ := q
  have k : P ⊓ LinearMap.ker T = ⊥ := (h.2 _ inf_le_left fun g f hf => ⟨hP g f hf.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, b g f hf.1, show T f = 0 from hf.2, map_zero]⟩).resolve_right fun e => by
    obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
    obtain ⟨f, hf, rfl⟩ : y ∈ P.map T := by simp [a]
    exact hy (e.ge hf).2
  let E := LinearEquiv.ofBijective (T ∘ₗ P.subtype) ⟨LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun f hf =>
    Subtype.ext (k.le ⟨f.2, hf⟩)), fun y => by
      obtain ⟨f, hf, rfl⟩ : y ∈ P.map T := by simp [a]
      exact ⟨⟨f, hf⟩, rfl⟩⟩
  exact ⟨E, fun g y => by
    show T ((AutomorphicComparison.invariantSubrepresentation P hP).π g y).1 = ρ.π g (T y.1)
    rw [AutomorphicComparison.invariantSubrepresentation_val]; exact b g y.1 y.2⟩
theorem le_trans' {P : Submodule ℂ (H → X)} {P' : Submodule ℂ (H → X')} {P'' : Submodule ℂ (H → X'')} :
    Lc.EmbedsEquivariantly₂ P P' → Lc.EmbedsEquivariantly₂ P' P'' → Lc.EmbedsEquivariantly₂ P P'' := fun ⟨S, a, b, c⟩ ⟨S', a', b', c'⟩ =>
  ⟨S' ∘ₗ S, fun f hf => a' _ (a f hf), fun f hf e => b f hf (b' _ (a f hf) e), fun g f => by simp [c, c']⟩
end gen
theorem common_bd {r : ℕ} (t : Fin r → ℝ) (h : ∀ j, |t j| < 1 / 2) :
    ∃ θ < (1 / 2 : ℝ), 0 ≤ θ ∧ ∀ j, |t j| ≤ θ := by
  let S : Finset ℝ := insert 0 (Finset.univ.image fun j => |t j|)
  have ne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨S.max' ne, ?_, S.le_max' 0 (Finset.mem_insert_self _ _), fun j => S.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  rcases Finset.mem_insert.1 (S.max'_mem ne) with e | e
  · rw [e]; norm_num
  · obtain ⟨j, -, e⟩ := Finset.mem_image.1 e; rw [← e]; exact h j
end UnitaryLift.LPolynomialDegreeBound
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.LPolynomialDegreeBound
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl dm dm_class_eq_card cl_eq Dat)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (card_B reindex_reindex_symm₂ invariantSubrepresentation_eq)
theorem fam_of {x : Pt} {N : ℕ} {ρ : Rp (GLv (Fin N) x.v)} (g : ρ.Good)
    {β : SymplecticTransfer.Blocks N} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v} (hq : IsSegmentQuotientFamily β π Δ)
    (hu : ∀ i j, ¬ (Δ i).Linked (Δ j)) (iso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct β π) ρ) {t : Fin β.r → ℝ}
    (ht : ∀ i, InD (π i) (t i)) (hc : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.IsCentralExponent ρ 0) :
    ∃ (𝔣 : SymplecticTransfer.Fam N x.v) (s : Fin 𝔣.β.r → ℝ), Antitone s ∧ (∀ j, ∃ i, s j = t i) ∧ ∑ a, s (𝔣.β.blk a) = 0 ∧
      AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicComparison.invariantSubrepresentation (AutomorphicComparison.ParabolicInducedSpace 𝔣.β (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) fun i => s i) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)) := by
  have gπ : ∀ i, (π i).Good := fun i => reindex_reindex_symm₂ (Fintype.equivFin _) (π i) ▸ Lc.good_reidx _ (hq i).2.1
  have nxe : ∀ i, LocalHarmonicAnalysis.GeometricLemma.nx (cl (π i)) = t i := fun i => by
    have : Nonempty (β.B i) := Fintype.card_pos_iff.1 (card_B i)
    exact (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ (ht i)).2
  set L : List (Cl x) := List.ofFn fun i => cl (π i) with hL
  set L' := L.mergeSort fun a b => decide (LocalHarmonicAnalysis.GeometricLemma.nx b ≤ LocalHarmonicAnalysis.GeometricLemma.nx a) with hL'
  have hp : L'.Perm L := List.mergeSort_perm L _
  have hs := List.pairwise_mergeSort (le := fun a b => decide (LocalHarmonicAnalysis.GeometricLemma.nx b ≤ LocalHarmonicAnalysis.GeometricLemma.nx a))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at h h' ⊢; linarith)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) L
  have dpos : ∀ a ∈ L', 0 < dm a := fun a m => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 m)
    rw [dm_class_eq_card (gπ i)]; exact card_B i
  have hsum : (L'.map dm).sum = N := by
    rw [(hp.map dm).sum_eq, hL, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, dm_class_eq_card (gπ _)]
    exact LPolynomialDegreeBound.sum_card_B β
  obtain ⟨β', π', d'⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat dpos hsum
  have d : Dat β π L := ⟨gπ, rfl⟩
  obtain ⟨s, ps⟩ := (LocalHarmonicAnalysis.GeometricLemma.exists_blockPerm_iff_perm d d').2 hp.symm
  have mem : ∀ j, ∃ i, cl (π i) = cl (π' j) := fun j => List.mem_ofFn.1 (hp.mem_iff.1 (d'.mem j))
  choose ι hι using mem
  have hD : ∀ j, InD (π' j) (t (ι j)) := fun j =>
    let ⟨f, i⟩ := cl_eq.1 (hι j); LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso f i (ht (ι j))
  choose δ' hδ' using hD
  set Dt : ∀ j, Rp (GLv (β'.B j) x.v) := fun j => (AutomorphicComparison.squareIntegrableRep (δ' j)).tw (t (ι j)) with hDt
  have q' : IsSegmentQuotientFamily β' Dt (fun j => Δ (ι j)) := fun j =>
    LocalHarmonicAnalysis.LinkedSegments.seg_cl (hq (ι j)) ((LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _).trans ((hι j).trans (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (hδ' j))))
  have irr := LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x N β' Dt _ q' (fun i j => hu _ _)
  have irr0 := LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x N β π Δ hq hu
  have le1 := LocalHarmonicAnalysis.ClassTwistDual.comm_all x N β β' π π' Δ s hq hu ps
  have le2 : Lc.EmbedsEquivariantly₂ (AutomorphicComparison.ParabolicInducedSpace β' π' 0) (AutomorphicComparison.ParabolicInducedSpace β' Dt 0) := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.le_iso hδ'
  obtain ⟨-, hQ⟩ := Lc.EmbedsEquivariantly₂.irr (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) irr0.1 irr (le_trans' le1 le2)
  have q1 := hQ ρ (Lc.quo_iso (AutomorphicComparison.quo_self _) iso)
  have : Nontrivial ρ.Y := g.2.1
  have I := irr_iso (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) irr q1
  refine ⟨⟨β', δ'⟩, fun j => t (ι j), fun j j' hjj => ?_, fun j => ⟨ι j, rfl⟩, ?_, ?_⟩
  · show t (ι j') ≤ t (ι j)
    rcases hjj.lt_or_eq with h | rfl
    · have hs' : (List.ofFn fun j => cl (π' j)).Pairwise
          (fun a b => decide (LocalHarmonicAnalysis.GeometricLemma.nx b ≤ LocalHarmonicAnalysis.GeometricLemma.nx a)) := d'.2 ▸ hs
      have := List.pairwise_ofFn.1 hs' (i := j) (j := j') h
      simp only [decide_eq_true_eq] at this
      rw [← nxe, ← nxe, hι, hι]; exact this
    · exact le_rfl
  · have ce : ∀ j, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.IsCentralExponent (Dt j) (Fintype.card (β'.B j) * t (ι j)) := fun j => by
      have : Nonempty (β'.B j) := Fintype.card_pos_iff.1 (card_B j)
      have gD : (Dt j).Good := Lc.good_tw (AutomorphicComparison.sq_good _) _
      have n := (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ (⟨δ' j, repIso_refl₂ _⟩ : InD (Dt j) (t (ι j)))).2
      have := LocalHarmonicAnalysis.GeometricLemma.CE_card_mul_nx_cl gD
      rw [n] at this; exact LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.1 this
    have c2 := LocalHarmonicAnalysis.LinkedSegments.centralExponent_subquotient_induced ce (Lc.subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q1)
    have e := LocalHarmonicAnalysis.LinkedSegments.centralExponent_unique g hc c2
    have key : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => β'.blk a = j), t (ι (β'.blk a)) =
        Fintype.card (β'.B j) * t (ι j) := fun j => by
      rw [Finset.sum_congr rfl fun a h => by rw [(Finset.mem_filter.1 h).2], Finset.sum_const, nsmul_eq_mul,
        Fintype.card_subtype]
    show ∑ a, t (ι (β'.blk a)) = 0
    rw [← Finset.sum_fiberwise Finset.univ β'.blk, Finset.sum_congr rfl fun j _ => key j]
    linarith
  · rw [hDt] at I
    rw [← invariantSubrepresentation_eq (Lc.induced_twist_zero_eq (fun j => AutomorphicComparison.squareIntegrableRep (δ' j)) fun j => ((t (ι j) : ℝ) : ℂ)) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) _]
    exact repIso_symm₈ I
end UnitaryLift.LPolynomialDegreeBound
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift
open AutomorphicRepresentationsGL WeilDeligneTheory LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
theorem tFam (hE : RankinSelbergTheory.FiniteSegmentExponentBound) (hS : RankinSelbergTheory.Sha) : UnitaryCuspFamilyBoundExists := by
  intro k _ N π w hN u
  obtain ⟨g, gen⟩ := hS k N π w (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w)
  obtain ⟨β, π', Δ, hq, hu, iso⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ (WeilDeligneTheory.ptV k w) N (π.loc w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN g
    ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w⟩ gen
  have ht : ∀ i, ∃ t : ℝ, HasCentralExponent₄ (Δ i).σ t ∧ InD (π' i) t := fun i => by
    have : Nonempty (β.B i) := Fintype.card_pos_iff.1 (LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i)
    exact seg_data (hq i)
  choose t ht using ht
  have bd := hE k N π w β π' t hN u (fun i => ⟨_, _, _, hq i, (ht i).1⟩) (repIso_symm₈ iso)
  obtain ⟨𝔣, s, sa, hs, s0, I⟩ := fam_of g hq hu iso (fun i => (ht i).2) (centralExponent_loc_zero_of_unitary π w u)
  obtain ⟨θ, h1, h2, h3⟩ := common_bd s fun j => let ⟨i, e⟩ := hs j; e ▸ bd i
  exact ⟨θ, h1, h2, 𝔣, s, sa, h3, s0, I⟩
end UnitaryLift
end
end
section
open NumberField Filter Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.La
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
theorem twistByCharacter_one {H : Type} [Group H] (ρ : Rp H) : AutomorphicRepresentationsGL.twC ρ 1 = ρ := by
  cases ρ; simp only [AutomorphicRepresentationsGL.twC]; congr 1; ext g y; simp
theorem Wh_eq_of_rIso {K : Type} [Field K] [NumberField K] {u : Pl K} {N : ℕ} {ρ ρ' : Rp (GLv (Fin N) u)}
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (ψ : AddChar (Fv K u) Circle) : AutomorphicRepresentationsGL.Wh ρ ψ = AutomorphicRepresentationsGL.Wh ρ' ψ := by
  obtain ⟨e, he⟩ := h
  ext W; constructor
  · rintro ⟨Λ, h1, y, rfl⟩
    refine ⟨Λ.comp e.symm.toLinearMap, fun u hu y => ?_, e y, funext fun g => ?_⟩
    · have := he u (e.symm y); rw [LinearEquiv.apply_symm_apply] at this
      simp [← this, h1 u hu]
    · have := he g y; simp [← this]
  · rintro ⟨Λ, h1, y, rfl⟩
    refine ⟨Λ.comp e.toLinearMap, fun u hu y => ?_, e.symm y, funext fun g => ?_⟩
    · simp [he, h1 u hu]
    · have := he g (e.symm y); rw [LinearEquiv.apply_symm_apply] at this
      simp [this]
theorem LE_of_rIso {K : Type} [Field K] [NumberField K] {u : Pl K} {N m : ℕ} {ρ ρ' : Rp (GLv (Fin N) u)}
    {δ : Rp (GLv (Fin m) u)} {ψ : AddChar (Fv K u) Circle} {P Pd : Polynomial ℂ} {ε : ℂ → ℂ} (hm : m < N)
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ δ ψ P Pd ε) : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ' δ ψ P Pd ε := by
  rcases L with ⟨-, L⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · refine .inl ⟨hm, ?_⟩
    simpa only [AutomorphicRepresentationsGL.LEpsilonFactorsOfLt, Wh_eq_of_rIso h] using L
  · omega
  · omega
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem localFactors_twist_det (hL : RankinSelbergLocalFactorProperties) {N : ℕ} (hN : 0 < N) {u : Pl k} {ρ ρ' : Rp (GLv (Fin N) u)} (g : ρ.Good)
    (g' : ρ'.Good) (gen : AutomorphicRepresentationsGL.Generic ρ (AutomorphicTensorProduct.ψv u)) {θ : ℝ} (hθ : θ < 1 / 2) (hb : FamBd ρ θ) (e : ℂ)
    (hi : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (ρ'.tw e)) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (hc : Fintype.card ι < N)
    (δ : SqInt u ι) (l l' : LF) (h : IsRankinSelbergLocalFactor ρ (AutomorphicTensorProduct.ψv u) δ l) (h' : IsRankinSelbergLocalFactor ρ' (AutomorphicTensorProduct.ψv u) δ l') :
    l.P = AutomorphicRepresentationsGL.Ld.sh u e l'.P ∧ l.Pd = AutomorphicRepresentationsGL.Ld.sh u (-e) l'.Pd ∧
      ∀ s : ℂ, l.c * (qv u : ℂ) ^ (-(l.k * s)) = l'.c * (qv u : ℂ) ^ (-(l'.k * (s + e))) := by
  obtain ⟨l0, -, h2, -⟩ := hL (WeilDeligneTheory.ptV k u) N ρ (AutomorphicTensorProduct.ψv u) ι δ θ hN (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good u) g gen hθ hb
  have L := BaseChangeAndInduction.G.le_tw (x := WeilDeligneTheory.ptV k u) (χ := BaseChangeAndInduction.nu _ e) (χ' := 1) (z := e) (mul_one (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k u) e)) g'
    (AutomorphicRepresentationsGL.Lc.good_reidx _ (AutomorphicComparison.sq_good δ)) h'
  have e1 : AutomorphicRepresentationsGL.twC ρ' (BaseChangeAndInduction.dC _ (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV k u) e)) = ρ'.tw e := (AutomorphicRepresentationsGL.Lc.tw_eq (x := WeilDeligneTheory.ptV k u) ρ' e).symm
  have e2 : BaseChangeAndInduction.dC (Fin (Fintype.card ι)) (1 : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k u)) = 1 := MonoidHom.one_comp _
  have L' : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ρ'.tw e) (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) (AutomorphicTensorProduct.ψv u) (AutomorphicRepresentationsGL.Ld.sh u e l'.P) (AutomorphicRepresentationsGL.Ld.sh u (-e) l'.Pd)
      (fun s => l'.c * (qv u : ℂ) ^ (-(l'.k * (s + e)))) := by
    have key : ∀ ρ0 : Rp (GLv (Fin N) u), ρ0 = ρ'.tw e → ∀ c : GLv (Fin (Fintype.card ι)) u →* ℂˣ, c = 1 →
        AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ0 (AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) c)
        (AutomorphicTensorProduct.ψv u) (AutomorphicRepresentationsGL.Ld.sh u e l'.P) (AutomorphicRepresentationsGL.Ld.sh u (-e) l'.Pd) (fun s => l'.c * (qv u : ℂ) ^ (-(l'.k * (s + e)))) →
        AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ρ'.tw e) (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) (AutomorphicTensorProduct.ψv u) (AutomorphicRepresentationsGL.Ld.sh u e l'.P) (AutomorphicRepresentationsGL.Ld.sh u (-e) l'.Pd)
          (fun s => l'.c * (qv u : ℂ) ^ (-(l'.k * (s + e)))) := by
      rintro _ rfl c rfl L; rwa [twistByCharacter_one] at L
    exact key _ e1 _ e2 L
  have L2 := LE_of_rIso hc (AutomorphicRepresentationsGL.ZelevinskyClassification.sy hi) L'
  obtain ⟨a1, a2, a3⟩ := h2 _ _ _ h
  obtain ⟨b1, b2, b3⟩ := h2 _ _ _ L2
  refine ⟨a1.trans b1.symm, a2.trans b2.symm, fun s => ?_⟩
  have := (congrFun a3 s).trans (congrFun b3 s).symm
  exact this
end UnitaryLift.La
end
end
section
open NumberField Filter Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.La
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
theorem tw_apply {K : Type} [Field K] [NumberField K] {u : Pl K} {N : ℕ} (ρ : Rp (GLv (Fin N) u)) (z : ℂ) (h x) :
    (ρ.tw z).π h x = ((‖h.val.det‖ : ℝ) : ℂ) ^ z • ρ.π h x := rfl
theorem rIso_tw_of_linearEquiv {G : Type} [Group G] {K : Type} [Field K] [NumberField K] {u : Pl K} {N : ℕ}
    {f : G →* GLv (Fin N) u} (hf : Function.Surjective f) {ρ1 ρ2 : Rp (GLv (Fin N) u)} {Y : Type}
    [AddCommGroup Y] [Module ℂ Y] {π1 π2 : G → Y →ₗ[ℂ] Y} (d : ℂ)
    (hc : ∀ g x, π1 g x = ((‖(f g).val.det‖ : ℝ) : ℂ) ^ d • π2 g x)
    (e1 : ρ1.Y ≃ₗ[ℂ] Y) (e2 : ρ2.Y ≃ₗ[ℂ] Y) (h1 : ∀ g y, e1 (ρ1.π (f g) y) = π1 g (e1 y))
    (h2 : ∀ g y, e2 (ρ2.π (f g) y) = π2 g (e2 y)) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ1 (ρ2.tw d) := by
  refine ⟨e1.trans e2.symm, fun h y => ?_⟩
  obtain ⟨g, rfl⟩ := hf h
  have k : ∀ x, e2.symm (π2 g x) = ρ2.π (f g) (e2.symm x) := fun x => by
    rw [LinearEquiv.symm_apply_eq, h2, LinearEquiv.apply_symm_apply]
  show e2.symm (e1 (ρ1.π (f g) y)) = ((‖(f g).val.det‖ : ℝ) : ℂ) ^ d • ρ2.π (f g) (e2.symm (e1 y))
  rw [h1, hc, map_smul, k]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
open Classical in
theorem rIso_tw_of_isoW (hs : Split v) (w : Ov v) {𝒲 𝒲' : Submodule ℂ (LocalOddUnitary n v → ℂ)}
    (τ0 : Rp (GL (Fin (2 * n + 1)) (Fv E w.1))) (z z' : ℂ) (h : IsIsomorphicViaPlace w 𝒲 (τ0.tw z)) (h' : IsIsomorphicViaPlace w 𝒲' (τ0.tw z'))
    (u : Ov v) {ρ1 ρ2 : Rp (GL (Fin (2 * n + 1)) (Fv E u.1))} (h1 : IsIsomorphicViaPlace u 𝒲 ρ1) (h2 : IsIsomorphicViaPlace u 𝒲' ρ2) :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ1 (ρ2.tw (if u = w then z - z' else -(z - z'))) := by
  obtain ⟨A, hA, rA, iA⟩ := h
  obtain ⟨B, hB, rB, iB⟩ := h'
  obtain ⟨T1, hT1, rT1, iT1⟩ := h1
  obtain ⟨T2, hT2, rT2, iT2⟩ := h2
  obtain ⟨e1, he1⟩ := iso_of (f := toGL u) (π := fun g => (τ0.tw z).π (toGL w g)) T1 hT1 rT1 iT1 A hA rA iA
  obtain ⟨e2, he2⟩ := iso_of (f := toGL u) (π := fun g => (τ0.tw z').π (toGL w g)) T2 hT2 rT2 iT2 B hB rB iB
  refine rIso_tw_of_linearEquiv (lift hs u) _ (fun g x => ?_) e1 e2 he1 he2
  have p := det_pos (toGL w g)
  have c0 : ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.ne'
  have e : ((‖(toGL u g).val.det‖ : ℝ) : ℂ) ^ (if u = w then z - z' else -(z - z')) =
      ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ (z - z') := by
    split_ifs with hu
    · subst hu; rfl
    · obtain rfl : u = cO w := (placeOver_eq_or_eq_conj w u).resolve_left hu
      exact norm_det_conjugatePlace_cpow w g _
  rw [e, tw_apply]
  show _ = _ • (((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ z' • τ0.π (toGL w g) x)
  have k : ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ z = ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ (z - z') *
      ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ z' := by rw [← Complex.cpow_add _ _ c0, sub_add_cancel]
  rw [k, mul_smul]; rfl
theorem sh_eval {K : Type} [Field K] [NumberField K] (u : Pl K) (c : ℂ) (P : Polynomial ℂ) (s : ℂ) :
    (AutomorphicRepresentationsGL.Ld.sh u c P).eval ((qv u : ℂ) ^ (-s)) = P.eval ((qv u : ℂ) ^ (-(s + c))) := by
  have q0 : (qv u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_pos₃ u).ne'
  simp only [AutomorphicRepresentationsGL.Ld.sh, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [← Complex.cpow_add _ _ q0]; congr 2; ring
end UnitaryLift.La
end
end
section
open NumberField Filter Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open La in
theorem lift_tw (hL : RankinSelbergLocalFactorProperties) (hF : UnitaryCuspFamilyBoundExists) (hS : RankinSelbergTheory.Sha) : AllL fun _ _ _ n _ _ m σ0 ℒ =>
    ∀ σ 𝒲 z σ' 𝒲' z', InT m σ0 σ 𝒲 z → InT m σ0 σ' 𝒲' z' → ∀ w ∈ σ0.S1, ∀ (𝔉 : FamilyOverPlaces n (orb w)) y,
    gN 𝔉 (ℒ.at σ _) y = gN 𝔉 (ℒ.at σ' _) (shift 𝔉 (atO w) (z w - z' w) y) ∧
    gD 𝔉 (ℒ.at σ _) y = gD 𝔉 (ℒ.at σ' _) (shift 𝔉 (atO w) (z w - z' w) y) := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL' σ 𝒲 z σ' 𝒲' z' hT hT' w hw 𝔉 y
  obtain ⟨l1, f1⟩ := hL' σ 𝒲 z hT
  obtain ⟨l2, f2⟩ := hL' σ' 𝒲' z' hT'
  have hs : Split (orb w) := (split_iff (atO w)).2 fun e => σ0.sp w hw (e ▸ hw)
  set d := z w - z' w
  have hsh : ∀ t : ZZ 𝔉, ∀ j, shift 𝔉 (atO w) d t j = t j + shift 𝔉 (atO w) d 0 j := fun t j => by
    simp [shift]
  have key : ∀ j : FamilyBlockIndex 𝔉, (lf 𝔉 (ℒ.at σ (orb w)) j).P = AutomorphicRepresentationsGL.Ld.sh j.1.1 (shift 𝔉 (atO w) d 0 j) (lf 𝔉 (ℒ.at σ' (orb w)) j).P ∧
      (lf 𝔉 (ℒ.at σ (orb w)) j).Pd = AutomorphicRepresentationsGL.Ld.sh j.1.1 (-shift 𝔉 (atO w) d 0 j) (lf 𝔉 (ℒ.at σ' (orb w)) j).Pd ∧
      ∀ s : ℂ, (lf 𝔉 (ℒ.at σ (orb w)) j).c * (qv j.1.1 : ℂ) ^ (-((lf 𝔉 (ℒ.at σ (orb w)) j).k * s)) =
        (lf 𝔉 (ℒ.at σ' (orb w)) j).c * (qv j.1.1 : ℂ) ^ (-((lf 𝔉 (ℒ.at σ' (orb w)) j).k * (s + shift 𝔉 (atO w) d 0 j))) := by
    intro j
    have ri := rIso_tw_of_isoW hs (atO w) (σ0.τ0 w) (z w) (z' w) (hT.2.2.2.2 w hw) (hT'.2.2.2.2 w hw) j.1
      (l1.split _ hs j.1) (l2.split _ hs j.1)
    have e : (open Classical in if j.1 = atO w then d else -d) = shift 𝔉 (atO w) d 0 j := by simp [shift]
    rw [e] at ri
    obtain ⟨θ, hθ, -, hb⟩ := hF k (2 * n + 1) (τ σ) j.1.1 (by omega) l1.unit
    have : Nonempty ((𝔉 j.1).β.B j.2) := let ⟨a, ha⟩ := (𝔉 j.1).β.surj j.2; ⟨⟨a, ha⟩⟩
    have hc : Fintype.card ((𝔉 j.1).β.B j.2) < 2 * n + 1 :=
      lt_of_le_of_lt ((Fintype.card_subtype_le _).trans (Fintype.card_fin n).le) (by omega)
    have i1 := f1 j.1.1 (𝔉 j.1).β j.2 ((𝔉 j.1).δ j.2)
    have i2 := f2 j.1.1 (𝔉 j.1).β j.2 ((𝔉 j.1).δ j.2)
    rw [hψ] at i1 i2
    exact localFactors_twist_det hL (by omega) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ _) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ _) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS _ _ (by omega)) hθ hb _ ri hc
      _ _ _ i1 i2
  refine ⟨?_, ?_⟩
  · simp only [gN, eps, iL]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [(key j).2.2, hsh y j, show y j + 1 / 2 + shift 𝔉 (atO w) d 0 j = y j + shift 𝔉 (atO w) d 0 j + 1 / 2 by ring]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [(key j).1, sh_eval, hsh y j, show y j + 1 / 2 + shift 𝔉 (atO w) d 0 j = y j + shift 𝔉 (atO w) d 0 j + 1 / 2 by ring]
  · simp only [gD, iLd]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [(key j).2.1, sh_eval, hsh y j, show 1 / 2 - y j + -shift 𝔉 (atO w) d 0 j = 1 / 2 - (y j + shift 𝔉 (atO w) d 0 j) by ring]
end UnitaryLift
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.Xp
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Ex (IsComplexConjugateRep cj isComplexConjugateRep_conj toC ofC exists_conjSemilinear_piTensorProduct_map ind_map)
open AutomorphicRepresentationsGL.Red (du th)
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open Polynomial
variable {x : Pt} {ψ : AddChar x.K Circle} {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}
theorem tr' {H : Type} [Group H] {a b c : Rp H} (h : IsIsomorphicRep a b) (k : IsIsomorphicRep b c) : IsIsomorphicRep a c :=
  let ⟨e, p⟩ := h; let ⟨f, q⟩ := k; ⟨e.trans f, fun g y => by simp [p, q]⟩
theorem isDual_conj_of_invariant_form {H : Type} [Group H] (ρ : Rp H) [Nontrivial ρ.Y] (B : ρ.Y →ₗ⋆[ℂ] ρ.Y →ₗ[ℂ] ℂ) (pd : ∀ z, B z z = 0 → z = 0)
    (inv : ∀ g y y', B (ρ.π g y) (ρ.π g y') = B y y') : IsDual ρ (cj ρ) :=
  ⟨(B.comp (ofC _)).flip, fun z => by
    obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
    exact hy (pd y (LinearMap.congr_fun (LinearMap.congr_fun z y) y)), fun h a b => inv h b a⟩
theorem repIso_of_conj_of_conj {H : Type} [Group H] {a b c : Rp H} (h : IsComplexConjugateRep a b) (k : IsComplexConjugateRep a c) : IsIsomorphicRep b c := by
  obtain ⟨e, d, p, q, r⟩ := h
  obtain ⟨e', d', p', q', r'⟩ := k
  have r2 : ∀ g y, d (b.π g y) = a.π g (d y) := fun g y => by
    conv_lhs => rw [← q y, ← r, p]
  exact ⟨LinearEquiv.ofLinear (e'.comp d) (e.comp d') (LinearMap.ext fun y => by simp [p, q, p', q'])
    (LinearMap.ext fun y => by simp [p, q, p', q']), fun g y => by simp [r2, r']⟩
theorem conj_parabolicInduction {β : SymplecticTransfer.Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} (h : ∀ i, IsComplexConjugateRep (π i) (π' i)) :
    IsComplexConjugateRep (parabolicProduct β π) (parabolicProduct β π') := by
  choose e d a b c using h
  obtain ⟨E, hE⟩ := exists_conjSemilinear_piTensorProduct_map e
  obtain ⟨D, hD⟩ := exists_conjSemilinear_piTensorProduct_map d
  have c2 : ∀ i g y, d i ((π' i).π g y) = (π i).π g (d i y) := fun i g y => by
    conv_lhs => rw [← b i y, ← c, a]
  have DE : ∀ y, D (E y) = y := fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a y => simp only [LinearMap.map_smulₛₗ, *, Complex.conj_conj]
    | add x y a b => simp only [map_add, a, b]
  have ED : ∀ y, E (D y) = y := fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a y => simp only [LinearMap.map_smulₛₗ, *, Complex.conj_conj]
    | add x y a b => simp only [map_add, a, b]
  refine ⟨⟨⟨fun f => ⟨E ∘ f.1, ind_map e c hE f.2⟩, fun f g => Subtype.ext (funext fun y => map_add E _ _)⟩,
      fun z f => Subtype.ext (funext fun y => E.map_smulₛₗ _ _)⟩,
    ⟨⟨fun f => ⟨D ∘ f.1, ind_map d c2 hD f.2⟩, fun f g => Subtype.ext (funext fun y => map_add D _ _)⟩,
      fun z f => Subtype.ext (funext fun y => D.map_smulₛₗ _ _)⟩,
    fun f => Subtype.ext (funext fun y => DE _), fun f => Subtype.ext (funext fun y => ED _), fun g f => rfl⟩
theorem sq_dual (δ : SymplecticTransfer.SqInt x.v ι) [Nonempty ι] : IsDual (AutomorphicComparison.squareIntegrableRep δ) (cj (AutomorphicComparison.squareIntegrableRep δ)) :=
  have : Nontrivial (AutomorphicComparison.squareIntegrableRep δ).Y := (AutomorphicComparison.sq_good δ).2.1
  isDual_conj_of_invariant_form (AutomorphicComparison.squareIntegrableRep δ) δ.ip (fun z h => by_contra fun k => by
    have := δ.ip_pos z k; simp [show δ.ip z z = 0 from h] at this) δ.ip_inv
theorem tw0 {ρ : Rp (GLv ι x.v)} : IsIsomorphicRep (ρ.tw (((0 : ℝ) : ℂ))) ρ := ⟨.refl _ _, fun g y => by
  show ((‖g.val.det‖ : ℂ) ^ (((0 : ℝ) : ℂ))) • ρ.π g y = ρ.π g y
  simp⟩
theorem inDomain_conjugate {ρ : Rp (GLv ι x.v)} {t : ℝ} [Nonempty ι] (h : InD ρ t) : InD (cj ρ) t := by
  obtain ⟨δ, i⟩ := h
  have g := AutomorphicComparison.sq_good δ
  obtain ⟨δ', i'⟩ := LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_dual g ((isComplexConjugateRep_conj _).good g) (sq_dual δ) (squareIntegrableRep_mem_discrete δ)
  have a : IsIsomorphicRep (cj ρ) ((cj (AutomorphicComparison.squareIntegrableRep δ)).tw t) := repIso_of_conj_of_conj (isComplexConjugateRep_conj ρ) (((isComplexConjugateRep_conj _).tw t).iso i)
  have i2 : IsIsomorphicRep (cj (AutomorphicComparison.squareIntegrableRep δ)) (AutomorphicComparison.squareIntegrableRep δ') := by
    simp only [neg_zero] at i'
    exact tr' i' tw0
  exact ⟨δ', tr' a (AutomorphicRepresentationsGL.ZelevinskyClassification.iso_tw _ i2)⟩
theorem expo_of_isSeg_of_inD {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} {k : ℕ} {t : ℝ} (h : IsSeg σ k Δ) (i : InD Δ t) :
    HasCentralExponent₄ σ t := by
  have s := h.1
  obtain ⟨e, ce⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_isCentralExponent s.2.1
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 s.1.ne'
  have hc := LocalHarmonicAnalysis.SquareIntegrableExponents.hc_cusp (c := e / m) (n := m) s.1 (Red.cusp_fin s.2.2) s.2.1
    (by rw [mul_div_cancel₀ _ m0]; exact LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.2 ce) ((1 : ℕ) : ℝ)
  have i1 := LocalHarmonicAnalysis.DescendingProductExponents.hc_d s.1 one_pos s.2.1 hc
  have ex : HasCentralExponent₄ σ (e / m) := fun ω c z => by simpa using AutomorphicRepresentationsGL.ZelevinskyClassification.d_cc s.2.1 c i1 z
  have d := (LocalHarmonicAnalysis.DescendingProductExponents.segD x _ m k σ Δ (e / m) h ex).2
  have : Nonempty (Fin n) := ⟨⟨0, LocalHarmonicAnalysis.DescendingProductExponents.seg_pos h⟩⟩
  rw [← (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ i).2, (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ d).2]
  exact ex
theorem inDomain_dual_neg {ρ : Rp (GLv ι x.v)} {t : ℝ} [Nonempty ι] (h : InD ρ t) : InD (du ρ) (-t) := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  obtain ⟨c, k, n, m, Δ, σ, s, e, -⟩ := (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ h).1
  have hΔ : InD Δ t := let ⟨f, i⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e.symm; LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso f i h
  obtain ⟨-, ρ', d, D⟩ := LocalHarmonicAnalysis.DescendingProductExponents.seg_dual s
  have h' := LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_dual s.2.1 D.1 d hΔ
  have i := LocalHarmonicAnalysis.DescendingProductExponents.gelfand_kazhdan_of_generic_pair G s.2.1 D.1 d (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G hΔ) (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G h')
  refine LocalHarmonicAnalysis.LinkedSegments.IsEssSquareIntegrableClass.any ⟨_, ρ', ?_, h'⟩
  rw [← LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i, AutomorphicRepresentationsGL.Red.th, LocalHarmonicAnalysis.ClassTwistDual.cl_rx', ← LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_cl, e, LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_cl]
theorem gen_of_inD (G : GoodPsi x ψ) {ρ : Rp (GLv (Fin n) x.v)} {t : ℝ} (h : InD ρ t) : AutomorphicRepresentationsGL.Generic ρ ψ :=
  Red.gen_iff.2 (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G h)
theorem pole_sq (G : GoodPsi x ψ) (hm : 0 < m) (δ : SymplecticTransfer.SqInt x.v (Fin m)) {Q : ℂ[X]}
    (L : LL (AutomorphicComparison.squareIntegrableRep δ) (cj (AutomorphicComparison.squareIntegrableRep δ)) ψ Q) : Q.eval 1 = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨Δ, s⟩ := LocalHarmonicAnalysis.LinkedSegments.sq_seg (LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂) hm δ
  have g := AutomorphicComparison.sq_good δ
  have g' := (isComplexConjugateRep_conj (AutomorphicComparison.squareIntegrableRep δ)).good g
  have i0 : InD (AutomorphicComparison.squareIntegrableRep δ) 0 := squareIntegrableRep_mem_discrete δ
  have ic : InD (cj (AutomorphicComparison.squareIntegrableRep δ)) 0 := inDomain_conjugate i0
  have ex := expo_of_isSeg_of_inD s i0
  obtain ⟨hn, ρ', d, D⟩ := LocalHarmonicAnalysis.DescendingProductExponents.seg_dual s
  have s' := (LocalHarmonicAnalysis.DescendingProductExponents.segmentDescendingSubmodule_holds x _ _ _ _ ρ' 0 (LocalHarmonicAnalysis.DescendingProductExponents.supercuspidal_dual s.1)).2 ⟨hn, D⟩
  have h' := LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_dual s.2.1 D.1 d i0
  rw [neg_zero] at h'
  have ex' := expo_of_isSeg_of_inD s' h'
  have a1 := LocalHarmonicAnalysis.DescendingProductExponents.gelfand_kazhdan_of_generic_pair G g g' (sq_dual δ) (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G i0) (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G ic)
  have a2 := LocalHarmonicAnalysis.DescendingProductExponents.gelfand_kazhdan_of_generic_pair G g D.1 d (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G i0) (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G h')
  have ia : IsIsomorphicRep (cj (AutomorphicComparison.squareIntegrableRep δ)) ρ' := tr' (repIso_symm₈ a1) a2
  have c := s.1
  have cu := isGenericCuspidal_of_supercuspidal G c
  obtain ⟨R, _, _, E⟩ := MirabolicRankinSelberg.exists_LE _ _ ψ c.1 c.1 c.2.1 cu.th.2.1 G.1 G.2 cu.2.2.2 cu.th.2.2.2
  have M := (lPolynomial_of_lEpsilonFactors G.1 G.2 c.2.1.1 cu.th.2.1.1 E).1
  have R1 := cusp_pole G.1 G.2 cu (Ld.sc_unit c G.1 G.2).2 M
  have M' : IsReindexedLPolynomial Δ.σ (du Δ.σ) ψ R := (lPolynomial_reindex_iff (.refl _) Fin.revPerm).1 (by rw [reindex_refl_rep]; exact M)
  have M2 : LL Δ.σ (du Δ.σ) ψ R := by
    have := (lPolynomial_reindex_iff (.refl _) (.refl _)).2 M'
    rwa [reindex_refl_rep, reindex_refl_rep] at this
  have M3 : LL Δ.σ ((du Δ.σ).tw ((0 : ℝ) : ℂ)) ψ R :=
    (LL_congr_of_Wh_eq (fun _ => rfl) (unitaryFlagCoordinates_eq_of_iso (Red.good_dual₂ c.2.1) (repIso_symm₈ tw0))).1 M2
  have L' : LL (AutomorphicComparison.squareIntegrableRep δ) ρ' ψ Q := (LL_congr_of_Wh_eq (fun _ => rfl) (unitaryFlagCoordinates_eq_of_iso g' ia)).1 L
  have J := LocalHarmonicAnalysis.j82 x _ _ _ _ Δ.σ ((du Δ.σ).tw ((0 : ℝ) : ℂ)) Δ.k Δ.k _ _ ψ Q R G s s' ex ex'
    ((LF_iff_LL G.1 G.2 g.1 D.1.1).2 L') ((LF_iff_LL G.1 G.2 c.2.1.1 s'.1.2.1.1).2 M3) 0
  have z : evq x.v Q 0 = 0 := by
    rw [J]
    refine Finset.prod_eq_zero (i := Δ.k) (by simp) ?_
    have : (0 : ℂ) + ((Δ.k + Δ.k : ℂ) / 2 - Δ.k) = 0 := by ring
    rw [this]; simpa [evq] using R1
  simpa [evq] using z
theorem pole_blk (G : GoodPsi x ψ) [Nonempty ι] {D : Rp (GLv ι x.v)} {s : ℝ} (h : InD D s) {Q : ℂ[X]}
    (L : IsReindexedLPolynomial D (cj D) ψ Q) : Q.eval ((SymplecticTransfer.qv x.v : ℂ) ^ ((2 * s : ℝ) : ℂ)) = 0 := by
  have h0 : InD (reindexToFin D) s := LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso (Fintype.equivFin ι).symm (repIso_refl₂ _) h
  obtain ⟨δ, i⟩ := h0
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  have : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0, hm⟩⟩
  have g := AutomorphicComparison.sq_good δ
  have g' := (isComplexConjugateRep_conj (AutomorphicComparison.squareIntegrableRep δ)).good g
  have i0 : InD (AutomorphicComparison.squareIntegrableRep δ) 0 := squareIntegrableRep_mem_discrete δ
  have ic : InD (cj (AutomorphicComparison.squareIntegrableRep δ)) 0 := inDomain_conjugate i0
  have gf : (reindexToFin D).Good := LocalHarmonicAnalysis.GeometricLemma.good_d ⟨δ, i⟩
  have gc : (cj (reindexToFin D)).Good := (isComplexConjugateRep_conj _).good gf
  have ia : IsIsomorphicRep (cj (reindexToFin D)) ((cj (AutomorphicComparison.squareIntegrableRep δ)).tw s) := repIso_of_conj_of_conj (isComplexConjugateRep_conj _) (((isComplexConjugateRep_conj _).tw s).iso i)
  have L2 : LL ((AutomorphicComparison.squareIntegrableRep δ).tw s) ((cj (AutomorphicComparison.squareIntegrableRep δ)).tw s) ψ Q :=
    (LL_congr_of_Wh_eq (unitaryFlagCoordinates_eq_of_iso gf i) (unitaryFlagCoordinates_eq_of_iso gc ia)).1 L
  obtain ⟨Q', _, _, E⟩ := MirabolicRankinSelberg.exists_LE _ _ ψ hm hm g g' G.1 G.2 (gen_of_inD G i0) (gen_of_inD G ic)
  have M := (lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 g'.1 E).1
  have l := lb_of G g g' (.refl _) (.refl _) (s : ℂ) (s : ℂ) (isReindexedLPolynomial_of_lPolynomial M)
  have l2 := (lPolynomial_reindex_iff (.refl _) (.refl _)).2 l
  rw [reindex_refl_rep, reindex_refl_rep, reindex_refl_rep, reindex_refl_rep] at l2
  rw [L2.uniq l2, Ld.sh]
  have p := pole_sq G hm δ M
  simp only [eval_comp, eval_mul, eval_C, eval_X]
  rw [← Complex.cpow_add _ _ (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne')]
  have : -((s : ℂ) + s) + ((2 * s : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [this, Complex.cpow_zero]; exact p
end UnitaryLift.Xp
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.Xp
section
open LocalHarmonicAnalysis AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ex WeilDeligneTheory SymmetricPowerDeduction.Loc LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ms
open AutomorphicComparison (Rp GLv)
theorem no_root (x : Pt) {n : ℕ} {ρ : Rp (GLv (Fin (n + 1)) x.v)} (g : ρ.Good) (u : Un ρ.π) {ψ} (gp : GoodPsi x ψ)
    (gn : AutomorphicRepresentationsGL.Generic ρ ψ) {P Pd ε} (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (cj ρ) ψ P Pd ε) {s : ℂ} (hs : 1 ≤ s.re) :
    P.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) ≠ 0 := by
  have g' := (isComplexConjugateRep_conj ρ).good g
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic gp.1 gp.2 g gn
  have S' : WhittakerFunctionalData (cj ρ).π ψ⁻¹ ((starRingEnd ℂ).toSemilinearMap.comp (Λ.comp (ofC ρ.Y) : _ →ₛₗ[starRingEnd ℂ] _)) :=
    ⟨cont_inv gp.1, inv_ne_one.2 gp.2, g'.1, g'.2, fun a ha y => by
      show starRingEnd ℂ (Λ (ρ.π a y)) = _ * starRingEnd ℂ (Λ y)
      rw [S.w a ha, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj], fun z => S.ne (LinearMap.ext fun y =>
        (map_eq_zero (starRingEnd ℂ)).1 (LinearMap.congr_fun z y))⟩
  obtain ⟨B, p, pd, inv⟩ := id u
  have u' : Un (cj ρ).π := ⟨LinearMap.mk₂'ₛₗ _ _ (fun a b => B (ofC _ b) (ofC _ a)) (by simp) (by simp) (by simp) (by simp),
    ⟨fun a b => p.symm _ _, fun a => p.pos _⟩, pd, fun h a b => inv h b a⟩
  rcases h with h | h | ⟨_, h, -⟩
  · exact absurd h.1 (lt_irrefl _)
  · exact absurd h.1 (lt_irrefl _)
  refine no_pole h ?_ hs
  rintro _ ⟨_, a, _, b, Φ, c, rfl⟩
  obtain ⟨y, rfl⟩ := S.wh.1 a
  obtain ⟨y', rfl⟩ := S'.wh.1 b
  exact psi_hol S S' u u' y y' ⟨Φ, c⟩
end
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Ex (IsComplexConjugateRep cj isComplexConjugateRep_conj toC ofC exists_conjSemilinear_piTensorProduct_map ind_map)
open AutomorphicRepresentationsGL.Red (du th)
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open Polynomial
variable {x : Pt} {ψ : AddChar x.K Circle} {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}
theorem tempered_d [Nonempty ι] {ρ : Rp (GLv ι x.v)} {t : ℝ} (h : InD ρ t) : SatisfiesTemperedBound ρ t := by
  obtain ⟨d, e⟩ := LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ h
  simpa [e] using (LocalHarmonicAnalysis.GeometricLemma.IsSegmentClass.tc d).2.1
theorem genericBlock_d (G : GoodPsi x ψ) {β : SymplecticTransfer.Blocks n} {τ : ∀ i, Rp (GLv (β.B i) x.v)} {t : Fin β.r → ℝ} (h : ∀ i, InD (τ i) (t i)) :
    HasIrreducibleGenericBlocks τ ψ := fun i => ⟨LocalHarmonicAnalysis.GeometricLemma.good_d (h i),
  gen_of_inD G (LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso (Fintype.equivFin _).symm (repIso_refl₂ _) (h i))⟩
theorem low (G : GoodPsi x ψ) {N : ℕ} (hN : 0 < N) {ρ : Rp (GLv (Fin N) x.v)} (g : ρ.Good) (u : LocalHarmonicAnalysis.Ms.Un ρ.π)
    (gen : AutomorphicRepresentationsGL.Generic ρ ψ) {β : SymplecticTransfer.Blocks N} {D : ∀ i, Rp (GLv (β.B i) x.v)} {s : Fin β.r → ℝ} (an : Antitone s)
    (hD : ∀ i, InD (D i) (s i)) (iso : AutomorphicRepresentationsGL.IsIsomorphicRep (parabolicProduct β D) ρ) (i) : -(1 / 2) < s i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have ne : ∀ i, Nonempty (β.B i) := fun i => Fintype.card_pos_iff.1 (card_B i)
  have hD' : ∀ i, InD (cj (D i)) (s i) := fun i => by have := ne i; exact inDomain_conjugate (hD i)
  have gb := genericBlock_d G hD
  have gb' := genericBlock_d G hD'
  have T : ∀ i, SatisfiesTemperedBound (D i) (s i) := fun i => by have := ne i; exact tempered_d (hD i)
  have T' : ∀ i, SatisfiesTemperedBound (cj (D i)) (s i) := fun i => by have := ne i; exact tempered_d (hD' i)
  have cn : IsComplexConjugateRep (parabolicProduct β D) (parabolicProduct β fun i => cj (D i)) := conj_parabolicInduction fun i => isComplexConjugateRep_conj _
  have i2 : AutomorphicRepresentationsGL.IsIsomorphicRep (parabolicProduct β fun i => cj (D i)) (cj ρ) := repIso_of_conj_of_conj cn ((isComplexConjugateRep_conj ρ).iso iso)
  have gI : (parabolicProduct β D).Good := AutomorphicRepresentationsGL.CM.good_iso iso g
  have gC : (cj ρ).Good := (isComplexConjugateRep_conj ρ).good g
  have gI' : (parabolicProduct β fun i => cj (D i)).Good := AutomorphicRepresentationsGL.CM.good_iso i2 gC
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE hN hN (gb.wt G) (gb'.wt G)
  have L1 := (lPolynomial_of_lEpsilonFactors G.1 G.2 gI.1 gI'.1 L).1
  have L2 := (UnitaryLift.le_iso gI gI' iso i2).1 L
  choose Q Qd q qd using exists_isReindexedLPolynomial_and_dual G gb gb'
  have e := inducedLFactorMultiplicative_of_gamma j31 G _ _ _ β β D (fun i => cj (D i)) s s Q P rfl hN hN gb gb' an an T T' q L1
  have z : P.eval ((SymplecticTransfer.qv x.v : ℂ) ^ ((2 * s i : ℝ) : ℂ)) = 0 := by
    have := ne i
    rw [e, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    exact pole_blk G (hD i) (q i i)
  by_contra! c
  refine no_root x g u G gen L2 (s := ((-(2 * s i) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith) ?_
  rw [show -(((-(2 * s i) : ℝ)) : ℂ) = ((2 * s i : ℝ) : ℂ) by push_cast; ring]
  exact z
end UnitaryLift.Xp
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.Xp
open AutomorphicRepresentationsGL WeilDeligneTheory LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl dm dm_class_eq_card cl_eq Dat)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (card_B reindex_reindex_symm₂ invariantSubrepresentation_eq)
theorem sort_of {x : Pt} {N : ℕ} {ρ : Rp (GLv (Fin N) x.v)} (g : ρ.Good)
    {β : SymplecticTransfer.Blocks N} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v} (hq : IsSegmentQuotientFamily β π Δ)
    (hu : ∀ i j, ¬ (Δ i).Linked (Δ j)) (iso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct β π) ρ) {t : Fin β.r → ℝ}
    (ht : ∀ i, InD (π i) (t i)) :
    ∃ (β' : SymplecticTransfer.Blocks N) (D : ∀ j, Rp (GLv (β'.B j) x.v)) (s : Fin β'.r → ℝ), Antitone s ∧ (∀ i, ∃ j, s j = t i) ∧
      (∀ j, InD (D j) (s j)) ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (parabolicProduct β' D) ρ := by
  have gπ : ∀ i, (π i).Good := fun i => reindex_reindex_symm₂ (Fintype.equivFin _) (π i) ▸ Lc.good_reidx _ (hq i).2.1
  have nxe : ∀ i, LocalHarmonicAnalysis.GeometricLemma.nx (cl (π i)) = t i := fun i => by
    have : Nonempty (β.B i) := Fintype.card_pos_iff.1 (card_B i)
    exact (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ (ht i)).2
  set L : List (Cl x) := List.ofFn fun i => cl (π i) with hL
  set L' := L.mergeSort fun a b => decide (LocalHarmonicAnalysis.GeometricLemma.nx b ≤ LocalHarmonicAnalysis.GeometricLemma.nx a) with hL'
  have hp : L'.Perm L := List.mergeSort_perm L _
  have hs := List.pairwise_mergeSort (le := fun a b => decide (LocalHarmonicAnalysis.GeometricLemma.nx b ≤ LocalHarmonicAnalysis.GeometricLemma.nx a))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at h h' ⊢; linarith)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) L
  have dpos : ∀ a ∈ L', 0 < dm a := fun a m => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 m)
    rw [dm_class_eq_card (gπ i)]; exact card_B i
  have hsum : (L'.map dm).sum = N := by
    rw [(hp.map dm).sum_eq, hL, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, dm_class_eq_card (gπ _)]
    exact LPolynomialDegreeBound.sum_card_B β
  obtain ⟨β', π', d'⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat dpos hsum
  have d : Dat β π L := ⟨gπ, rfl⟩
  obtain ⟨s, ps⟩ := (LocalHarmonicAnalysis.GeometricLemma.exists_blockPerm_iff_perm d d').2 hp.symm
  have mem : ∀ j, ∃ i, cl (π i) = cl (π' j) := fun j => List.mem_ofFn.1 (hp.mem_iff.1 (d'.mem j))
  choose ι hι using mem
  have hD : ∀ j, InD (π' j) (t (ι j)) := fun j =>
    let ⟨f, i⟩ := cl_eq.1 (hι j); LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso f i (ht (ι j))
  choose δ' hδ' using hD
  set Dt : ∀ j, Rp (GLv (β'.B j) x.v) := fun j => (AutomorphicComparison.squareIntegrableRep (δ' j)).tw (t (ι j)) with hDt
  have q' : IsSegmentQuotientFamily β' Dt (fun j => Δ (ι j)) := fun j =>
    LocalHarmonicAnalysis.LinkedSegments.seg_cl (hq (ι j)) ((LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _).trans ((hι j).trans (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (hδ' j))))
  have irr := LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x N β' Dt _ q' (fun i j => hu _ _)
  have irr0 := LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x N β π Δ hq hu
  have le1 := LocalHarmonicAnalysis.ClassTwistDual.comm_all x N β β' π π' Δ s hq hu ps
  have le2 : Lc.EmbedsEquivariantly₂ (AutomorphicComparison.ParabolicInducedSpace β' π' 0) (AutomorphicComparison.ParabolicInducedSpace β' Dt 0) := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.le_iso hδ'
  obtain ⟨-, hQ⟩ := Lc.EmbedsEquivariantly₂.irr (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) irr0.1 irr (le_trans' le1 le2)
  have q1 := hQ ρ (Lc.quo_iso (AutomorphicComparison.quo_self _) iso)
  have : Nontrivial ρ.Y := g.2.1
  have I := irr_iso (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) irr q1
  refine ⟨β', Dt, fun j => t (ι j), fun j j' hjj => ?_, fun i => ?_, fun j => ⟨δ' j, repIso_refl₂ _⟩, I⟩
  · show t (ι j') ≤ t (ι j)
    rcases hjj.lt_or_eq with h | rfl
    · have hs' : (List.ofFn fun j => cl (π' j)).Pairwise
          (fun a b => decide (LocalHarmonicAnalysis.GeometricLemma.nx b ≤ LocalHarmonicAnalysis.GeometricLemma.nx a)) := d'.2 ▸ hs
      have := List.pairwise_ofFn.1 hs' (i := j) (j := j') h
      simp only [decide_eq_true_eq] at this
      rw [← nxe, ← nxe, hι, hι]; exact this
    · exact le_rfl
  · have m : cl (π i) ∈ L' := hp.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [← d'.2] at m
    obtain ⟨j, e⟩ := List.mem_ofFn.1 m
    exact ⟨j, by show t (ι j) = t i; rw [← nxe, ← nxe, hι, e]⟩
end UnitaryLift.Xp
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift
open AutomorphicRepresentationsGL WeilDeligneTheory LPolynomialDegreeBound Xp
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red (th rv rπ)
theorem abs_segment_exponent_lt_half (x : WeilDeligneTheory.Pt) {N : ℕ} (hN : 0 < N) {ρ : Rp (GLv (Fin N) x.v)} (g : ρ.Good) (u : LocalHarmonicAnalysis.Ms.Un ρ.π) {ψ}
    (G : GoodPsi x ψ) (gen : AutomorphicRepresentationsGL.Generic ρ ψ) {β : SymplecticTransfer.Blocks N} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v}
    (hq : AutomorphicRepresentationsGL.IsSegmentQuotientFamily β π Δ) (hu : ∀ i j, ¬ (Δ i).Linked (Δ j)) (iso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct β π) ρ) (i) (t : ℝ)
    (ht : AutomorphicRepresentationsGL.HasCentralExponent₄ (Δ i).σ t) : |t| < 1 / 2 := by
  have h0 : ∀ i, ∃ t : ℝ, HasCentralExponent₄ (Δ i).σ t ∧ InD (π i) t := fun i => by
    have : Nonempty (β.B i) := Fintype.card_pos_iff.1 (LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i)
    exact seg_data (hq i)
  choose t0 h0 using h0
  have s := (hq i).1
  have te : t = t0 i := mul_left_cancel₀ (Nat.cast_ne_zero.2 s.1.ne')
    ((LocalHarmonicAnalysis.DescendingProductExponents.CE_of_expo s.2.1 ht).uniq s.2.1 (LocalHarmonicAnalysis.DescendingProductExponents.CE_of_expo s.2.1 (h0 i).1))
  obtain ⟨β', D, s', an, hs, hD, I⟩ := sort_of g hq hu iso fun i => (h0 i).2
  obtain ⟨j, e⟩ := hs i
  rw [te, ← e, abs_lt]
  have ne : ∀ j, Nonempty (β'.B j) := fun i => Fintype.card_pos_iff.1 (LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i)
  have gth := good_th g
  obtain ⟨B, p, pd, inv⟩ := id u
  have uth : LocalHarmonicAnalysis.Ms.Un (th ρ).π := ⟨B, p, pd, fun h a b => inv _ a b⟩
  have gen' : AutomorphicRepresentationsGL.Generic (th ρ) ψ := inv_inv ψ ▸ Ld.gen_inv' (Ld.gen_th gen)
  have I' : AutomorphicRepresentationsGL.IsIsomorphicRep (parabolicProduct (rv β') (rπ D)) (th ρ) := tr' (repIso_symm₈ LocalHarmonicAnalysis.WhittakerTypeLFactors.iso_th) (rIso_th_of_rIso I)
  have an' : Antitone fun k : Fin (rv β').r => -s' (Fin.rev k) := fun a b l => neg_le_neg (an (Fin.rev_le_rev.2 l))
  have hD' : ∀ k : Fin (rv β').r, InD (rπ D k) (-s' (Fin.rev k)) := fun k => by
    have := ne (Fin.rev k)
    exact LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso _ (repIso_refl₂ _) (inDomain_dual_neg (hD _))
  have a := low G hN g u gen an hD I j
  have b := low G hN gth uth gen' an' hD' I' (Fin.rev j)
  simp only [Fin.rev_rev] at b
  constructor <;> linarith
theorem tFam' (hS : RankinSelbergTheory.Sha) : UnitaryCuspFamilyBoundExists := by
  intro k _ N π w hN u
  obtain ⟨g, gen⟩ := hS k N π w (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w)
  have G : GoodPsi (WeilDeligneTheory.ptV k w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) := ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w⟩
  obtain ⟨β, π', Δ, hq, hu, iso⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ (WeilDeligneTheory.ptV k w) N (π.loc w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN g G gen
  have ht : ∀ i, ∃ t : ℝ, HasCentralExponent₄ (Δ i).σ t ∧ InD (π' i) t := fun i => by
    have : Nonempty (β.B i) := Fintype.card_pos_iff.1 (LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i)
    exact seg_data (hq i)
  choose t ht using ht
  have bd := fun i => abs_segment_exponent_lt_half (WeilDeligneTheory.ptV k w) hN g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc u (LocalHarmonicAnalysis.locAll.1 k N π w).1) G gen hq hu iso i (t i) (ht i).1
  obtain ⟨𝔣, s, sa, hs, s0, I⟩ := fam_of g hq hu iso (fun i => (ht i).2) (centralExponent_loc_zero_of_unitary π w u)
  obtain ⟨θ, h1, h2, h3⟩ := common_bd s fun j => let ⟨i, e⟩ := hs j; e ▸ bd i
  exact ⟨θ, h1, h2, 𝔣, s, sa, h3, s0, I⟩
end UnitaryLift
end
end
