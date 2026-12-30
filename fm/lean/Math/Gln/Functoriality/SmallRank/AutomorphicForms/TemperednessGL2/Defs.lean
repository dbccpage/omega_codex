import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors
import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality.Ba (InducedArchimedeanData ArchimedeanContinuousParameter ArchimedeanDiscreteParameter gN gD qj pj)
open TotallyRealFunctoriality.InductionCentralCharacter (pE parametersMinusHalfWeight)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
def HasInfinityType₄ (χ : Hecke k) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) : Prop :=
  (∀ w x, (χ.re w x : ℂ) = chR (q.1 w) (p.1 w) x) ∧ ∀ w x, (χ.co w x : ℂ) = chC (q.2 w) (p.2 w) x
def φb (h : k ≤ k') (w : CP k') : k →+* ℂ := w.1.embedding.comp (incl h)
def upL (h : k ≤ k') (q : ArchimedeanDiscreteParameter k) (w : CP k') : ℤ :=
  if c : (InfinitePlace.mk (φb h w)).IsComplex then
    (if φb h w = (InfinitePlace.mk (φb h w)).embedding then q.2 ⟨_, c⟩ else -q.2 ⟨_, c⟩) else 0
def baseChangeComplexParameter (h : k ≤ k') (p : ArchimedeanContinuousParameter k) (w : CP k') : ℂ :=
  if c : (InfinitePlace.mk (φb h w)).IsComplex then p.2 ⟨_, c⟩ else p.1 ⟨_, InfinitePlace.not_isComplex_iff_isReal.1 c⟩
def archimedeanGammaGL2 (L : CP k' → Fin 2 → ℤ) (Z : CP k' → Fin 2 → ℂ) (w : CP k') (l : ℤ) (t : ℝ) (s : ℂ) : ℂ :=
  gC (L w 0 + l) (Z w 0 + t * I) s * gC (L w 1 + l) (Z w 1 + t * I) s
def Up (h : k ≤ k') (π : Cusp k (Fin 2)) (d : InducedArchimedeanData k 2) (L : CP k' → Fin 2 → ℤ) (Z : CP k' → Fin 2 → ℂ) (α : ℝ) : Prop :=
  RankinSelbergTheory.Ind π d.e d.u d.l d.z ∧ 0 ≤ α ∧ α < 1 / 2 ∧ (∀ w i, |(Z w i).re| ≤ α) ∧ ∀ w,
    pE (L w) (Z w) = pE (fun i => upL h (qj d i) w) (fun i => baseChangeComplexParameter h (pj d i) w) ∧
    parametersMinusHalfWeight (L w) (Z w) = parametersMinusHalfWeight (fun i => upL h (qj d i) w) (fun i => baseChangeComplexParameter h (pj d i) w)
def AutomorphicInductionAtInfinity (h : k ≤ k') (τ : Hecke k') (Sg : Cusp k (Fin 2)) (c : AutomorphicTensorProduct.Pl k → ℂ) : Prop :=
  ∀ (χ : Hecke k) (x y : ℂ → ℂ) (x' y' : CF k → ℂ → ℂ), UH χ →
    RankinSelbergTheory.Gam (cf τ.cusp one_pos).f ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)) x y →
    (∀ π' ∈ ({cf Sg two_pos} : Isob k), RankinSelbergTheory.Gam π'.f ((Hecke.one k).cusp.tw χ) (x' π') (y' π')) →
    ∀ s, (∏ᶠ v, c v) * x s * (({cf Sg two_pos} : Isob k).map fun π' => y' π' s).prod =
      (({cf Sg two_pos} : Isob k).map fun π' => x' π' s).prod * y s
end
def InfinityTypeNormComparison : Prop := (∀ (k : Fld) [NumberField k] (χ : Hecke k) q p, HasInfinityType₄ χ q p ↔ ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 p.1 q.2 p.2) ∧
  QuadraticExtensionWithCharacter fun k _ _ _ _ _ _ C => ∀ (χ : Hecke k) q p, HasInfinityType₄ χ q p →
    ∀ w x, ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ).co w x : ℂ) = chC (upL C.le q w) (baseChangeComplexParameter C.le p w) x
def Dat : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (π : Cusp k (Fin 2)), π.Unitary →
  ∃ d L Z α, Up h π d L Z α
def Cen : Prop := ∀ (k : Fld) [NumberField k] (π : Cusp k (Fin 2)) (d : InducedArchimedeanData k 2), π.Unitary → RankinSelbergTheory.Ind π d.e d.u d.l d.z →
  ∃ ω : Hecke k, UH ω ∧ (∀ v, cc (localComponentClass π v) = lch ω v) ∧
    HasInfinityType₄ ω (fun w => d.e w 0 + d.e w 1, fun w => d.l w 0 + d.l w 1) (fun w => d.u w 0 + d.u w 1, fun w => d.z w 0 + d.z w 1)
def Key : Prop := QuadraticExtensionWithCharacter fun k k' _ _ _ _ _ C => ∀ (τ : Hecke k') (Sg : Cusp k (Fin 2)) (c : AutomorphicTensorProduct.Pl k → ℂ) (dS : InducedArchimedeanData k 2) e' t' l r,
  UH τ → Sg.Unitary → AtInf τ e' t' l r → RankinSelbergTheory.Ind Sg dS.e dS.u dS.l dS.z → AutomorphicInductionAtInfinity C.le τ Sg c → ∀ (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k),
  MeromorphicEq (fun s => gN dS q p s / gD dS q p s) fun s => (∏ᶠ v, c v) * ∏ w, gC (l w + upL C.le q w) (r w * I + baseChangeComplexParameter C.le p w) s
def Arch : Prop := QuadraticExtensionWithCharacter fun k k' _ _ _ _ _ C => ∀ (π Sg : Cusp k (Fin 2)) d L Z α (τ : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ) e' t' l r a b,
  π.Unitary → Up C.le π d L Z α → UH τ → Sg.Unitary → AtInf τ e' t' l r → AutomorphicInductionAtInfinity C.le τ Sg c → RankinSelbergTheory.Gam Sg π a b →
  ∀ s : ℂ, α < s.re → s.re < 1 - α → a s = b s * (∏ᶠ v, c v) ^ 2 * ∏ w, archimedeanGammaGL2 L Z w (l w) (r w) s
def Nice : Prop := QuadraticExtensionWithCharacter fun k k' _ _ _ σ _ C => ∀ (π : Cusp k (Fin 2)) d L Z α, π.Unitary → Up C.le π d L Z α →
  (∀ v, ¬ SplitIn C.le v → (π.loc v).Sph) →
  ∀ (v₀ : AutomorphicTensorProduct.Pl k) (w₀ w₀' : AutomorphicTensorProduct.Pl k') (θ : Hecke k'), SplitIn C.le v₀ → (π.loc v₀).Sph →
    und C.le w₀ = v₀ → und C.le w₀' = v₀ → w₀ ≠ w₀' → UH θ → (∀ w z, θ.co w z = 1) →
    (∀ z, lch θ w₀ ≠ nu (ptV k' w₀) z) →
    (∀ z, lch θ w₀' ≠ nu (ptV k' w₀') z) → (∀ μ : Hecke k', UH μ → μ.Unr w₀ → μ.Unr w₀' →
      cf ((θ.hmul μ).cusp.cj σ) one_pos ≠ cf (θ.hmul μ).cusp one_pos) →
    ∀ φ : CD {w₀, w₀'} 2, φ.D = TwistedBaseChangeLocalDatum C.le π θ → ∃ x₀, Nice2 φ α x₀ (fun _ _ _ _ => 1) (archimedeanGammaGL2 L Z)
def QuadraticBaseChangeGL2Exists : Prop := QuadraticExtensionWithCharacter fun k _ _ _ _ _ _ C => ∀ π : Cusp k (Fin 2), π.Unitary →
  (∀ v, ¬ SplitIn C.le v → (π.loc v).Sph) → HasBaseChange C.le {cf π two_pos}
def C3two : Prop := ∀ (F : Fld) [NumberField F] (π : UC F), TotallyRealFunctoriality.IsTotallyRealOrCM₂ F → π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π
def AsmKey : Prop := TotallyRealFunctoriality.MbX → InfinityTypeNormComparison → Key
def AsmArch : Prop := TotallyRealFunctoriality.MbX → Key → Arch
def AsmNice : Prop := Arch → Nice
def BaseChangeOfNiceness : Prop := InfinityTypeNormComparison → Dat → Cen → Nice → QuadraticBaseChangeGL2Exists
def AsmTop : Prop := AutomorphicTensorProduct.In → SupercuspidalCorrespondenceExists → TotallyRealFunctoriality.V4 → QuadraticBaseChangeGL2Exists → TotallyRealFunctoriality.SmallExponentRigidity → TotallyRealFunctoriality.InfinitesimalCharInSquare → TensorProductLocalParameters.T4f → TensorProductLocalParameters.T4i → RankinSelbergTheory.ArchimedeanComponentProperty → TensorProductLocalParameters.Del 5 → C3two
end GT.H
