import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.RealGroups.Casimir.DerivativeBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.RealGroups.Casimir.ScalarAction
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
section
open NumberField MeasureTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
section ops
variable {n : ℕ} {H : Type} [Group H]
def eR {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* H) (a b : Fin n) (f : H → ℂ) : H → ℂ :=
  AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.single a b 1) f
def eH (s : ℂ) (j : GL (Fin n) ℂ →* H) (a b : Fin n) (f : H → ℂ) : H → ℂ :=
  (1 / 2 : ℂ) • (AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.single a b 1) f + s • AutomorphicRepresentationsGL.lieDerivativeAlong j (Complex.I • Matrix.single a b 1) f)
def pw (E : Fin n → Fin n → (H → ℂ) → (H → ℂ)) : ℕ → Fin n → Fin n → (H → ℂ) → (H → ℂ)
  | 0, a, b, f => if a = b then f else 0
  | m + 1, a, b, f => ∑ c, E a c (pw E m c b f)
def gelfandInvariantTrace (E : Fin n → Fin n → (H → ℂ) → (H → ℂ)) (m : ℕ) (f : H → ℂ) : H → ℂ := ∑ a, pw E m a a f
end ops
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
open Classical in
def HasGelfandEigenvalues (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (τ : K →+* ℂ) (lam : Multiset ℂ) : Prop :=
  if h : (InfinitePlace.mk τ).IsReal then ∀ m, ∃ (e : Fin n → ℕ) (u : Fin n → ℂ), Finset.univ.val.map u = lam ∧
    ∃ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chR (e i) (u i)), f ≠ 0 ∧ ∃ c : ℂ,
      gelfandInvariantTrace (eR (MonoidHom.id _)) m f = c • f ∧ gelfandInvariantTrace (eR (AutomorphicRepresentationsGL.jR ⟨_, h⟩)) m F = c • F
  else ∀ m, ∃ a : Fin n → ℤ × ℂ,
    (if τ = (InfinitePlace.mk τ).embedding then AutomorphicRepresentationsGL.pz (Finset.univ.val.map a) else AutomorphicRepresentationsGL.antiholomorphicExponents (Finset.univ.val.map a)) = lam ∧
    ∃ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2), f ≠ 0 ∧ ∃ c : ℂ,
      gelfandInvariantTrace (eH (if τ = (InfinitePlace.mk τ).embedding then -Complex.I else Complex.I) (MonoidHom.id _)) m f = c • f ∧
      gelfandInvariantTrace (eH (if τ = (InfinitePlace.mk τ).embedding then -Complex.I else Complex.I)
        (AutomorphicRepresentationsGL.jC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)) m F = c • F
def hR (v : Pl K) (k : ℕ) (φ : SimpleTraceFormula.GF K n → ℂ) (x : SimpleTraceFormula.GF K n) : ℂ :=
  ∑ᶠ c ∈ UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (UnitaryTraceFormula.tk v n k), φ (x * UnitaryTraceFormula.inc v c.out)
def ArchimedeanMaximalCompactSet (K : CharactersWithLocalConditions.Fld) [NumberField K] (r : ℕ) : Set (AutomorphicRepresentationsGL.GA K (Fin r)) :=
  {g | (∀ w, g.1.1 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin r)) ∧ (∀ w, g.1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin r)) ∧ g.2 = 1}
def LocalPrincipalCongruenceSet (v : Pl K) (r e : ℕ) : Set (GLv (Fin r) v) := {g | g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r) ∧
  ∀ a b, ‖g.val a b - (1 : Matrix (Fin r) (Fin r) (Fv K v)) a b‖ ≤ ((SymplecticTransfer.qv v : ℝ) ^ e)⁻¹}
def HasLevelAndArchimedeanTypeBound (e : Pl K → ℕ) {r : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin r)) : Prop := ∃ φ ∈ π.1, φ ≠ 0 ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite (ArchimedeanMaximalCompactSet K r) φ ∧
  ∀ h : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ LocalPrincipalCongruenceSet v r (e v)) →
    ∀ a, φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin r))) = φ a
def Lvl (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) : Prop :=
  (∀ v, IsOpen (J v : Set (GLv (Fin n) v)) ∧ J v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ∧ Set.Finite {v | J v ≠ SymplecticTransfer.IntegralGLSubgroup v (Fin n)}
structure Hyp (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop where
  cont : Continuous F
  ne : ∃ a, F a ≠ 0
  moderateGrowth : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := K) (n := n) F
  linv : ∀ γ a, F (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K (Fin n) γ * a) = F a
  rinv : ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ J v) →
    ∀ a, F (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = F a
  maximalCompactFinite : AutomorphicRepresentationsGL.IsRightTranslationFinite (ArchimedeanMaximalCompactSet K n) F
  smR : ∀ w a, AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => F (a * AutomorphicRepresentationsGL.jR w g)
  smC : ∀ w a, AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => F (a * AutomorphicRepresentationsGL.jC w g)
  orth : ∀ (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) (D : Set (AutomorphicRepresentationsGL.G1 K (Fin n))), μ.IsHaarMeasure →
    SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D μ → ∀ φ : AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ, Continuous φ → (∃ M, ∀ g, ‖φ g‖ ≤ M) →
    (∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n), ∀ g, φ (γ * g) = φ g) → SymplecticTransfer.Cuspidal (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (AutomorphicRepresentationsGL.𝒩 K (Fin n)) φ →
    ∫ g in D, AutomorphicRepresentationsGL.res1 F g * starRingEnd ℂ (φ g) ∂μ = 0
def EigToDat : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ),
  1 ≤ n → Lvl J → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → Hyp J F → (∀ τ, HasGelfandEigenvalues F τ (lam τ)) →
  (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 n, ∀ a : AutomorphicRepresentationsGL.GA K (Fin n), hR v k (fun x => F (a.1, x)) a.2 = c v k * F a) →
  ∃ B : AutomorphicTensorProduct.Isob K, 2 ≤ Multiset.card B ∧ AutomorphicTensorProduct.rank B = n ∧ (∀ τ, (B.bind fun π => π.f.inf τ) = lam τ) ∧
    (∀ v ∈ V, AutomorphicTensorProduct.SphI B v ∧ ∀ k ∈ Finset.Icc 1 n, c v k = UnitaryTraceFormula.ev v n k (AutomorphicTensorProduct.satI B v)) ∧
    (∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → AutomorphicTensorProduct.SphI B v) ∧
    ∀ e : Pl K → ℕ, (∀ v, LocalPrincipalCongruenceSet v n (e v) ⊆ J v) → ∀ π ∈ B, HasLevelAndArchimedeanTypeBound e π.f
def DataFin : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (e : Pl K → ℕ) (lam : (K →+* ℂ) → Multiset ℂ),
  Set.Finite {v | e v ≠ 0} → Set.Finite {B : AutomorphicTensorProduct.Isob K | AutomorphicTensorProduct.rank B = n ∧ (∀ π ∈ B, HasLevelAndArchimedeanTypeBound e π.f) ∧
    ∀ τ, (B.bind fun π => π.f.inf τ) = lam τ}
end TwistedTraceFormula.S
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
def DataComp : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (e : Pl K → ℕ) (C₀ : ℝ),
  Set.Finite {v | e v ≠ 0} → ∃ (𝓕 : Set (AutomorphicTensorProduct.CF K)) (C : ℝ), 𝓕.Finite ∧ (∀ π ∈ 𝓕, AutomorphicRepresentationsGL.Cen π.f.1 0 ∧ HasLevelAndArchimedeanTypeBound e π.f) ∧
    ∀ B : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.rank B = n → (∀ π ∈ B, HasLevelAndArchimedeanTypeBound e π.f) →
      (∀ τ, ∀ x ∈ B.bind (fun π => π.f.inf τ), ‖x‖ ≤ C₀) →
      ∀ π ∈ B, ∃ π₀ ∈ 𝓕, ∃ z : ℂ, ‖z‖ ≤ C ∧ π = AutomorphicTensorProduct.cf (π₀.f.twAbs z) π₀.2
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
abbrev KX (K : CharactersWithLocalConditions.Fld) [NumberField K] (r : ℕ) : Type :=
  (AutomorphicRepresentationsGL.RP K × Fin r × Fin r) ⊕ (AutomorphicRepresentationsGL.CP K × Fin r × Fin r × Bool)
def kx {r : ℕ} (g : AutomorphicRepresentationsGL.GA K (Fin r)) : KX K r → ℝ
  | .inl (w, a, b) => (g.1.1 w).val a b
  | .inr (w, a, b, false) => ((g.1.2 w).val a b).re
  | .inr (w, a, b, true) => ((g.1.2 w).val a b).im
def HasLevelAndKTypeDegree (e : Pl K → ℕ) (d : ℕ) {r : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin r)) : Prop := ∃ φ ∈ π.1, φ ≠ 0 ∧
  (∀ h : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ LocalPrincipalCongruenceSet v r (e v)) →
    ∀ a, φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin r))) = φ a) ∧
  ∀ a, ∃ P : MvPolynomial (KX K r) ℂ, P.totalDegree ≤ d ∧
    ∀ k ∈ ArchimedeanMaximalCompactSet K r, φ (a * k) = MvPolynomial.eval (fun x => (kx k x : ℂ)) P
def DataComp' : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (e : Pl K → ℕ) (d : ℕ) (C₀ : ℝ),
  Set.Finite {v | e v ≠ 0} → ∃ (𝓕 : Set (AutomorphicTensorProduct.CF K)) (C : ℝ), 𝓕.Finite ∧ (∀ π ∈ 𝓕, AutomorphicRepresentationsGL.Cen π.f.1 0 ∧ HasLevelAndKTypeDegree e d π.f) ∧
    ∀ B : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.rank B = n → (∀ π ∈ B, HasLevelAndKTypeDegree e d π.f) →
      (∀ τ, ∀ x ∈ B.bind (fun π => π.f.inf τ), ‖x‖ ≤ C₀) →
      ∀ π ∈ B, ∃ π₀ ∈ 𝓕, ∃ z : ℂ, ‖z‖ ≤ C ∧ π = AutomorphicTensorProduct.cf (π₀.f.twAbs z) π₀.2
end TwistedTraceFormula.S
end
end
section
open NumberField MeasureTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def wtL (β : SymplecticTransfer.Blocks n) : Fin n → ℤ := fun a => -(β.blk a : ℤ)
def UB (K : CharactersWithLocalConditions.Fld) [NumberField K] (β : SymplecticTransfer.Blocks n) : Subgroup (AutomorphicRepresentationsGL.G1 K (Fin n)) :=
  (AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) (wtL β)).subgroupOf (AutomorphicRepresentationsGL.G1 K (Fin n))
def CTz (β : SymplecticTransfer.Blocks n) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop := ∀ (ν : Measure (UB K β)) (E : Set (UB K β)),
  SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K β) ν E → ∀ g, ∫ u in E, AutomorphicRepresentationsGL.res1 F (u.1 * g) ∂ν = 0
def Fine (β β' : SymplecticTransfer.Blocks n) : Prop := β.r < β'.r ∧ ∀ a b, β'.blk a = β'.blk b → β.blk a = β.blk b
def HkE (V : Finset (Pl K)) (c : Pl K → ℕ → ℂ) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop :=
  ∀ v ∈ V, ∀ k ∈ Finset.Icc 1 n, ∀ a : AutomorphicRepresentationsGL.GA K (Fin n), hR v k (fun x => F (a.1, x)) a.2 = c v k * F a
def IsArchimedeanSplitCentral (l : UnitaryConverseTheorem.Lev n) (t : Fin l.β.r → ℝ) (p : AutomorphicRepresentationsGL.GA K (Fin n)) : Prop :=
  (∀ w a b, (p.1.1 w).val a b = if a = b then Real.exp (t (l.β.blk a)) else 0) ∧
  (∀ w a b, (p.1.2 w).val a b = if a = b then ((Real.exp (t (l.β.blk a)) : ℝ) : ℂ) else 0) ∧ p.2 = 1
def halfModulusExponent₃ (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : ℂ :=
  (((∑ j ∈ Finset.univ.filter (i < ·), l.m j : ℕ) : ℂ) - ((∑ j ∈ Finset.univ.filter (· < i), l.m j : ℕ) : ℂ)) / 2
def eA (K : CharactersWithLocalConditions.Fld) [NumberField K] (l : UnitaryConverseTheorem.Lev n) (z : Fin l.β.r → ℂ) (t : Fin l.β.r → ℝ) : ℂ :=
  ∑ i, ((Module.finrank ℚ K : ℂ) * l.m i) * (z i + halfModulusExponent₃ l i) * t i
structure IsInducedRepresentationElement (l : UnitaryConverseTheorem.Lev n) {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) : Prop where
  cont : Continuous Φ
  ne : ∃ a, Φ a ≠ 0
  eqv : ∀ y p a, UnitaryConverseTheorem.HasLeviComponent₂ l y p → Φ (p * a) = R.B.ρ y (Φ a)
  eqvA : ∀ t p a, IsArchimedeanSplitCentral l t p → Φ (p * a) = Complex.exp (eA K l z t) • Φ a
structure Trans {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
    (V : Finset (Pl K)) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → E) : Prop where
  jinv : ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ J v) →
    ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a
  hk : ∀ ℓ : E →L[ℂ] ℂ, HkE V c fun a => ℓ (Φ a)
  arch : ∀ τ (ℓ : E →L[ℂ] ℂ), HasGelfandEigenvalues (fun a => ℓ (Φ a)) τ (lam τ)
  finiteDimensionalCompactTranslates : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n))
  smR : ∀ w a (ℓ : E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g))
  smC : ∀ w a (ℓ : E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g))
def ExistsNonzeroConstantTerm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ), 1 ≤ n → Lvl J → Hyp J F → (∀ τ, HasGelfandEigenvalues F τ (lam τ)) →
  ∃ β : SymplecticTransfer.Blocks n, 2 ≤ β.r ∧ ¬ CTz β F
def CuspidalDataOfConstantTerm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (β : SymplecticTransfer.Blocks n),
  1 ≤ n → Lvl J → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → Hyp J F → (∀ τ, HasGelfandEigenvalues F τ (lam τ)) → HkE V c F →
  2 ≤ β.r → ¬ CTz β F → (∀ β', Fine β β' → CTz β' F) →
  ∃ (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), l.β = β ∧ IsInducedRepresentationElement l z R Φ ∧ Trans J V lam c Φ
def SphericalOfConstantTerm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (v : Pl K), IsInducedRepresentationElement l z R Φ →
  (∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
    (∀ u, u ≠ v → GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a) →
  ∀ i, ((ρ i).loc v).Sph
def SatakeOfConstantTerm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (v : Pl K) (c : ℕ → ℂ), IsInducedRepresentationElement l z R Φ →
  (∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
    (∀ u, u ≠ v → GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a) →
  (∀ k ∈ Finset.Icc 1 n, ∀ (ℓ : R.B.E →L[ℂ] ℂ) a, hR v k (fun x => ℓ (Φ (a.1, x))) a.2 = c k * ℓ (Φ a)) →
  ∀ k ∈ Finset.Icc 1 n, c k = UnitaryTraceFormula.ev v n k (Finset.univ.val.bind fun i =>
    (AutomorphicTensorProduct.sat ((ρ i).loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-z i)))
def InfCharOfConstantTerm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (τ : K →+* ℂ) (lam : Multiset ℂ),
  IsInducedRepresentationElement l z R Φ → FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n)) →
  (∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g))) →
  (∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g))) →
  (∀ ℓ : R.B.E →L[ℂ] ℂ, HasGelfandEigenvalues (fun a => ℓ (Φ a)) τ lam) →
  (Finset.univ.val.bind fun i => ((ρ i).inf τ).map (· + z i)) = lam
def LevelOfConstantTerm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (e : Pl K → ℕ), IsInducedRepresentationElement l z R Φ →
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n)) →
  (∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ LocalPrincipalCongruenceSet v n (e v)) →
    ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a) → ∀ i, HasLevelAndArchimedeanTypeBound e (ρ i)
def TwInf : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (z : ℂ) (τ : K →+* ℂ), 0 < n →
  (π.twAbs z).inf τ = (π.inf τ).map (· + z)
def TwSat : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (z : ℂ) (v : Pl K), 0 < n →
  (π.loc v).Sph → AutomorphicTensorProduct.sat ((π.twAbs z).loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-z))
def TwLvl : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (z : ℂ) (e : Pl K → ℕ),
  HasLevelAndArchimedeanTypeBound e π → HasLevelAndArchimedeanTypeBound e (π.twAbs z)
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
def FinCuspD : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (m : ℕ) (e : Pl K → ℕ) (d : ℕ) (C : ℝ),
  Set.Finite {v | e v ≠ 0} → 0 < m → Set.Finite {π : AutomorphicRepresentationsGL.Cusp K (Fin m) | AutomorphicRepresentationsGL.Cen π.1 0 ∧ HasLevelAndKTypeDegree e d π ∧
    ∀ τ, ∀ x ∈ π.inf τ, ‖x‖ ≤ C}
def TwBd : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (m : ℕ) (C₀ : ℝ), 0 < m → ∃ C : ℝ, ∀ π : AutomorphicRepresentationsGL.Cusp K (Fin m),
  (∀ τ, ∀ x ∈ π.inf τ, ‖x‖ ≤ C₀) → ∃ z : ℂ, ‖z‖ ≤ C ∧ AutomorphicRepresentationsGL.Cen (π.twAbs (-z)).1 0
def TwLvlD : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (m : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin m)) (z : ℂ) (e : Pl K → ℕ) (d : ℕ),
  HasLevelAndKTypeDegree e d π → HasLevelAndKTypeDegree e d (π.twAbs z)
namespace IsobaricInfinityTypes
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
theorem rk_le {B : AutomorphicTensorProduct.Isob K} {π : AutomorphicTensorProduct.CF K} (h : π ∈ B) : π.rk ≤ AutomorphicTensorProduct.rank B :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem AutomorphicTensorProduct.CF.rk h)
theorem back (π : AutomorphicTensorProduct.CF K) (z : ℂ) : π = AutomorphicTensorProduct.cf ((π.f.twAbs (-z)).twAbs z) π.2 := by
  rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_tw, neg_add_cancel, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; rfl
end IsobaricInfinityTypes
open Classical in
theorem dataComp'_of (h1 : FinCuspD) (h2 : TwBd) (t1 : TwInf) (t2 : TwLvlD) : DataComp' := by
  intro K _ n e d C₀ he
  let Cf : ℕ → ℝ := fun m => if h : 0 < m then (h2 K m C₀ h).choose else 0
  let C : ℝ := ∑ m ∈ Finset.range (n + 1), |Cf m|
  let S : ∀ m, Set (AutomorphicRepresentationsGL.Cusp K (Fin m)) := fun m => {π | AutomorphicRepresentationsGL.Cen π.1 0 ∧ HasLevelAndKTypeDegree e d π ∧
    ∀ τ, ∀ x ∈ π.inf τ, ‖x‖ ≤ C₀ + C}
  let U : ℕ → Set (AutomorphicTensorProduct.CF K) := fun m => if h : 0 < m then (fun π => AutomorphicTensorProduct.cf π h) '' S m else ∅
  have hCf : ∀ m, m ≤ n → |Cf m| ≤ C := fun m hm =>
    Finset.single_le_sum (f := fun m => |Cf m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  refine ⟨⋃ m ∈ Finset.range (n + 1), U m, C, ?_, ?_, ?_⟩
  · refine Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => ?_
    by_cases h : 0 < m
    · simp only [U, dif_pos h]; exact (h1 K m e d (C₀ + C) he h).image _
    · simp only [U, dif_neg h]; exact Set.finite_empty
  · intro π hπ
    simp only [Set.mem_iUnion] at hπ
    obtain ⟨m, _, hm⟩ := hπ
    by_cases h : 0 < m
    · simp only [U, dif_pos h] at hm
      obtain ⟨π', hπ', rfl⟩ := hm
      exact ⟨hπ'.1, hπ'.2.1⟩
    · simp only [U, dif_neg h] at hm; exact hm.elim
  · intro B hB hL hI π hπ
    have hr : π.rk ≤ n := hB ▸ IsobaricInfinityTypes.rk_le hπ
    have hx : ∀ τ, ∀ x ∈ π.f.inf τ, ‖x‖ ≤ C₀ := fun τ x hx =>
      hI τ x (Multiset.mem_bind.2 ⟨π, hπ, hx⟩)
    have hc := (h2 K π.rk C₀ π.2).choose_spec π.f hx
    obtain ⟨z, hz, descentField1⟩ := hc
    have hzC : ‖z‖ ≤ C := by
      refine hz.trans ((le_abs_self _).trans (le_of_eq_of_le ?_ (hCf _ hr)))
      simp only [Cf, dif_pos π.2]
    refine ⟨AutomorphicTensorProduct.cf (π.f.twAbs (-z)) π.2, ?_, z, hzC, IsobaricInfinityTypes.back π z⟩
    simp only [Set.mem_iUnion]
    refine ⟨π.rk, Finset.mem_range.2 (Nat.lt_succ_of_le hr), ?_⟩
    simp only [U, dif_pos π.2]
    refine ⟨π.f.twAbs (-z), ⟨descentField1, t2 K _ _ _ e d (hL π hπ), fun τ x hx' => ?_⟩, rfl⟩
    rw [t1 K _ _ _ τ π.2, Multiset.mem_map] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    calc ‖y + -z‖ ≤ ‖y‖ + ‖-z‖ := norm_add_le _ _
      _ ≤ C₀ + C := add_le_add (hx τ y hy) (by rw [norm_neg]; exact hzC)
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
namespace IsobaricInfinityTypes
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {r : ℕ}
theorem norm_det_eq_one_of_mem_KU {𝕜 : Type} [RCLike 𝕜] {k : GL (Fin r) 𝕜} (h : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin r)) : ‖k.val.det‖ = 1 := by
  have := congrArg (fun x => ‖det x‖) (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 h)
  simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at this
  nlinarith [norm_nonneg k.val.det]
theorem abs_det_eq_one_of_mem_archimedeanCompact {k : AutomorphicRepresentationsGL.GA K (Fin r)} (hk : k ∈ ArchimedeanMaximalCompactSet K r) : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet k) = 1 := by
  obtain ⟨h1, h2, h3⟩ := hk
  unfold AutomorphicRepresentationsGL.abI AutomorphicRepresentationsGL.adelicDet
  simp only [h3, map_one, Units.val_one, norm_one, finprod_one, mul_one]
  have a1 : ∀ w, |(k.1.1 w).val.det| = 1 := fun w => by
    have := norm_det_eq_one_of_mem_KU (h1 w); simpa using this
  have a2 : ∀ w, ‖(k.1.2 w).val.det‖ = 1 := fun w => norm_det_eq_one_of_mem_KU (h2 w)
  simp [a1, a2]
theorem abs_det_eq_one_of_mem_principalCongruence {e : Pl K → ℕ} {h : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)}
    (hh : ∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ LocalPrincipalCongruenceSet v r (e v)) :
    AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, h) : AutomorphicRepresentationsGL.GA K (Fin r))) = 1 := by
  unfold AutomorphicRepresentationsGL.abI AutomorphicRepresentationsGL.adelicDet
  have a3 : ∀ v, ‖AutomorphicRepresentationsGL.ev v h.val.det‖ = 1 := fun v => by
    have := SymplecticTransfer.norm_det_integralGLSubgroup (hh v).1
    rw [← this]; simp [RingHom.map_det]
  simp [a3]
theorem c_mul {m : ℕ} (z : ℂ) {a b : AutomorphicRepresentationsGL.GA K (Fin m)} (hb : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet b) = 1) :
    (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (a * b)) : ℂ) ^ z = (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet a) : ℂ) ^ z := by
  rw [AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, hb, mul_one]
end IsobaricInfinityTypes
theorem twLvlD : TwLvlD := by
  intro K _ m π z e d ⟨φ, hφ, hne, hpc, polarization_condition⟩
  let c : AutomorphicRepresentationsGL.GA K (Fin m) → ℂ := fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ z
  have hc : ∀ g, c g ≠ 0 := fun g => by
    simp only [c]; rw [Complex.cpow_def_of_ne_zero (AutomorphicRepresentationsGL.idelicNorm_ne_zero _)]; exact Complex.exp_ne_zero _
  refine ⟨AutomorphicRepresentationsGL.mulFn c φ, ?_, ?_, ?_, ?_⟩
  · rw [AutomorphicRepresentationsGL.Cusp.twAbs_val]; exact Submodule.mem_map_of_mem hφ
  · intro h0; apply hne; funext g
    have := congrFun h0 g
    exact (mul_eq_zero.1 this).resolve_left (hc g)
  · intro h hh a
    show c (a * (1, h)) * φ (a * (1, h)) = c a * φ a
    rw [hpc h hh a]; simp only [c]; rw [IsobaricInfinityTypes.c_mul z (IsobaricInfinityTypes.abs_det_eq_one_of_mem_principalCongruence hh)]
  · intro a
    obtain ⟨P, hP, hk⟩ := polarization_condition a
    refine ⟨c a • P, (MvPolynomial.totalDegree_smul_le _ _).trans hP, fun k hk' => ?_⟩
    show c (a * k) * φ (a * k) = _
    rw [hk k hk', MvPolynomial.smul_eval]; simp only [c]; rw [IsobaricInfinityTypes.c_mul z (IsobaricInfinityTypes.abs_det_eq_one_of_mem_archimedeanCompact hk')]
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
theorem dual_ev {X : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] :
    ∃ (s : Finset X) (e : X → X → ℂ), (∀ x, e x ∈ V) ∧ ∀ v ∈ V, ∀ k, v k = ∑ x ∈ s, e x k * v x := by
  classical
  let ev : X → Module.Dual ℂ V := fun x => (LinearMap.proj x).comp V.subtype
  have top : Submodule.span ℂ (Set.range ev) = ⊤ := by
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range ev))
    have b : (Submodule.span ℂ (Set.range ev)).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      rw [Submodule.mem_dualCoannihilator] at hv
      exact Subtype.ext (funext fun x => hv _ (Submodule.subset_span ⟨x, rfl⟩))
    rw [b] at h
    rw [← h]; simp
  let b := Module.finBasis ℂ V
  have hc : ∀ i, ∃ c : X →₀ ℂ, c.sum (fun x a => a • ev x) = b.coord i := fun i =>
    (Finsupp.mem_span_range_iff_exists_finsupp).1 (top ▸ Submodule.mem_top)
  choose c hc using hc
  refine ⟨Finset.univ.biUnion fun i => (c i).support, fun x k => ∑ i, c i x * (b i).1 k, fun x => ?_, fun v hv k => ?_⟩
  · have : (fun k => ∑ i, c i x * (b i).1 k) = ((∑ i, c i x • b i : V) : X → ℂ) := funext fun k => by
      simp [Finset.sum_apply]
    show (fun k => ∑ i, c i x * (b i).1 k) ∈ V
    rw [this]; exact Subtype.property _
  · have e1 : (⟨v, hv⟩ : V) = ∑ i, b.coord i ⟨v, hv⟩ • b i := (b.sum_repr _).symm
    have e2 : ∀ i, b.coord i ⟨v, hv⟩ = ∑ x ∈ Finset.univ.biUnion fun i => (c i).support, c i x * v x := fun i => by
      rw [← hc i, Finsupp.sum, LinearMap.sum_apply]
      rw [Finset.sum_subset (s₂ := Finset.univ.biUnion fun i => (c i).support) (f := fun x => (c i x • ev x) ⟨v, hv⟩)
        (fun x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩) (fun x _ hx => by simp [Finsupp.notMem_support_iff.1 hx])]
      rfl
    have e3 := congrFun (congrArg Subtype.val e1) k
    simp only [e2] at e3
    rw [show v k = _ from e3]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {r : ℕ}
abbrev ArchimedeanMaximalCompact₃ (K : CharactersWithLocalConditions.Fld) [NumberField K] (r : ℕ) : Type := {k : AutomorphicRepresentationsGL.GA K (Fin r) // k ∈ ArchimedeanMaximalCompactSet K r}
def mon (d : ℕ) (m : KX K r → Fin (d + 1)) (k : ArchimedeanMaximalCompact₃ K r) : ℂ := ∏ x, (kx k.1 x : ℂ) ^ (m x : ℕ)
variable (K r) in
def CompactPolynomialFunctions (d : ℕ) : Submodule ℂ (ArchimedeanMaximalCompact₃ K r → ℂ) := Submodule.span ℂ (Set.range (mon d))
instance (d : ℕ) : FiniteDimensional ℂ (CompactPolynomialFunctions K r d) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
theorem pol_mem {d : ℕ} {P : MvPolynomial (KX K r) ℂ} (h : P.totalDegree ≤ d) :
    (fun k : ArchimedeanMaximalCompact₃ K r => MvPolynomial.eval (fun x => (kx k.1 x : ℂ)) P) ∈ CompactPolynomialFunctions K r d := by
  have hd : ∀ s ∈ P.support, ∀ x, s x ≤ d := fun s hs x => by
    by_cases e : s x = 0
    · simp [e]
    · exact (Finset.single_le_sum (f := fun y => s y) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 e)).trans
        ((MvPolynomial.le_totalDegree hs).trans h)
  have : (fun k : ArchimedeanMaximalCompact₃ K r => MvPolynomial.eval (fun x => (kx k.1 x : ℂ)) P) =
      ∑ s ∈ P.support, P.coeff s • (fun k : ArchimedeanMaximalCompact₃ K r => ∏ x, (kx k.1 x : ℂ) ^ s x) := funext fun k => by
    simp [MvPolynomial.eval_eq', Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun x => ⟨s x, Nat.lt_succ_of_le (hd s hs x)⟩, rfl⟩)
theorem differentiableAt_comp_of_differentiableAt_coords {d : ℕ} {e : ArchimedeanMaximalCompact₃ K r → ℂ} (he : e ∈ CompactPolynomialFunctions K r d) {γ : ℝ → ArchimedeanMaximalCompact₃ K r} {t0 : ℝ}
    (h : ∀ x, DifferentiableAt ℝ (fun t => kx (γ t).1 x) t0) : DifferentiableAt ℝ (fun t => e (γ t)) t0 := by
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    simp only [mon]
    refine DifferentiableAt.fun_finsetProd fun x _ => DifferentiableAt.pow (Complex.ofRealCLM.differentiableAt.comp t0 (h x)) _
  | zero => exact differentiableAt_const _
  | add a b _ _ ha hb => exact ha.add hb
  | smul c a _ ha => exact ha.const_smul c
def HasPolynomialCompactTranslates (d : ℕ) (φ : AutomorphicRepresentationsGL.GA K (Fin r) → ℂ) : Prop := ∀ a, ∃ P : MvPolynomial (KX K r) ℂ, P.totalDegree ≤ d ∧
  ∀ k ∈ ArchimedeanMaximalCompactSet K r, φ (a * k) = MvPolynomial.eval (fun x => (kx k x : ℂ)) P
variable (K r) in
theorem exists_finset_kType_interpolation (d : ℕ) : ∃ (s : Finset (ArchimedeanMaximalCompact₃ K r)) (e : ArchimedeanMaximalCompact₃ K r → ArchimedeanMaximalCompact₃ K r → ℂ), (∀ x, e x ∈ CompactPolynomialFunctions K r d) ∧
    ∀ φ, HasPolynomialCompactTranslates d φ → ∀ a (k : ArchimedeanMaximalCompact₃ K r), φ (a * k.1) = ∑ x ∈ s, e x k * φ (a * x.1) := by
  obtain ⟨s, e, h1, h2⟩ := dual_ev (CompactPolynomialFunctions K r d)
  refine ⟨s, e, h1, fun φ hφ a k => ?_⟩
  obtain ⟨P, p1, p2⟩ := hφ a
  have : (fun k : ArchimedeanMaximalCompact₃ K r => φ (a * k.1)) ∈ CompactPolynomialFunctions K r d := by
    rw [show (fun k : ArchimedeanMaximalCompact₃ K r => φ (a * k.1)) = _ from funext fun k => p2 k.1 k.2]
    exact pol_mem p1
  exact h2 _ this k
end TwistedTraceFormula.S.CasimirFiniteness
end
end
section
open Set Filter Topology Function Matrix NumberField
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero continuous_expG lD expG_val mem_unitaryMaximalCompact)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem i_rt_eq_rho_i {π : Cusp K (Fin n)} (D : Dat π) (hs : D.s = 0) (g) (φ : π.1) :
    D.i ⟨rt g φ.1, π.rinv g _ φ.2⟩ = D.E.ρ g (D.i φ) := by
  simpa [hs] using D.eqv g φ
theorem kbound (d : ℕ) (γ : ℝ → ArchimedeanMaximalCompact₃ K n) (hγ : ∀ x, DifferentiableAt ℝ (fun t => kx (γ t).1 x) 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (π : Cusp K (Fin n)) (D : Dat π), D.s = 0 → ∀ φ : π.1, HasPolynomialCompactTranslates d φ.1 → ∀ z,
      HasDerivAt (fun t => D.E.ρ (γ t).1 (D.i φ)) z 0 → ‖z‖ ≤ κ * ‖D.i φ‖ := by
  obtain ⟨s, e, h1, h2⟩ := exists_finset_kType_interpolation K n d
  refine ⟨∑ y ∈ s, ‖deriv (fun t => e y (γ t)) 0‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun π D hs φ hφ z hz => ?_⟩
  have ex : ∀ t, D.E.ρ (γ t).1 (D.i φ) = ∑ y ∈ s, e y (γ t) • D.E.ρ y.1 (D.i φ) := fun t => by
    rw [← i_rt_eq_rho_i D hs]
    simp only [← i_rt_eq_rho_i D hs, ← map_smul, ← map_sum]
    refine congrArg D.i (Subtype.ext (funext fun a => ?_))
    simpa [rt, Finset.sum_apply] using h2 φ.1 hφ a (γ t)
  have hd : HasDerivAt (fun t => ∑ y ∈ s, e y (γ t) • D.E.ρ y.1 (D.i φ))
      (∑ y ∈ s, deriv (fun t => e y (γ t)) 0 • D.E.ρ y.1 (D.i φ)) 0 :=
    HasDerivAt.fun_sum fun y _ => (differentiableAt_comp_of_differentiableAt_coords (h1 y) hγ).hasDerivAt.smul_const _
  have : z = ∑ y ∈ s, deriv (fun t => e y (γ t)) 0 • D.E.ρ y.1 (D.i φ) :=
    hz.unique (hd.congr_of_eventuallyEq (.of_forall ex))
  rw [this, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map]
theorem sk_K {𝕜 : Type} [RCLike 𝕜] (Y : Mx 𝕜 n) (h : Yᴴ = -Y) (t : ℝ) : matrixExpGL Y t ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
  have : ((t : 𝕜) • Y)ᴴ = ((-t : ℝ) : 𝕜) • Y := by simp [h]
  rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
  simp [expG_zero])
theorem place {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) {J : Type} [Fintype J] (b : J → Mx 𝕜 n)
    (l : J → Mx 𝕜 n →ₗ[ℝ] ℝ) (hb : ∀ X, X = ∑ q, l q X • b q)
    (hj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ ArchimedeanMaximalCompactSet K n)
    (hco : ∀ X x, DifferentiableAt ℝ (fun t => kx (j (matrixExpGL X t)) x) 0) (d : ℕ) (Cb ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : GL (Fin n) 𝕜), ∀ (π : Cusp K (Fin n)) (D : Dat π), D.s = 0 → ∀ φ : π.1, HasPolynomialCompactTranslates d φ.1 →
      (∃ (A : URep (GL (Fin n) 𝕜)) (r : ℕ) (ι : Fin r → A.E →L[ℂ] D.E.E) (c : ℂ) (w : Fin r → KFiniteVectorSpace A), ‖c‖ ≤ Cb ∧
        (∀ i g y, ι i (A.ρ g y) = D.E.ρ (j g) (ι i y)) ∧ (∀ u : KFiniteVectorSpace A, ∑ q, DL A (b q) (DL A (b q)ᴴ u) = c • u) ∧
        D.i φ = SumOfImages₃ D.E A ι w) →
      ∀ g ∈ U, ‖D.E.ρ (j g) (D.i φ) - D.i φ‖ ≤ ε * ‖D.i φ‖ := by
  have sk : ∀ q, (b q - (b q)ᴴ)ᴴ = -(b q - (b q)ᴴ) := fun q => by simp
  have hk : ∀ q, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (π : Cusp K (Fin n)) (D : Dat π), D.s = 0 → ∀ φ : π.1, HasPolynomialCompactTranslates d φ.1 → ∀ z,
      HasDerivAt (fun t => D.E.ρ (j (matrixExpGL (b q - (b q)ᴴ) t)) (D.i φ)) z 0 → ‖z‖ ≤ κ * ‖D.i φ‖ := fun q =>
    kbound (K := K) (n := n) d (fun t => ⟨j (matrixExpGL (b q - (b q)ᴴ) t), hj _ (sk_K _ (sk q) t)⟩)
      (fun x => hco (b q - (b q)ᴴ) x)
  choose κ k0 k1 using hk
  obtain ⟨U, hU, h⟩ := near_g (H := AutomorphicRepresentationsGL.GA K (Fin n)) b l hb Cb (∑ q, κ q) ε (Finset.sum_nonneg fun q _ => k0 q) hε
  refine ⟨U, hU, ?_⟩
  intro π D hs φ hφ hex g hg
  obtain ⟨A, r, ι, c, w, c1, hι, hc, e⟩ := hex
  have hK : ∀ q z, HasDerivAt (fun t => D.E.ρ (j (matrixExpGL (b q - (b q)ᴴ) t)) (D.i φ)) z 0 →
      ‖z‖ ≤ (∑ q, κ q) * ‖D.i φ‖ := fun q z hz =>
    (k1 q π D hs φ hφ z hz).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := κ) (fun q _ => k0 q) (Finset.mem_univ q)) (norm_nonneg _))
  generalize D.i φ = x at e hK ⊢
  subst e
  exact h D.E j A ι c w c1 hι hc hK g hg
end TwistedTraceFormula.S.CasimirFiniteness
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.C
section gen
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
theorem lieD_eq_lD_at_one (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (f : H → ℂ) (g : H) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X f g = AutomorphicRepresentationsGL.Loc.lD X (fun x => f (g * j x)) 1 := by
  simp only [AutomorphicRepresentationsGL.Loc.lD, AutomorphicRepresentationsGL.lieDerivativeAlong, one_mul, MonoidHom.id_apply]
theorem gelfandTrace_one (E : Fin n → Fin n → (H → ℂ) → (H → ℂ)) (h0 : ∀ a c, E a c 0 = 0) (f : H → ℂ) :
    gelfandInvariantTrace E 1 f = ∑ a, E a a f := by
  simp only [gelfandInvariantTrace, pw]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by rw [if_neg hc, h0]) (by simp), if_pos rfl]
theorem lieD_zero_fun (j : GL (Fin n) 𝕜 →* H) (X) : AutomorphicRepresentationsGL.lieDerivativeAlong j X (0 : H → ℂ) = 0 := by
  funext g; simp [AutomorphicRepresentationsGL.lieDerivativeAlong]
theorem sum_single : ∑ a : Fin n, Matrix.single a a (1 : 𝕜) = 1 := by
  ext i k
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst h; rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun b _ => by
      rw [Matrix.single_apply]; split_ifs with hh
      · exact absurd (hh.1.symm.trans hh.2) h
      · rfl
theorem lD_finset_sum {f : GL (Fin n) 𝕜 → ℂ} (h : AutomorphicRepresentationsGL.SmoothG f) (X : Fin n → Matrix (Fin n) (Fin n) 𝕜) (g) :
    AutomorphicRepresentationsGL.Loc.lD (∑ a, X a) f g = ∑ a, AutomorphicRepresentationsGL.Loc.lD (X a) f g :=
  (congrFun (map_sum (AutomorphicRepresentationsGL.Loc.lX h) X Finset.univ) g).trans (Finset.sum_apply _ _ _)
theorem ode (j : GL (Fin n) 𝕜 →* H) (f : H → ℂ) (hs : ∀ a, AutomorphicRepresentationsGL.SmoothG fun x => f (a * j x)) (c : ℂ)
    (hc : ∀ g, AutomorphicRepresentationsGL.lieDerivativeAlong j 1 f g = c * f g) (g : H) (t : ℝ) :
    f (g * j (AutomorphicRepresentationsGL.matrixExpGL 1 t)) = Complex.exp (c * t) * f g := by
  let φ : ℝ → ℂ := fun t => f (g * j (AutomorphicRepresentationsGL.matrixExpGL 1 t))
  have hd : ∀ t, HasDerivAt φ (c * φ t) t := fun t => by
    have h1 := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (hs (g * j (AutomorphicRepresentationsGL.matrixExpGL 1 t))) 1 1
    rw [← lieD_eq_lD_at_one, hc] at h1
    have h2 : HasDerivAt (fun h => f (g * j (AutomorphicRepresentationsGL.matrixExpGL 1 t) * j (1 * AutomorphicRepresentationsGL.matrixExpGL 1 h))) (c * φ t) (t - t) := by
      rwa [sub_self]
    have h3 := h2.comp_sub_const t t
    have e : (fun x => f (g * j (AutomorphicRepresentationsGL.matrixExpGL 1 t) * j (1 * AutomorphicRepresentationsGL.matrixExpGL 1 (x - t)))) = φ := by
      funext x; simp only [φ, one_mul]
      rw [mul_assoc, ← map_mul, ← AutomorphicRepresentationsGL.Loc.expG_add, add_sub_cancel]
    rwa [e] at h3
  let ψ : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * -c) * φ s
  have hψ : ∀ s, HasDerivAt ψ 0 s := fun s => by
    have he := (hasDerivAt_id s).ofReal_comp.mul_const (-c)
    convert he.cexp.mul (hd s) using 1 <;>
      first | rfl | (simp only [id]; push_cast; ring)
  have k := is_const_of_deriv_eq_zero (fun s => (hψ s).differentiableAt) (fun s => (hψ s).deriv) t 0
  have h0 : φ 0 = f g := by simp only [φ, AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one]
  simp only [ψ, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, h0] at k
  show φ t = _
  rw [← k, ← mul_assoc, ← Complex.exp_add, mul_neg, mul_comm c, add_neg_cancel, Complex.exp_zero, one_mul]
theorem prod_step {ι M G : Type} [Fintype ι] [DecidableEq ι] [Monoid M] [Group G] (e : (ι → M) →* G)
    (F : G → ℂ) (x : M) (c : ι → ℂ) (t : ℝ)
    (h : ∀ w g, F (g * e (Pi.mulSingle w x)) = Complex.exp (c w * t) * F g) (g : G) :
    F (g * e (fun _ => x)) = Complex.exp ((∑ w, c w) * t) * F g := by
  suffices ∀ s : Finset ι, ∀ g, F (g * e (fun w => if w ∈ s then x else 1)) =
      Complex.exp ((∑ w ∈ s, c w) * t) * F g by simpa using this Finset.univ g
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g
    have k : (fun w : ι => if w ∈ (∅ : Finset ι) then x else 1) = 1 := funext fun w => by simp
    rw [k]; simp
  | insert a s ha ih =>
    intro g
    have k : (fun w => if w ∈ insert a s then x else 1) = (fun w => if w ∈ s then x else 1) * Pi.mulSingle a x := by
      funext w
      by_cases hw : w = a
      · subst hw; simp [ha]
      · simp [hw]
    rw [k, map_mul, ← mul_assoc, h, ih, Finset.sum_insert ha, add_mul, Complex.exp_add, mul_assoc]
end gen
section places
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {J : ∀ v : AdelicSymplecticBasics.Pl K, Subgroup (AutomorphicComparison.GLv (Fin n) v)}
  {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} {lam : (K →+* ℂ) → Multiset ℂ}
theorem cR (hF : Hyp J F) (hE : ∀ τ, HasGelfandEigenvalues F τ (lam τ)) (w : AutomorphicRepresentationsGL.RP K) :
    ∃ c : ℂ, ∀ g, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jR w) 1 F g = c * F g := by
  have hm : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding w.1
  have hr : (InfinitePlace.mk w.1.embedding).IsReal := by rw [hm]; exact w.2
  have H := hE w.1.embedding
  rw [HasGelfandEigenvalues, dif_pos hr] at H
  obtain ⟨-, -, -, -, -, -, c, -, hc⟩ := H 1
  have ew : (⟨InfinitePlace.mk w.1.embedding, hr⟩ : AutomorphicRepresentationsGL.RP K) = w := Subtype.ext hm
  rw [ew, gelfandTrace_one (eR (AutomorphicRepresentationsGL.jR w)) (fun a c => lieD_zero_fun _ _)] at hc
  refine ⟨c, fun g => ?_⟩
  have k := congrFun hc g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eR, lieD_eq_lD_at_one (AutomorphicRepresentationsGL.jR w)] at k
  rw [lieD_eq_lD_at_one, ← k, ← sum_single, lD_finset_sum (hF.smR w g)]
theorem cC (hF : Hyp J F) (hE : ∀ τ, HasGelfandEigenvalues F τ (lam τ)) (w : AutomorphicRepresentationsGL.CP K) :
    ∃ c : ℂ, ∀ g, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC w) 1 F g = c * F g := by
  set τ1 := w.1.embedding
  set τ2 := ComplexEmbedding.conjugate τ1
  have hm : InfinitePlace.mk τ1 = w.1 := InfinitePlace.mk_embedding w.1
  have hm2 : InfinitePlace.mk τ2 = w.1 := (InfinitePlace.mk_conjugate_eq τ1).trans hm
  have n1 : ¬ (InfinitePlace.mk τ1).IsReal := by rw [hm]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have n2 : ¬ (InfinitePlace.mk τ2).IsReal := by rw [hm2]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e1 : τ1 = (InfinitePlace.mk τ1).embedding := by rw [hm]
  have e2 : ¬ τ2 = (InfinitePlace.mk τ2).embedding := by
    rw [hm2]; intro h
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 h)
  have H1 := hE τ1
  have H2 := hE τ2
  rw [HasGelfandEigenvalues, dif_neg n1] at H1
  rw [HasGelfandEigenvalues, dif_neg n2] at H2
  obtain ⟨-, -, -, -, -, c1, -, h1⟩ := H1 1
  obtain ⟨-, -, -, -, -, c2, -, h2⟩ := H2 1
  rw [if_pos e1] at h1
  rw [if_neg e2] at h2
  have ew1 : ∀ p, (⟨InfinitePlace.mk τ1, p⟩ : AutomorphicRepresentationsGL.CP K) = w := fun p => Subtype.ext hm
  have ew2 : ∀ p, (⟨InfinitePlace.mk τ2, p⟩ : AutomorphicRepresentationsGL.CP K) = w := fun p => Subtype.ext hm2
  have z : ∀ s : ℂ, ∀ a c, eH s (AutomorphicRepresentationsGL.jC w) a c (0 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) = 0 := fun s a c => by
    simp [eH, lieD_zero_fun]
  rw [ew1, gelfandTrace_one (eH _ (AutomorphicRepresentationsGL.jC w)) (z _)] at h1
  rw [ew2, gelfandTrace_one (eH _ (AutomorphicRepresentationsGL.jC w)) (z _)] at h2
  refine ⟨c1 + c2, fun g => ?_⟩
  have k1 := congrFun h1 g
  have k2 := congrFun h2 g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eH, Pi.add_apply, lieD_eq_lD_at_one (AutomorphicRepresentationsGL.jC w), ← Finset.mul_sum,
    Finset.sum_add_distrib] at k1 k2
  rw [← lD_finset_sum (hF.smC w g), ← lD_finset_sum (hF.smC w g), ← Finset.smul_sum, sum_single] at k1 k2
  rw [lieD_eq_lD_at_one]
  linear_combination k1 + k2
theorem sR_eq (t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL (1 : Matrix (Fin n) (Fin n) ℝ) t =
    GeneralLinearGroup.scalar (Fin n) (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) := by
  have k := RankinSelbergTheory.UnitaryExponents.expG_identityDiagonalMatrix (𝕜 := ℝ) (n := n) t
  rw [RankinSelbergTheory.UnitaryExponents.IdentityDiagonalMatrix, Matrix.diagonal_one] at k
  rw [k]; congr 1
theorem sC_eq (t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL (1 : Matrix (Fin n) (Fin n) ℂ) t =
    GeneralLinearGroup.scalar (Fin n) (Units.mk0 (Complex.exp t) (Complex.exp_ne_zero _)) := by
  have k := RankinSelbergTheory.UnitaryExponents.expG_identityDiagonalMatrix (𝕜 := ℂ) (n := n) t
  rw [RankinSelbergTheory.UnitaryExponents.IdentityDiagonalMatrix, Matrix.diagonal_one] at k
  rw [k]; congr 1; first | done | exact Units.ext (by simp [RankinSelbergTheory.UnitaryExponents.ue, Complex.ofReal_exp])
open Classical in
theorem scal (hF : Hyp J F) (hE : ∀ τ, HasGelfandEigenvalues F τ (lam τ)) :
    ∃ κ : ℂ, ∀ (t : ℝ) g, F (g * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = Complex.exp (κ * t) * F g := by
  choose cr hr using cR hF hE
  choose cc hc using cC hF hE
  refine ⟨∑ w, cr w + ∑ w, cc w, fun t g => ?_⟩
  let eR' : (AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ) →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  let eC' : (AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
  let xR := GeneralLinearGroup.scalar (Fin n) (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))
  let xC := GeneralLinearGroup.scalar (Fin n) (Units.mk0 (Complex.exp t) (Complex.exp_ne_zero _))
  have hs : AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) = eR' (fun _ => xR) * eC' (fun _ => xC) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext w; simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, eR', eC', xR]
    · funext w; simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, eR', eC', xC]
    · simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, eR', eC']
  have sr : ∀ w g, F (g * eR' (Pi.mulSingle w xR)) = Complex.exp (cr w * t) * F g := fun w g => by
    rw [← ode (AutomorphicRepresentationsGL.jR w) F (hF.smR w) (cr w) (hr w) g t, sR_eq]; rfl
  have sc : ∀ w g, F (g * eC' (Pi.mulSingle w xC)) = Complex.exp (cc w * t) * F g := fun w g => by
    rw [← ode (AutomorphicRepresentationsGL.jC w) F (hF.smC w) (cc w) (hc w) g t, sC_eq]; rfl
  rw [hs, ← mul_assoc, prod_step eC' F xC cc t sc, prod_step eR' F xR cr t sr, ← mul_assoc, ← Complex.exp_add,
    ← add_mul, add_comm (∑ w, cc w)]
end places
end TwistedTraceFormula.S.C
end
end
section
open Set Filter Topology Function Matrix NumberField
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem keyR (π : Cusp K (Fin n)) (w) {M : Submodule ℂ (GL (Fin n) ℝ → ℂ)} (m1 : IsIrreducibleAdmissibleLieKModule M)
    (m2 : π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jR w) M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}) :
    HasRealParameter (MonoidHom.id _) M (π.parR w) := by
  classical
  obtain ⟨β, a, ε, p1, p2, p3, p4⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  refine ⟨β, a, ε, p1, p2, p3, ?_⟩
  refine (arch_core heckeAbs AutomorphicRepresentationsGL.inv π (jR w) (continuous_realPlaceEmbedding₂ w) (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
      ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
      (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.1 w by fun_prop) continuous_const)) inf_le_left
      (fun g k hk => ?_) (fun k hk => ?_) (flathAll K n π).ne m1 m2 (realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard)).1 p4
  · refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [jR])) (by simp [jR])
    by_cases e : w' = w
    · subst e; simp [show k.1.1 w' = 1 from hk.2]
    · simp [jR, e]
  · refine ⟨_, (mem_adelicMaximalCompact.1 hk).1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
      ⟨fun w' => ?_, fun _ => one_mem _, one_mem _⟩)), by simp [jR]⟩
    by_cases e : w' = w
    · subst e; simpa [jR] using (mem_adelicMaximalCompact.1 hk).1 w'
    · simp [jR, e]
theorem keyC (π : Cusp K (Fin n)) (w) {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (m1 : IsIrreducibleAdmissibleLieKModule M)
    (m2 : π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jC w) M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}) :
    HasComplexParameter (MonoidHom.id _) M (π.parC w) := by
  classical
  obtain ⟨a, p1, p2, p3⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl
  refine ⟨a, p1, p2, ?_⟩
  refine (arch_core heckeAbs AutomorphicRepresentationsGL.inv π (jC w) (continuous_complexPlaceEmbedding w) (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
      ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
      (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.2 w by fun_prop) continuous_const)) inf_le_left
      (fun g k hk => ?_) (fun k hk => ?_) (flathAll K n π).ne m1 m2 isGK_span_prin).1 p3
  · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun w' => ?_)) (by simp [jC])
    by_cases e : w' = w
    · subst e; simp [show k.1.2 w' = 1 from hk.2]
    · simp [jC, e]
  · refine ⟨_, (mem_adelicMaximalCompact.1 hk).2.1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
      ⟨fun _ => one_mem _, fun w' => ?_, one_mem _⟩)), by simp [jC]⟩
    by_cases e : w' = w
    · subst e; simpa [jC] using (mem_adelicMaximalCompact.1 hk).2.1 w'
    · simp [jC, e]
theorem fin_subset_span_range_at_real_place {π : Cusp K (Fin n)} (D : Dat π) (hs : D.s = 0) (w : RP K) :
    ∃ (A : URep (GL (Fin n) ℝ)) (a0 : A.E), a0 ≠ 0 ∧
      (∀ x, GlobalFlathSymplectic.IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x → ∃ (r : ℕ) (ι : Fin r → A.E →L[ℂ] D.E.E) (v : Fin r → KFiniteVectorSpace A),
        (∀ i g y, ι i (A.ρ g y) = D.E.ρ (jR w g) (ι i y)) ∧ x = ∑ i, ι i (v i).1) ∧
      IsIrreducibleAdmissibleLieKModule (LinearMap.range (cf A (fun _ => 1) a0)) ∧
      π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jR w) (LinearMap.range (cf A (fun _ => 1) a0)) π.1 T ∧
        (∀ f ∈ LinearMap.range (cf A (fun _ => 1) a0), T f ∈ π.fin) ∧ φ ∈ (LinearMap.range (cf A (fun _ => 1) a0)).map T} := by
  classical
  have a1 : ∀ (a : GL (Fin n) ℝ) (b : ArchimedeanGeneralLinear K n), ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)) b = 1 →
      ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w)) a * b =
      b * ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w)) a := fun a b h =>
    Prod.ext (funext fun u => by
      by_cases e : u = w
      · subst e; simp [show b.1 u = 1 from h]
      · simp [e]) (by simp)
  have a2 : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w)) k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n :=
    fun k hk => ⟨fun u _ => by
      by_cases e : u = w
      · subst e; simpa using hk
      · simp [e], one_mem _⟩
  have a3 : ∀ g, tG (((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w) g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) =
      (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * Real.log ‖g.val.det‖ := fun g => by
    rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one]
  obtain ⟨A, a0, ha, -, dcp, irr, sp⟩ := CasimirFiniteness.archH D tp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)) (continuous_fst.comp (continuous_realPlaceEmbedding₂ w))
    ((continuous_apply w).comp continuous_fst) (by simp) a1 a2 (fun k hk => hk.1 w trivial) a3
  simp only [hs, zero_mul, Complex.exp_zero] at irr sp
  exact ⟨A, a0, ha, dcp, irr, sp⟩
theorem fin_subset_span_range_at_complex_place {π : Cusp K (Fin n)} (D : Dat π) (hs : D.s = 0) (w : CP K) :
    ∃ (A : URep (GL (Fin n) ℂ)) (a0 : A.E), a0 ≠ 0 ∧
      (∀ x, GlobalFlathSymplectic.IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x → ∃ (r : ℕ) (ι : Fin r → A.E →L[ℂ] D.E.E) (v : Fin r → KFiniteVectorSpace A),
        (∀ i g y, ι i (A.ρ g y) = D.E.ρ (jC w g) (ι i y)) ∧ x = ∑ i, ι i (v i).1) ∧
      IsIrreducibleAdmissibleLieKModule (LinearMap.range (cf A (fun _ => 1) a0)) ∧
      π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jC w) (LinearMap.range (cf A (fun _ => 1) a0)) π.1 T ∧
        (∀ f ∈ LinearMap.range (cf A (fun _ => 1) a0), T f ∈ π.fin) ∧ φ ∈ (LinearMap.range (cf A (fun _ => 1) a0)).map T} := by
  classical
  have a1 : ∀ (a : GL (Fin n) ℂ) (b : ArchimedeanGeneralLinear K n), ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) b = 1 →
      ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)) a * b =
      b * ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)) a := fun a b h =>
    Prod.ext (by simp) (funext fun u => by
      by_cases e : u = w
      · subst e; simp [show b.2 u = 1 from h]
      · simp [e])
  have a2 : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)) k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n :=
    fun k hk => ⟨one_mem _, fun u _ => by
      by_cases e : u = w
      · subst e; simpa using hk
      · simp [e]⟩
  have a3 : ∀ g, tG (((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w) g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) =
      ((Fintype.card (Fin n) * dK K : ℝ)⁻¹ * 2) * Real.log ‖g.val.det‖ := fun g => by
    rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single (s := Finset.univ) w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one, mul_assoc]
  obtain ⟨A, a0, ha, -, dcp, irr, sp⟩ := CasimirFiniteness.archH D tp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (continuous_fst.comp (continuous_complexPlaceEmbedding w))
    ((continuous_apply w).comp continuous_snd) (by simp) a1 a2 (fun k hk => hk.2 w trivial) a3
  simp only [hs, zero_mul, Complex.exp_zero] at irr sp
  exact ⟨A, a0, ha, dcp, irr, sp⟩
end TwistedTraceFormula.S.CasimirFiniteness
end
end
section
open Set Filter Topology Function Matrix NumberField
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem coR (w : RP K) (X : Mx ℝ n) (x : KX K n) :
    DifferentiableAt ℝ (fun t => kx (jR w (matrixExpGL X t)) x) 0 := by
  classical
  rcases x with ⟨w', a, b⟩ | ⟨w', a, b, _ | _⟩
  · by_cases e : w' = w
    · subst e
      simpa [kx, jR] using (exp_deriv X 0 a b).differentiableAt
    · simp [kx, jR, e]
  · simp [kx, jR]
  · simp [kx, jR]
theorem coC (w : CP K) (X : Mx ℂ n) (x : KX K n) :
    DifferentiableAt ℝ (fun t => kx (jC w (matrixExpGL X t)) x) 0 := by
  classical
  rcases x with ⟨w', a, b⟩ | ⟨w', a, b, _ | _⟩
  · simp [kx, jC]
  · by_cases e : w' = w
    · subst e
      have h : DifferentiableAt ℝ (fun t => ((matrixExpGL X t).val a b).re) 0 :=
        Complex.reCLM.differentiableAt.comp _ (exp_deriv X 0 a b).differentiableAt
      simpa [kx, jC] using h
    · simp [kx, jC, e]
  · by_cases e : w' = w
    · subst e
      have h : DifferentiableAt ℝ (fun t => ((matrixExpGL X t).val a b).im) 0 :=
        Complex.imCLM.differentiableAt.comp _ (exp_deriv X 0 a b).differentiableAt
      simpa [kx, jC] using h
    · simp [kx, jC, e]
theorem kR (w : RP K) (k) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) : jR w k ∈ ArchimedeanMaximalCompactSet K n := by
  classical
  refine ⟨fun u => ?_, fun u => by simp [jR], by simp [jR]⟩
  by_cases e : u = w
  · subst e; simpa [jR] using hk
  · simp [jR, e]
theorem kC (w : CP K) (k) (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) : jC w k ∈ ArchimedeanMaximalCompactSet K n := by
  classical
  refine ⟨fun u => by simp [jC], fun u => ?_, by simp [jC]⟩
  by_cases e : u = w
  · subst e; simpa [jC] using hk
  · simp [jC, e]
abbrev bR (q : Fin n × Fin n) : Mx ℝ n := single q.1 q.2 1
abbrev lR (q : Fin n × Fin n) : Mx ℝ n →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ q.1 q.2
theorem hbR (X : Mx ℝ n) : X = ∑ q, lR q X • bR q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.smul_single]
abbrev bC (q : Fin n × Fin n × Bool) : Mx ℂ n := single q.1 q.2.1 (if q.2.2 then Complex.I else 1)
abbrev lC (q : Fin n × Fin n × Bool) : Mx ℂ n →ₗ[ℝ] ℝ :=
  (if q.2.2 then Complex.imCLM.toLinearMap else Complex.reCLM.toLinearMap) ∘ₗ Matrix.entryLinearMap ℝ ℂ q.1 q.2.1
theorem hbC (X : Mx ℂ n) : X = ∑ q, lC q X • bC q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp only [lC, bC, if_true, Bool.false_eq_true, if_false]
  simp only [Matrix.smul_single, LinearMap.comp_apply]
  rw [← Matrix.single_add]
  congr 1
  simp [Matrix.entryLinearMap, mul_comm]
  change X a b = Complex.I * ((X a b).im : ℂ) + ((X a b).re : ℂ)
  rw [mul_comm, add_comm, Complex.re_add_im]
theorem inf_embedding_real_place (π : Cusp K (Fin n)) (w : RP K) : π.inf w.1.embedding = pz (restrictRealParameterToComplex (π.parR w)) := by
  have h : (InfinitePlace.mk w.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact w.2
  have e : (⟨_, h⟩ : RP K) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  rw [Cusp.inf, dif_pos h, e]
theorem inf_embedding_complex_place (π : Cusp K (Fin n)) (w : CP K) : π.inf w.1.embedding = pz (π.parC w) := by
  have h : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ : CP K) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  rw [Cusp.inf, dif_neg h, if_pos (by rw [InfinitePlace.mk_embedding]), e]
theorem inf_conjugate_embedding_complex_place (π : Cusp K (Fin n)) (w : CP K) :
    π.inf (ComplexEmbedding.conjugate w.1.embedding) = antiholomorphicExponents (π.parC w) := by
  have m : InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding) = w.1 := by
    rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
  have h : ¬ (InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding)).IsReal := by
    rw [m]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ : CP K) = w := Subtype.ext m
  have ne : ComplexEmbedding.conjugate w.1.embedding ≠ (InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding)).embedding := by
    rw [m]
    intro q
    exact (InfinitePlace.isComplex_iff.1 w.2) (ComplexEmbedding.isReal_iff.2 q)
  rw [Cusp.inf, dif_neg h, if_neg ne, e]
theorem placeR (d : ℕ) (C ε : ℝ) (hε : 0 < ε) (w : RP K) : ∃ U ∈ 𝓝 (1 : GL (Fin n) ℝ),
    ∀ (π : Cusp K (Fin n)) (D : Dat π), D.s = 0 → ∀ φ : π.1, φ.1 ∈ π.fin → HasPolynomialCompactTranslates d φ.1 → (∀ τ, ∀ x ∈ π.inf τ, ‖x‖ ≤ C) →
      ∀ g ∈ U, ‖D.E.ρ (jR w g) (D.i φ) - D.i φ‖ ≤ ε * ‖D.i φ‖ := by
  obtain ⟨B, hB⟩ := casimir_real_eq_smul n C
  obtain ⟨U, hU, h⟩ := place (K := K) (jR w) bR lR hbR (kR w) (coR w) d B ε hε
  refine ⟨U, hU, ?_⟩
  intro π D hs φ fin pol bd g hg
  refine h π D hs φ pol ?_ g hg
  obtain ⟨A, a0, ha, dcp, irr, sp⟩ := fin_subset_span_range_at_real_place D hs w
  obtain ⟨c, c1, c2⟩ := hB A a0 ha irr _ (keyR π w irr sp) (fun x hx => bd w.1.embedding x (by rwa [inf_embedding_real_place]))
  obtain ⟨r, ι, v, hι, e⟩ := dcp _ ((D.fin_iff φ).1 fin)
  have e' : D.i φ = SumOfImages₃ D.E A ι v := e
  refine ⟨A, r, ι, c, v, c1, hι, ?_, e'⟩
  intro u
  rw [← c2 u, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [bR, Matrix.conjTranspose_single, star_one]
theorem placeC (d : ℕ) (C ε : ℝ) (hε : 0 < ε) (w : CP K) : ∃ U ∈ 𝓝 (1 : GL (Fin n) ℂ),
    ∀ (π : Cusp K (Fin n)) (D : Dat π), D.s = 0 → ∀ φ : π.1, φ.1 ∈ π.fin → HasPolynomialCompactTranslates d φ.1 → (∀ τ, ∀ x ∈ π.inf τ, ‖x‖ ≤ C) →
      ∀ g ∈ U, ‖D.E.ρ (jC w g) (D.i φ) - D.i φ‖ ≤ ε * ‖D.i φ‖ := by
  obtain ⟨B, hB⟩ := casimir_complex_eq_smul n C
  obtain ⟨U, hU, h⟩ := place (K := K) (jC w) bC lC hbC (kC w) (coC w) d B ε hε
  refine ⟨U, hU, ?_⟩
  intro π D hs φ fin pol bd g hg
  refine h π D hs φ pol ?_ g hg
  obtain ⟨A, a0, ha, dcp, irr, sp⟩ := fin_subset_span_range_at_complex_place D hs w
  obtain ⟨c, c1, c2⟩ := hB A a0 ha irr _ (keyC π w irr sp) (fun x hx => bd w.1.embedding x (by rwa [inf_embedding_complex_place]))
    (fun x hx => bd (ComplexEmbedding.conjugate w.1.embedding) x (by rwa [inf_conjugate_embedding_complex_place]))
  obtain ⟨r, ι, v, hι, e⟩ := dcp _ ((D.fin_iff φ).1 fin)
  have e' : D.i φ = SumOfImages₃ D.E A ι v := e
  refine ⟨A, r, ι, c, v, c1, hι, ?_, e'⟩
  intro u
  rw [← c2 u, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  have m : Matrix.single b a (-Complex.I) = -Matrix.single b a Complex.I := by
    rw [Matrix.single_neg]
  simp only [bC, if_true, Bool.false_eq_true, if_false, Matrix.conjTranspose_single, star_one, Complex.star_def,
    Complex.conj_I, m, map_neg, LinearMap.neg_apply]
  abel
end TwistedTraceFormula.S.CasimirFiniteness
end
end
section
open Set Filter Topology Function Matrix NumberField
open AdelicSymplecticBasics (Pl)
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def PrincipalCongruenceLevelSet (e : Pl K → ℕ) (n : ℕ) : Set (GL (Fin n) (FiniteAdeles₄ K)) := {h | ∀ v, GeneralLinearGroup.map (ev v) h ∈ LocalPrincipalCongruenceSet v n (e v)}
theorem lvl_nhds (e : Pl K → ℕ) (hf : Set.Finite {v | e v ≠ 0}) : PrincipalCongruenceLevelSet e n ∈ 𝓝 (1 : GL (Fin n) (FiniteAdeles₄ K)) := by
  have h0 : (Kf K (Fin n) : Set _) ∈ 𝓝 (1 : GL (Fin n) (FiniteAdeles₄ K)) := Kf_open.mem_nhds (one_mem _)
  have N : ∀ v, ∀ᶠ g : GL (Fin n) (AdelicSymplecticBasics.Fv K v) in 𝓝 1, ∀ a b,
      ‖g.val a b - (1 : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv K v)) a b‖ ≤ ((SymplecticTransfer.qv v : ℝ) ^ e v)⁻¹ := fun v => by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have c : Continuous fun g : GL (Fin n) (AdelicSymplecticBasics.Fv K v) =>
        ‖g.val a b - (1 : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv K v)) a b‖ :=
      ((Units.continuous_val.matrix_elem a b).sub continuous_const).norm
    have q : (0 : ℝ) < (SymplecticTransfer.qv v : ℝ) := by exact_mod_cast SymplecticTransfer.residueCard_pos₃ v
    have p : 0 < ((SymplecticTransfer.qv v : ℝ) ^ e v)⁻¹ := by positivity
    filter_upwards [(c.tendsto 1).eventually (gt_mem_nhds (a := ((SymplecticTransfer.qv v : ℝ) ^ e v)⁻¹) (by simpa using p))] with g hg using hg.le
  have h2 : ∀ᶠ h : GL (Fin n) (FiniteAdeles₄ K) in 𝓝 1, ∀ v ∈ hf.toFinset, ∀ a b,
      ‖(cp v h).val a b - (1 : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv K v)) a b‖ ≤ ((SymplecticTransfer.qv v : ℝ) ^ e v)⁻¹ :=
    (Finset.eventually_all _).2 fun v _ => ((continuous_localComponent₂ v).tendsto' 1 1 (map_one _)).eventually (N v)
  filter_upwards [h0, h2] with h a b v
  refine ⟨mem_Kf.1 a v, fun i j => ?_⟩
  by_cases hv : e v = 0
  · rw [hv]
    have g := (SymplecticTransfer.mem_integralGLSubgroup.1 (mem_Kf.1 a v)).1 i j
    have o : ‖(1 : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv K v)) i j‖ ≤ 1 := by
      simpa using (SymplecticTransfer.mem_integralGLSubgroup.1 (one_mem (SymplecticTransfer.IntegralGLSubgroup v (Fin n)))).1 i j
    have := IsUltrametricDist.norm_add_le_max ((cp v h).val i j) (-(1 : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv K v)) i j)
    simpa [sub_eq_add_neg] using this.trans (max_le g (by simpa using o))
  · exact b v (by simpa using hv) i j
def Stab (φ : GA K (Fin n) → ℂ) : Subgroup (GL (Fin n) (FiniteAdeles₄ K)) where
  carrier := {h | ∀ a, φ (a * ((1, h) : GA K (Fin n))) = φ a}
  mul_mem' {x y} hx hy a := by
    have : a * ((1, x * y) : GA K (Fin n)) = a * ((1, x) : GA K (Fin n)) * ((1, y) : GA K (Fin n)) := by
      rw [mul_assoc]; congr 1; exact Prod.ext (by simp) rfl
    rw [this, hy, hx]
  one_mem' a := by
    have : ((1, 1) : GA K (Fin n)) = 1 := rfl
    rw [this, mul_one]
  inv_mem' {x} hx a := by
    have := hx (a * ((1, x⁻¹) : GA K (Fin n)))
    rw [← this, mul_assoc]
    have e : ((1, x⁻¹) : GA K (Fin n)) * ((1, x) : GA K (Fin n)) = 1 := Prod.ext (by simp) (by simp)
    rw [e, mul_one]
theorem fin_of {π : Cusp K (Fin n)} {φ : GA K (Fin n) → ℂ} (hφ : φ ∈ π.1) {e : Pl K → ℕ} {d : ℕ}
    (hf : Set.Finite {v | e v ≠ 0}) (lv : ∀ h ∈ PrincipalCongruenceLevelSet e n, ∀ a, φ (a * ((1, h) : GA K (Fin n))) = φ a)
    (pol : HasPolynomialCompactTranslates d φ) : φ ∈ π.fin := by
  classical
  refine ⟨hφ, ?_⟩
  have so : IsOpen (Stab φ : Set (GL (Fin n) (FiniteAdeles₄ K))) :=
    Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (lvl_nhds e hf) fun h hh => lv h hh)
  obtain ⟨t, -, ht⟩ := (Kf_compact (K := K) (ι := Fin n)).elim_nhds_subcover
    (fun x => {y | x⁻¹ * y ∈ Stab φ}) fun x _ => by
      have : Continuous fun y : GL (Fin n) (FiniteAdeles₄ K) => x⁻¹ * y := continuous_const.mul continuous_id
      exact (so.preimage this).mem_nhds (by simp [one_mem])
  obtain ⟨s, ee, -, h2⟩ := exists_finset_kType_interpolation K n d
  have : Set.Finite ((fun p : GL (Fin n) (FiniteAdeles₄ K) × ArchimedeanMaximalCompact₃ K n => rt (((1, p.1) : GA K (Fin n)) * p.2.1) φ) ''
      ((t : Set _) ×ˢ (s : Set _))) := ((t.finite_toSet).prod s.finite_toSet).image _
  haveI := FiniteDimensional.span_of_finite ℂ this
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun p : GL (Fin n) (FiniteAdeles₄ K) × ArchimedeanMaximalCompact₃ K n =>
    rt (((1, p.1) : GA K (Fin n)) * p.2.1) φ) '' ((t : Set _) ×ˢ (s : Set _)))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨k1, k2, k3⟩ := mem_adelicMaximalCompact.1 hk
  obtain ⟨c, hc, hc'⟩ := Set.mem_iUnion₂.1 (ht k3)
  let k' : ArchimedeanMaximalCompact₃ K n := ⟨(k.1, 1), k1, k2, rfl⟩
  have ex : rt k φ = ∑ y ∈ s, ee y k' • rt (((1, c) : GA K (Fin n)) * y.1) φ := funext fun a => by
    have e1 : a * k = a * ((1, c) : GA K (Fin n)) * k'.1 * ((1, c⁻¹ * k.2) : GA K (Fin n)) := by
      exact Prod.ext (by simp [k']) (by simp [k', mul_assoc])
    have e2 := h2 φ pol (a * ((1, c) : GA K (Fin n))) k'
    show φ (a * k) = _
    rw [e1, hc' (a * ((1, c) : GA K (Fin n)) * k'.1), e2]
    simp [Finset.sum_apply, rt, mul_assoc]
  show rt k φ ∈ _
  rw [ex]
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, y), ⟨hc, hy⟩, rfl⟩)
section sub
variable {H : Type} [Group H] [TopologicalSpace H] (E : URep H) (x : E.E)
theorem N_mul (g h : H) : ‖E.ρ (g * h) x - x‖ ≤ ‖E.ρ g x - x‖ + ‖E.ρ h x - x‖ := by
  have : E.ρ (g * h) x - x = E.ρ g (E.ρ h x - x) + (E.ρ g x - x) := by
    rw [map_sub, map_mul]; show E.ρ g (E.ρ h x) - x = _; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, add_comm]
end sub
open Classical in
theorem norm_piecewise_real_sub_le_card_mul (E : URep (GA K (Fin n))) (x : E.E) (a : RP K → GL (Fin n) ℝ) (δ : ℝ)
    (h : ∀ w, ‖E.ρ (jR w (a w)) x - x‖ ≤ δ) (S : Finset (RP K)) :
    ‖E.ρ (((S.piecewise a 1, 1), 1) : GA K (Fin n)) x - x‖ ≤ S.card * δ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : (((∅ : Finset (RP K)).piecewise a 1, 1), 1) = (1 : GA K (Fin n)) := by simp
    rw [this, map_one]; simp
  | insert w S hw ih =>
    have : ((((insert w S).piecewise a 1, 1), 1) : GA K (Fin n)) = jR w (a w) * ((S.piecewise a 1, 1), 1) := by
      refine Prod.ext (Prod.ext (funext fun u => ?_) (by simp [jR])) (by simp [jR])
      by_cases e : u = w
      · subst e; simp [jR, hw]
      · simp [jR, e, Finset.piecewise]
    rw [this, Finset.card_insert_of_notMem hw]
    refine (N_mul E x _ _).trans ?_
    push_cast
    linarith [h w]
open Classical in
theorem norm_piecewise_complex_sub_le_card_mul (E : URep (GA K (Fin n))) (x : E.E) (a : CP K → GL (Fin n) ℂ) (δ : ℝ)
    (h : ∀ w, ‖E.ρ (jC w (a w)) x - x‖ ≤ δ) (S : Finset (CP K)) :
    ‖E.ρ (((1, S.piecewise a 1), 1) : GA K (Fin n)) x - x‖ ≤ S.card * δ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : ((1, (∅ : Finset (CP K)).piecewise a 1), 1) = (1 : GA K (Fin n)) := by simp
    rw [this, map_one]; simp
  | insert w S hw ih =>
    have : (((1, (insert w S).piecewise a 1), 1) : GA K (Fin n)) = jC w (a w) * ((1, S.piecewise a 1), 1) := by
      refine Prod.ext (Prod.ext (by simp [jC]) (funext fun u => ?_)) (by simp [jC])
      by_cases e : u = w
      · subst e; simp [jC, hw]
      · simp [jC, e, Finset.piecewise]
    rw [this, Finset.card_insert_of_notMem hw]
    refine (N_mul E x _ _).trans ?_
    push_cast
    linarith [h w]
theorem near (e : Pl K → ℕ) (d : ℕ) (C : ℝ) (hf : Set.Finite {v | e v ≠ 0}) : ∃ U ∈ 𝓝 (1 : GA K (Fin n)),
    ∀ (π : Cusp K (Fin n)) (D : Dat π), D.s = 0 → ∀ φ : π.1, φ.1 ∈ π.fin → HasPolynomialCompactTranslates d φ.1 →
      (∀ h ∈ PrincipalCongruenceLevelSet e n, ∀ a, φ.1 (a * ((1, h) : GA K (Fin n))) = φ.1 a) → (∀ τ, ∀ x ∈ π.inf τ, ‖x‖ ≤ C) →
      ∀ g ∈ U, ‖D.E.ρ g (D.i φ) - D.i φ‖ ≤ 1 / 4 * ‖D.i φ‖ := by
  classical
  set m : ℝ := Fintype.card (RP K) + Fintype.card (CP K) + 1 with hm
  have m0 : 0 < m := by positivity
  have ε0 : 0 < 1 / (4 * m) := by positivity
  choose UR hUR hR using fun w : RP K => placeR (K := K) (n := n) d C (1 / (4 * m)) ε0 w
  choose UC hUC hC using fun w : CP K => placeC (K := K) (n := n) d C (1 / (4 * m)) ε0 w
  refine ⟨{g | (∀ w, g.1.1 w ∈ UR w) ∧ (∀ w, g.1.2 w ∈ UC w) ∧ g.2 ∈ PrincipalCongruenceLevelSet e n}, ?_, ?_⟩
  · have c1 : ∀ w, ∀ᶠ g : GA K (Fin n) in 𝓝 1, g.1.1 w ∈ UR w := fun w =>
      ((show Continuous fun g : GA K (Fin n) => g.1.1 w by fun_prop).tendsto' 1 1 rfl).eventually (hUR w)
    have c2 : ∀ w, ∀ᶠ g : GA K (Fin n) in 𝓝 1, g.1.2 w ∈ UC w := fun w =>
      ((show Continuous fun g : GA K (Fin n) => g.1.2 w by fun_prop).tendsto' 1 1 rfl).eventually (hUC w)
    have c3 : ∀ᶠ g : GA K (Fin n) in 𝓝 1, g.2 ∈ PrincipalCongruenceLevelSet e n :=
      ((show Continuous fun g : GA K (Fin n) => g.2 by fun_prop).tendsto' 1 1 rfl).eventually (lvl_nhds e hf)
    filter_upwards [eventually_all.2 c1, eventually_all.2 c2, c3] with g a b c using ⟨a, b, c⟩
  intro π D hs φ fin pol lv bd g hg
  obtain ⟨g1, g2, g3⟩ := hg
  have a1 := norm_piecewise_real_sub_le_card_mul D.E (D.i φ) g.1.1 (1 / (4 * m) * ‖D.i φ‖) (fun w => hR w π D hs φ fin pol bd _ (g1 w)) Finset.univ
  have a2 := norm_piecewise_complex_sub_le_card_mul D.E (D.i φ) g.1.2 (1 / (4 * m) * ‖D.i φ‖) (fun w => hC w π D hs φ fin pol bd _ (g2 w)) Finset.univ
  have f0 : D.E.ρ ((1, g.2) : GA K (Fin n)) (D.i φ) = D.i φ := by
    rw [← i_rt_eq_rho_i D hs]
    exact congrArg D.i (Subtype.ext (funext fun a => lv _ g3 a))
  generalize D.i φ = x at a1 a2 f0 ⊢
  have eg : g = ((g.1.1, 1), 1) * ((1, g.1.2), 1) * (1, g.2) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  simp only [Finset.piecewise_univ, Finset.card_univ] at a1 a2
  have a3 := N_mul D.E x (((g.1.1, 1), 1) * ((1, g.1.2), 1) : GA K (Fin n)) (1, g.2)
  have a4 := N_mul D.E x (((g.1.1, 1), 1) : GA K (Fin n)) ((1, g.1.2), 1)
  rw [← eg, f0, sub_self, norm_zero, add_zero] at a3
  refine a3.trans (a4.trans ((add_le_add a1 a2).trans ?_))
  have : (Fintype.card (RP K) : ℝ) * (1 / (4 * m) * ‖x‖) + Fintype.card (CP K) * (1 / (4 * m) * ‖x‖) =
      ((m - 1) / m) * (1 / 4 * ‖x‖) := by
    rw [hm]; field_simp; ring
  rw [this]
  have q : (m - 1) / m ≤ 1 := by rw [div_le_one m0]; linarith
  exact (mul_le_mul_of_nonneg_right q (mul_nonneg (by norm_num) (norm_nonneg x))).trans_eq (one_mul _)
end TwistedTraceFormula.S.CasimirFiniteness
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.LeviCongruenceConjugation
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (Blocks IntegralGLSubgroup unif tμ)
open SymplecticTransfer.HeckeIntegralRelation (borel_exists_leviComponent_unitriangular_mul_diag)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL tG pj)
open UnitaryConverseTheorem (Lev leviLocalToNormOne HasLeviComponent₂)
open UnitaryConverseTheorem.B (keyQ inParabolicWithLeviPart_localEmbedding inParabolicWithLeviPart_localEmbedding_block mul_localEmbedding_comm_of_component_eq_one localLeviHom open_of SplitCentreHom)
open LocalHarmonicAnalysis.NumberFieldFlath (cA isLocalProductRight_finitePlace)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem dec (l : Lev n) (v : Pl K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) : ∃ (b : AutomorphicRepresentationsGL.GA K (Fin n)) (k : GL (Fin n) (Fv K v))
    (y : UnitaryConverseTheorem.L1 K l) (p : AutomorphicRepresentationsGL.GA K (Fin n)) (t : Fin l.β.r → ℝ), cA v b = 1 ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ HasLeviComponent₂ l y p ∧
      a = p * (SplitCentreHom K l (.ofAdd t) * (b * finitePlaceEmbeddingGL v k)) := by
  obtain ⟨⟨b, hb⟩, g₀, rfl⟩ := (isLocalProductRight_finitePlace v).surj a
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := SymplecticTransfer.iwasawa_GL g₀
  obtain ⟨m, hl⟩ := borel_exists_leviComponent_unitriangular_mul_diag (β := l.β) hu fun i => unif v ^ μ i
  obtain ⟨p, hp, e⟩ := keyQ (inParabolicWithLeviPart_localEmbedding_block hl)
  refine ⟨b, k, _, p, fun i => tG (finitePlaceEmbeddingGL v (UnitaryConverseTheorem.B.sL l _ i (m i))), hb, hk, hp, ?_⟩
  show b * finitePlaceEmbeddingGL v _ = _
  rw [map_mul, ← mul_assoc, mul_localEmbedding_comm_of_component_eq_one hb, mul_assoc, show u * tμ n v μ = u * SymplecticTransfer.dg fun i => unif v ^ μ i from rfl, e, mul_assoc]
theorem inQA_levi_of_integral (l : Lev n) {v : Pl K} {m : ∀ i, GL (Fin (l.m i)) (Fv K v)} (hm : ∀ i, m i ∈ IntegralGLSubgroup v (Fin (l.m i))) :
    HasLeviComponent₂ l (leviLocalToNormOne l v m) (finitePlaceEmbeddingGL v (l.β.levi fun i => l.r _ i (m i))) := by
  obtain ⟨p', hp', e'⟩ := keyQ (inParabolicWithLeviPart_localEmbedding (g := m) (Blocks.hasLeviComponent_levi (fun i => l.r _ i (m i))))
  have t0 : (fun i => tG (finitePlaceEmbeddingGL v (m i))) = 0 := funext fun i => LocalHarmonicAnalysis.NumberFieldFlath.tG_eq_zero_of_mem_KA (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral (hm i))
  rw [t0, ofAdd_zero, map_one, mul_one] at e'
  rw [e']
  exact hp'
theorem kill {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E ≃ₗᵢ[ℂ] E) (c : ℂ) (x : E) (h : x = 0) :
    T (c • x) = 0 := by simp [h]
theorem conj_eq {v : Pl K} {b : AutomorphicRepresentationsGL.GA K (Fin n)} (hb : cA v b = 1) (L k : GL (Fin n) (Fv K v)) :
    finitePlaceEmbeddingGL v L * (b * finitePlaceEmbeddingGL v k) = (b * finitePlaceEmbeddingGL v k) * finitePlaceEmbeddingGL v (k⁻¹ * L * k) := by
  rw [← mul_assoc, ← mul_localEmbedding_comm_of_component_eq_one hb, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  congr 2
  group
end gen
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem isArchimedeanSplitCentral_AL (l : Lev n) (t : Fin l.β.r → ℝ) : IsArchimedeanSplitCentral (K := K) l t (SplitCentreHom K l (.ofAdd t)) := by
  refine ⟨fun w a b => ?_, fun w a b => ?_, ?_⟩
  · show (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR w) (SymplecticTransfer.dg fun a => UnitaryConverseTheorem.B.eU (t (l.β.blk a)))).val a b = _
    by_cases h : a = b <;> simp [h, SymplecticTransfer.dg, UnitaryConverseTheorem.B.eU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, LocalHarmonicAnalysis.FlathNumberField.eR]
  · show (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (SymplecticTransfer.dg fun a => UnitaryConverseTheorem.B.eU (t (l.β.blk a)))).val a b = _
    by_cases h : a = b <;> simp [h, SymplecticTransfer.dg, UnitaryConverseTheorem.B.eU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, LocalHarmonicAnalysis.FlathNumberField.eC]
  · exact (SymplecticTransfer.map_diagonalGL₂ _ _).trans ((congrArg SymplecticTransfer.dg (funext fun a => Units.ext rfl)).trans SymplecticTransfer.diagonalGL_one₃)
theorem loc_x {l : Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E} {v : Pl K} (hΦ : IsInducedRepresentationElement l z R Φ) (C : ∀ i, Set (GL (Fin (l.m i)) (Fv K v)))
    (ck : ∀ i, C i ⊆ IntegralGLSubgroup v (Fin (l.m i)))
    (hinv : ∀ m : (∀ i, GL (Fin (l.m i)) (Fv K v)), (∀ i, m i ∈ C i) → ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ a,
      Φ (a * finitePlaceEmbeddingGL v (k⁻¹ * l.β.levi (fun i => l.r _ i (m i)) * k)) = Φ a) :
    ∃ x : R.B.E, x ≠ 0 ∧ ∀ m' : (∀ i, GL (Fin (l.m i)) (Fv K v)), (∀ i, m' i ∈ C i) → R.B.ρ (leviLocalToNormOne l v m') x = x := by
  obtain ⟨a, ha⟩ := hΦ.ne
  obtain ⟨b, k, y, p, t, hb, hk, hp, e⟩ := dec l v a
  refine ⟨Φ (b * finitePlaceEmbeddingGL v k), fun h0 => ha ?_, fun m' hm => ?_⟩
  · have h2 : Φ (SplitCentreHom K l (.ofAdd t) * (b * finitePlaceEmbeddingGL v k)) = Complex.exp (eA K l z t) • Φ (b * finitePlaceEmbeddingGL v k) :=
      hΦ.eqvA t _ (b * finitePlaceEmbeddingGL v k) (isArchimedeanSplitCentral_AL l t)
    have h3 := hΦ.eqv _ _ (SplitCentreHom K l (.ofAdd t) * (b * finitePlaceEmbeddingGL v k)) hp
    rw [← e, h2] at h3
    exact h3.trans (kill _ _ _ h0)
  · have h1 := hΦ.eqv _ _ (b * finitePlaceEmbeddingGL v k) (inQA_levi_of_integral l fun i => ck i (hm i))
    exact h1.symm.trans ((congrArg Φ (conj_eq hb _ k)).trans (hinv m' hm k hk _))
theorem loc_fix {l : Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {z : Fin l.β.r → ℂ} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E} {v : Pl K} (hΦ : IsInducedRepresentationElement l z R Φ) (C : ∀ i, Set (GL (Fin (l.m i)) (Fv K v)))
    (c1 : ∀ i, (1 : GL (Fin (l.m i)) (Fv K v)) ∈ C i) (cn : ∀ i, C i ∈ 𝓝 (1 : GL (Fin (l.m i)) (Fv K v)))
    (ck : ∀ i, C i ⊆ IntegralGLSubgroup v (Fin (l.m i)))
    (hinv : ∀ m : (∀ i, GL (Fin (l.m i)) (Fv K v)), (∀ i, m i ∈ C i) → ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ a,
      Φ (a * finitePlaceEmbeddingGL v (k⁻¹ * l.β.levi (fun i => l.r _ i (m i)) * k)) = Φ a) (i : Fin l.β.r) :
    ∃ y : ((ρ i).loc v).Y, y ≠ 0 ∧ ∀ k ∈ C i, ((ρ i).loc v).π k y = y := by
  obtain ⟨x, x0, inv⟩ := loc_x R hΦ C ck hinv
  have op : IsOpen {g | R.B.ρ (leviLocalToNormOne l v g) x = x} := open_of R.B (localLeviHom l v) (by
    filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt.preimage_mem_nhds (cn i)] with m' hm
    exact inv m' hm)
  obtain ⟨q, q1, q2⟩ := R.loc v x x0 op
  obtain ⟨lam, hl'⟩ := SymplecticTransfer.exists_contr q1 i
  refine ⟨_, hl', fun k' hk' => ?_⟩
  let mm : ∀ j, GL (Fin (l.m j)) (Fv K v) := Pi.mulSingle i k'
  have mC : ∀ j, mm j ∈ C j := fun j => by
    by_cases h : j = i
    · subst h; simpa [mm] using hk'
    · simpa [mm, Pi.mulSingle_eq_of_ne h] using c1 j
  have t1 := q2 x mm op
  rw [inv mm mC] at t1
  have e4 := SymplecticTransfer.contr_map lam i (fun j => ((ρ j).loc v).π (mm j))
    (fun j h => by simp only [mm, Pi.mulSingle_eq_of_ne h, map_one]; rfl) (q x)
  rw [← t1] at e4
  simpa [mm] using e4.symm
end TwistedTraceFormula.S.LeviCongruenceConjugation
end
end
