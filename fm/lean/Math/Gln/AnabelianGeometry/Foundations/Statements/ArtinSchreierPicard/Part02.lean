import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.ProLSectionsOverRationals
abbrev M2 (l : ℕ) [Fact l.Prime] := Matrix (Fin 2) (Fin 2) ℂ_[l]
structure PicardTorsionBasis (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] where
  w : ℕ
  b : (Fin w → ℚ_[l]) →+ Pic k F
  ker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1
  rng : ∀ (x : Pic k F) (r : ℕ), l ^ r • x = 0 → ∃ v, b v = x
section D
variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
def PicardTorsionBasis.mt (T : PicardTorsionBasis l Ω F) (f : Pic Ω F →+ Pic Ω F) : Matrix (Fin T.w) (Fin T.w) ℂ_[l] :=
  (epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)).map (algebraMap ℚ_[l] ℂ_[l])
def PicardTorsionBasis.m (T : PicardTorsionBasis l Ω F) (s : ConstantPreservingAut₃ Ω F) := T.mt (Pic.push s)
abbrev PicardTorsionPairMatrix (T : PicardTorsionBasis l Ω F) := Matrix (Fin T.w) (Fin 2) ℂ_[l]
abbrev OnK (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) := PadicSections.V.ActsOnConstantsBy s g
def hh {R : Type} [CommRing R] (l j m : ℕ) (y z : R) : R := z * (z - y) ^ l ^ j * (z - 1) ^ (l ^ m - l ^ j)
structure Cv (l j m : ℕ) (y : Ω) (z w : F) : Prop where
  par : l.Prime ∧ l ≠ 2 ∧ 1 ≤ j ∧ j < m ∧ (l : Ω) ≠ 0 ∧ y ≠ 1 ∧ IsAlgClosed Ω ∧ PadicSections.V.IsCharZeroOrAlgOverFinite Ω
  gen : Transcendental Ω z ∧ IntermediateField.adjoin Ω {z, w} = ⊤ ∧ w ^ l ^ m = hh l j m (algebraMap Ω F y) z
def FixesBaseScalesFibre (z w : F) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (ξ : Ω) : Prop := OnK s g ∧ s.σ z = z ∧ s.σ w = algebraMap Ω F ξ * w
def ActsByTwistedInvolution (y : Ω) (z w : F) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (β : Ω) : Prop := OnK s g ∧ s.σ z * z = algebraMap Ω F y ∧
  s.σ w * w = algebraMap Ω F β * (s.σ z - 1) * (z - 1)
def Cor (a : Pic Ω F →+ Pic Ω F) : Prop := ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra Ω (E i)),
  (∀ i, IsFunField Ω (E i)) ∧ ∃ (p q : ∀ i, F →ₐ[Ω] E i) (c : Fin r → ℤ), ∀ (D : HDiv Ω F) (D' : ∀ i, HDiv Ω (E i)) (D'' : Fin r → HDiv Ω F),
    (∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (p i) D (D' i) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q i) (D' i) (D'' i)) → a (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ i, c i • D'' i)
variable (j : Ω →+* ℂ_[l]) (k : FinitePadicSubfield l)
structure Ac (τ : Au l → ConstantPreservingAut₃ Ω F) : Prop where
  ff : IsAlgClosed Ω ∧ IsFunField Ω F ∧ ∀ c ∈ k.1, c ∈ j.range
  mul : ∀ σ σ', IsIsometryFixingField k σ → IsIsometryFixingField k σ' → (τ (σ * σ')).σ = (τ σ).σ * (τ σ').σ
  cst : ∀ σ, IsIsometryFixingField k σ → ∀ c, ∃ c', (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ j c' = σ (j c)
  smooth₅ : ∀ z, HoldsOnOpenSubgroup₂ fun σ => (τ σ).σ z = z
def Fx (J : Finset F) (s : ConstantPreservingAut₃ Ω F) : Prop := ∀ z ∈ J, s.σ z = z
def FrobeniusEigenRelationSubgroup (J : Finset F) : AddSubgroup (Pic Ω F) := AddSubgroup.closure {x | ∃ (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (f : ℕ) (D : HDiv Ω F),
  0 < f ∧ Fx J s ∧ OnK s g ∧ (∀ c, (‖j c‖ ≤ 1 ↔ ‖j (g c)‖ ≤ 1) ∧ (‖j c‖ ≤ 1 → ‖j (g c - c ^ l ^ (4 * f))‖ < 1)) ∧ D.deg = 0 ∧
    x = QuotientAddGroup.mk (HDiv.push s D - l ^ (2 * f) • D)}
def CommutatorNotUnipotent₂ (τ : Au l → ConstantPreservingAut₃ Ω F) (a : Pic Ω F →+ Pic Ω F) (P : Polynomial ℤ) : Prop := ∃ (p : ℕ) (σ σ' : Au l) (J : Finset F), p.Prime ∧ p ≠ l ∧ IsIsometryFixingField k σ ∧ IsIsometryFixingField k σ' ∧
  ∀ c : ℕ, ∃ (x : Pic Ω F) (N : ℕ), p ^ N • x = 0 ∧ Polynomial.aeval (a.toIntLinearMap : Module.End ℤ _) P x = 0 ∧
    p ^ c • ((((Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x ∉ FrobeniusEigenRelationSubgroup j J
structure Lo (τ : Au l → ConstantPreservingAut₃ Ω F) (T : PicardTorsionBasis l Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) : Prop where
  ac : Ac j k τ
  au : ∃ (n : ℕ) (s : Fin n → ConstantPreservingAut₃ Ω F), (∀ i, OnK (s i) 1) ∧ a = ∑ i, Pic.push (s i)
  cm : ∀ σ, IsIsometryFixingField k σ → T.m (τ σ) * T.mt a = T.mt a * T.m (τ σ)
  rk : Module.finrank ℂ_[l] (Module.End.eigenspace (Matrix.toLin' (T.mt a)) θ) ≤ 2
  ir : ∃ P : Polynomial ℤ, P.Monic ∧ P.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ ∧ CommutatorNotUnipotent₂ j k τ a P
def IsTwistedFamilyMember (τ : Au l → ConstantPreservingAut₃ Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) : Prop := ∃ (i m : ℕ) (y ξ : Ω) (z w : F) (ζ ζ' : ConstantPreservingAut₃ Ω F) (θ₀ : ℂ_[l]),
  Cv l i m y z w ∧ IsPrimitiveRoot ξ (l ^ m) ∧ IsPrimitiveRoot θ₀ (l ^ m) ∧ FixesBaseScalesFibre z w ζ 1 ξ ∧ FixesBaseScalesFibre z w ζ' 1 ξ⁻¹ ∧
  (∀ σ, IsIsometryFixingField k σ → ∃ g β, FixesBaseScalesFibre z w (τ σ) g β ∨ ActsByTwistedInvolution y z w (τ σ) g β) ∧
  if y = 0 then a = Pic.push ζ + Pic.push ζ' ∧ θ = θ₀ + θ₀⁻¹ else a = Pic.push ζ ∧ θ = θ₀
def ColumnsSpanEigenspace (T : PicardTorsionBasis l Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) {d : ℕ} (B : Fin d → PicardTorsionPairMatrix T) : Prop :=
  (∀ i, T.mt a * B i = θ • B i) ∧ (∀ v, (T.mt a - θ • 1) ^ 2 *ᵥ v = 0 → T.mt a *ᵥ v = θ • v) ∧ ∀ v, T.mt a *ᵥ v = θ • v → ∃ c : Fin d → Fin 2 → ℂ_[l], v = ∑ i, B i *ᵥ c i
def rc {W : Subgroup AbsoluteGaloisGroupRat₃} (r : W →* GL (Fin 2) (PadicAlgCl l)) (g : AbsoluteGaloisGroupRat₃) : M2 l :=
  if h : g ∈ W then (r ⟨g, h⟩).1.map (algebraMap (PadicAlgCl l) ℂ_[l]) else 1
def Gd (W : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)) (θ : ℂ_[l]) : Prop :=
  PadicProModularity.IsEisensteinTraceRep l W S r ∧ (∀ g : W, (r g).1.det = PadicProModularity.cy l g.1) ∧
  (∀ W' ≤ W, IsOpen (W' : Set AbsoluteGaloisGroupRat₃) → ∀ v ≠ 0, ∃ g ∈ W', ∀ c : ℂ_[l], rc r g *ᵥ v ≠ c • v) ∧
  ∀ (p f : ℕ) (g : AbsoluteGaloisGroupRat₃) u, g ∈ W → p.Prime → UnramifiedTowerFamily.Off S u → HE.Fr p g u f → ∃ Q : Polynomial ℚ, (rc r g).trace = Polynomial.aeval θ Q
def IsPotentiallyModular (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (PadicAlgCl l)) : Prop := ∃ (jj : RealQuadraticModularity.Qb →+* PadicAlgCl l) (W' : Subgroup AbsoluteGaloisGroupRat₃)
  (_ : NumberField (RealQuadraticModularity.Fx W')), PrimeExponentGaloisCohomology.RealCyclicPrimeChain W W' ∧ 2 ≤ Module.finrank ℚ (RealQuadraticModularity.Fx W') ∧ PadicProModularity.HasAssociatedEigensystem l jj W W' r
def IsAutOverGaloisElement (i : SectionDatumSenTheory.Qb →+* Ω) (g : Ω ≃+* Ω) (h : AbsoluteGaloisGroupRat₃) : Prop := ∀ c, g (i c) = i (h c)
def Lr (i : SectionDatumSenTheory.Qb →+* Ω) (τ : Au l → ConstantPreservingAut₃ Ω F) (T : PicardTorsionBasis l Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) {W : Subgroup AbsoluteGaloisGroupRat₃}
    (r : W →* GL (Fin 2) (PadicAlgCl l)) (A : PicardTorsionPairMatrix T) : Prop := T.mt a * A = θ • A ∧
  ∀ σ, IsIsometryFixingField k σ → rs (j.comp i) σ ∈ W ∧ T.m (τ σ) * A = A * rc r (rs (j.comp i) σ)
end D
def SupercuspidalFormOnJacobian : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₃) S (r : W →* GL (Fin 2) (PadicAlgCl l)) (θ : ℂ_[l]), l ≠ 2 → Gd W S r θ → IsPotentiallyModular W r →
  ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l]) (i : SectionDatumSenTheory.Qb →+* Ω) (k : FinitePadicSubfield l) τ (T : PicardTorsionBasis l Ω F) a A,
    Lo j k τ T a θ → Lr j k i τ T a θ r A → A ≠ 0 →
  ∃ (X : Type) (_ : Field X) (_ : Algebra Ω X) (J : Finset X) (T' : PicardTorsionBasis l Ω X) (a' : Pic Ω X →+ Pic Ω X) (N d : ℕ) (B : Fin d → PicardTorsionPairMatrix T'),
    IsFunField Ω X ∧ IntermediateField.adjoin Ω (J : Set X) = ⊤ ∧ Cor a' ∧ N ≠ 0 ∧ ColumnsSpanEigenspace T' a' (N * θ) B ∧ B ≠ 0 ∧
    ∀ g h, h ∈ W → IsAutOverGaloisElement i g h → ∃ s, OnK s g ∧ Fx J s ∧ T'.m s * T'.mt a' = T'.mt a' * T'.m s ∧ ∀ n, T'.m s * B n = B n * rc r h
def LocalMapsFromCorrespondences : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F X : Type) [Field Ω] [Field F] [Field X] [Algebra Ω F] [Algebra Ω X] (j : Ω →+* ℂ_[l]) (k : FinitePadicSubfield l)
    τ τ' (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω X) a a' (θ : ℂ_[l]) (N d : ℕ) (A : PicardTorsionPairMatrix T) (B : Fin d → PicardTorsionPairMatrix T') (ρ : Au l → M2 l), l ≠ 2 →
  Lo j k τ T a θ → IsTwistedFamilyMember k τ a θ → T.mt a * A = θ • A → Ac j k τ' → Cor a' → N ≠ 0 → ColumnsSpanEigenspace T' a' (N * θ) B →
  B ≠ 0 → (∀ σ, IsIsometryFixingField k σ → (ρ σ).det = chi σ ∧ T.m (τ σ) * A = A * ρ σ ∧ T'.m (τ' σ) * T'.mt a' = T'.mt a' * T'.m (τ' σ) ∧ ∀ n, T'.m (τ' σ) * B n = B n * ρ σ) →
  ∃ (J : Finset F) (J' : Finset X), ∀ g s s' (M : M2 l), OnK s g → OnK s' g → Fx J s → Fx J' s' →
    (∀ n, T'.m s' * B n = B n * M) → T.m s * A = A * M
def ModularLocalMapConsequence : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₃) S (r : W →* GL (Fin 2) (PadicAlgCl l)) (θ : ℂ_[l]), l ≠ 2 → Gd W S r θ → IsPotentiallyModular W r →
  ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l]) (i : SectionDatumSenTheory.Qb →+* Ω) (k : FinitePadicSubfield l) τ (T : PicardTorsionBasis l Ω F) a A,
    Lo j k τ T a θ → IsTwistedFamilyMember k τ a θ → Lr j k i τ T a θ r A → ∃ J : Finset F, ∀ g h s, h ∈ W → IsAutOverGaloisElement i g h → OnK s g → Fx J s → T.m s * A = A * rc r h
def GLo : Prop := SupercuspidalFormOnJacobian → LocalMapsFromCorrespondences → ModularLocalMapConsequence
def ArtinSchreierPicardImplication : Prop := (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → PrimeExponentGaloisCohomology.M2 l) → ModularLocalMapConsequence → OddPrimeMatrixDatumProposition
end PadicSections.G.ArtinSchreierPicard
