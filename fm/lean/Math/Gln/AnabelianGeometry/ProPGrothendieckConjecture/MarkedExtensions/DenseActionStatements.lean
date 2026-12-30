import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SenTheoryCharts (Qb)
def DenseActionOverFiniteFieldCurve : Prop := ∀ q g : ℕ, q.Prime → q ≠ 2 → 2 ≤ g → ¬ ForAllFunctionFieldQuotients fun p _ B _ _ _ W => p = q → ∀ (F E : Type) [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E] (M : Mx W.χ g 0 F E) hy ct,
  ¬ (HyperbolicMarkedExtension.mk B F E W.χ M hy ct).IsZariskiDenseInSymplectic (W.G.comap M.π.toMonoidHom)
def DenseExampleInPositiveCharacteristic : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (l : ℕ) (_ : Fact l.Prime), l ≠ p ∧ ¬ ForAllUnramifiedExtensions p (ZMod l) g 0 fun X D => X.HasInfiniteOrderExponent → ¬ X.IsZariskiDenseInSymplectic D
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E Ω : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] [Field Ω] {χ : B →* ℤ_[p]ˣ}
def IsActionOfLift (M : Mx χ g n F E) (b : B) (κ : F → F) : Prop := ∃ e, M.π e = b ∧ ∀ q, M.j (κ q) = e * M.j q * e⁻¹
def IsZariskiDenseSetOfMaps (a b : Fin g → F) (Γ : Set (F → F)) : Prop := ∃ l : Fin g ⊕ Fin g → F →ₜ* Multiplicative ℤ_[p], (∀ k i, (l k (Sum.elim a b i)).toAdd = if i = k then 1 else 0) ∧
  ∀ f : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) ℚ_[p], (∀ c ∈ Γ, f.eval (fun x => ((l x.2 (c (Sum.elim a b x.1))).toAdd : ℚ_[p])) = 0) →
    ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], f.eval (fun x => A x.1 x.2) = 0
def IsInertiaMap (O : ValuationSubring Ω) (s : Ω → Ω) : Prop := ∀ y ∈ O, O.valuation (s y - y) < 1
def Gd {L : Type} [Field L] [Algebra L Ω] {χ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ} (M : Mx χ g n F E) (c : Finset Ω) : Prop := ∀ O : ValuationSubring Ω, (c : Set Ω) ⊆ O → ∀ s : Ω ≃ₐ[L] Ω, IsInertiaMap O s → IsActionOfLift M s id
end
def ForAllTranscendentalElements (T : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], L → Prop) : Prop := ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x : L), Transcendental K x → T K L x
def GaussPoints₂ : Prop := ForAllTranscendentalElements fun K L _ _ _ x => ∀ O : ValuationSubring K, (∃ R, LiesOverGaussPoint O x R) ∧ ∀ R, LiesOverGaussPoint O x R → (∀ f : K[X], (aeval x f ∈ R ↔ ∀ i, f.coeff i ∈ O) ∧ (R.valuation (aeval x f) < 1 ↔ ∀ i, O.valuation (f.coeff i) < 1)) ∧
  (∀ u ∈ K⟮x⟯, u ∈ R → ∃ f h : K[X], aeval x f ∈ R ∧ R.valuation (aeval x h) = 1 ∧ u = aeval x f / aeval x h) ∧ ∀ z : L, IsAlgebraic K⟮x⟯ z → z ≠ 0 → ∃ a, R.valuation (algebraMap K L a * z) = 1
def IrreducibilitySpreadsOut : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (P : K[X][X]), P.Monic → Irreducible P → ∃ c : Finset K, ∀ A : Subring K, (c : Set K) ⊆ A → ∃ P' : A[X][X], P'.Monic ∧
  P'.map (mapRingHom A.subtype) = P ∧ ∀ (k : Type) [Field k] (φ : A →+* k), Irreducible (P'.map (mapRingHom φ))
def PowerBasisAtGaussPoints : Prop := ForAllTranscendentalElements fun K L _ _ _ x => ∀ z : L, IsAlgebraic K⟮x⟯ z → ∃ c : Finset K, ∀ (O : ValuationSubring K) R, (c : Set K) ⊆ O → LiesOverGaussPoint O x R → z ∈ R ∧
  ∀ u ∈ K⟮x, z⟯, u ∈ R → ∃ f : K⟮x⟯[X], (∀ i, (f.coeff i).1 ∈ R) ∧ u = aeval z f
def PlaceWithPrimeResidueField : Prop := ∀ (p : ℕ) [Fact p.Prime] (c : Finset (Qb p)), ∃ (l : ℕ) (k : Subfield (Qb p)) (O : ValuationSubring (Qb p)), l.Prime ∧ Algebra.IsAlgebraic k (Qb p) ∧ (c : Set (Qb p)) ⊆ O ∧
  O.valuation l < 1 ∧ ∀ a ∈ k, a ∈ O → ∃ m : ℕ, O.valuation (a - m) < 1
def PencilAndTower : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (X : SenTheoryCharts.ClosedCurveField p) (t : X.Ω) (Y : ClosedProPSurfaceGroup p) (T : ProPGrothendieck.BranchedGaloisCover X.Ω Y.Q) (x y : T.KK) (B : Finset T.KK), Transcendental (Qb p) t ∧ Y.g = g ∧ T.IsFreeOnPlacesWithGenus Y.g ∧
  (B : Set _) = {x, y} ∧ Transcendental X.Ω x ∧ X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤ ∧ (∀ σ : RingAut X.Ω, σ t = t → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ B) ∧
  IsZariskiDenseSetOfMaps (p := p) Y.a Y.b {c | ∃ (s : X.Ω ≃ₐ[(Qb p)⟮t⟯] X.Ω) (τ : _) (κ : _), T.LiesOverWithActionFixing s τ κ B ∧ c = κ}
def GroupOfModel : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun p _ Y k _ _ _ T => ∀ (L : Type) [Field L] [Algebra L k] [Algebra.IsAlgebraic L k] (B : Finset T.KK), Nonempty (k →+* Qb p) → adjoin k B = fx k T.af ⊤ →
  (∀ s : k ≃ₐ[L] k, ∃ τ κ, T.LiesOverWithActionFixing s τ κ B) → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (M : Mx (cy p L k) Y.g 0 Y.Q E), M.S.a = Y.a ∧ M.S.b = Y.b ∧ ∀ s c, IsActionOfLift M s c ↔ ∃ τ κ, T.LiesOverWithActionFixing s τ κ B ∧ c = κ
def UniqueGaussPointNoInertia : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun _ _ _ k _ _ _ T => ∀ x ∈ fx k T.af ⊤, Transcendental k x → ∃ c : Finset k, ∀ (O : ValuationSubring k) R, (c : Set k) ⊆ O → LiesOverGaussPoint O x R →
  ∀ d, SurfaceActionWeightCriterion.PreservesValuationSubring₃ (T.af d) R ∧ (IsInertiaMap R (T.af d) → d = 1)
def InertiaLiftsToCentralizer : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun _ _ _ k _ _ _ T => ∀ (x y : T.KK) (B : Finset T.KK), (B : Set _) = {x, y} → Transcendental k x → k⟮x, y⟯ = fx k T.af ⊤ → ∃ c : Finset k, ∀ O : ValuationSubring k, (c : Set k) ⊆ O →
  ∀ (L : Type) [Field L] [Algebra L k] [Algebra.IsAlgebraic L k] (s : k ≃ₐ[L] k) τ κ, IsInertiaMap O s → T.LiesOverWithActionFixing s τ κ B → ∃ τ', T.LiesOverWithActionFixing s τ' 1 B
def DensityAtFiniteLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0), p ≠ 2 → X.χ = 1 → X.IsZariskiDenseInSymplectic ⊤ → ∃ U : OpenSubgroup X.B, ∀ H : Subgroup X.B, IsClosed (H : Set X.B) → (∀ b, ∃ h ∈ H, h⁻¹ * b ∈ U) →
  X.IsZariskiDenseInSymplectic (H.comap X.M.π.toMonoidHom)
def FamilyOverSmallFields : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (X : SenTheoryCharts.ClosedCurveField p) (t : X.Ω) (c : Finset X.Ω) (c' : Finset (Qb p)), Transcendental (Qb p) t ∧
  ∀ (L : Subfield X.Ω) [Algebra.IsAlgebraic L X.Ω] (O : ValuationSubring (Qb p)) R, t ∈ L → L ≤ (Qb p)⟮t⟯.toSubfield → (c' : Set (Qb p)) ⊆ O → LiesOverGaussPoint O t R → (c : Set X.Ω) ⊆ R ∧
    ∃ (F E : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (M : Mx (cy p L X.Ω) g 0 F E), Gd M c ∧ IsZariskiDenseSetOfMaps (p := p) M.S.a M.S.b {κ | ∃ s, IsActionOfLift M s κ ∧ SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R ∧ ∀ a, s (X.c a) = X.c a}
def DecompositionGroupResidueField : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (R : ValuationSubring Ω), ∃ (K Ω₀ D : Type) (_ : Field K) (_ : Field Ω₀) (_ : Algebra K Ω₀) (_ : IsAlgClosure K Ω₀)
  (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (π : R →+* Ω₀) (i : D →ₜ* (Ω ≃ₐ[L] Ω)) (r : D →ₜ* (Ω₀ ≃ₐ[K] Ω₀)), Function.Surjective π ∧ (∀ y, π y = 0 ↔ R.valuation y < 1) ∧
    (∀ z, z ∈ (algebraMap K Ω₀).range ↔ ∃ y : R, y.1 ∈ (algebraMap L Ω).range ∧ π y = z) ∧ (∀ s, s ∈ Set.range i ↔ SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R) ∧ Function.Surjective r ∧ (∀ d (y z : R), z = i d y → π z = r d (π y)) ∧
    (∀ (p : ℕ) [Fact p.Prime], (p : K) ≠ 0 → ∀ d, cy p K Ω₀ (r d) = cy p L Ω (i d)) ∧ (∀ z, IsOfFinOrder z → ∃ y, IsOfFinOrder y ∧ π y = z) ∧
    ∀ A : ValuationSubring Ω₀, ∃ O : ValuationSubring Ω, (∀ y : R, y.1 ∈ O ↔ π y ∈ A) ∧ ∀ d, IsInertiaMap A (r d) → IsInertiaMap O (i d)
def PullbackAndPushout : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (D B : Type) [Group D] [TopologicalSpace D] [Pf D] [Group B] [TopologicalSpace B] [Pf B] (i : D →ₜ* X.B) (r : D →ₜ* B) (χ : B →* ℤ_[p]ˣ), Function.Surjective r →
  (∀ d, χ (r d) = X.χ (i d)) → (∀ d, r d = 1 → IsActionOfLift X.M (i d) id) → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (M : Mx χ g n X.F E), M.S = X.M.S ∧ ∀ d κ, IsActionOfLift M (r d) κ ↔ IsActionOfLift X.M (i d) κ
def MM : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (l : ℕ) (_ : Fact l.Prime) (K Ω F E : Type) (_ : Field K) (_ : Algebra (ZMod l) K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosure K Ω)
  (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (_ : Pf (Ω ≃ₐ[K] Ω)) (M : Mx (cy p K Ω) g 0 F E) (t : K) (c : Finset Ω), l ≠ p ∧ Transcendental (ZMod l) t ∧ (ZMod l)⟮t⟯ = ⊤ ∧ Gd M c ∧
    IsZariskiDenseSetOfMaps (p := p) M.S.a M.S.b {κ | ∃ s, IsActionOfLift M s κ ∧ ∀ y, IsOfFinOrder y → s y = y}
def DenseActionImplications : Prop := (GaussPoints₂ → IrreducibilitySpreadsOut → PowerBasisAtGaussPoints) ∧ (GaussPoints₂ → PowerBasisAtGaussPoints → UniqueGaussPointNoInertia) ∧ (GaussPoints₂ → PowerBasisAtGaussPoints → UniqueGaussPointNoInertia → InertiaLiftsToCentralizer) ∧ (GaussPoints₂ → PowerBasisAtGaussPoints → PencilAndTower → GroupOfModel → InertiaLiftsToCentralizer → DensityAtFiniteLevel → FamilyOverSmallFields) ∧ (GaussPoints₂ → PlaceWithPrimeResidueField → FamilyOverSmallFields → DecompositionGroupResidueField → PullbackAndPushout → MM) ∧ (PullbackAndPushout → MM → DenseActionOverFiniteFieldCurve) ∧ (MM → DenseExampleInPositiveCharacteristic)
end ProPGrothendieck.MarkedExtensions₂.M
