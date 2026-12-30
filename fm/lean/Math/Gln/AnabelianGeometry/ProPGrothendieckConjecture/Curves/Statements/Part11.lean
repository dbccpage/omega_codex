import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
structure CharPTower (p : ℕ) where
  (k E F : Type)
  [k1 : Field k] [k2 : CharP k p] [k3 : IsAlgClosed k] [e1 : Field E] [e2 : Algebra k E] [f1 : Group F] [f2 : TopologicalSpace F] [f3 : MeasureValuedCocycles.Pf F] [a1 : MulSemiringAction F E] [a2 : SMulCommClass F k E]
  d : Derivation k E E
  x : E
attribute [instance] CharPTower.k1 CharPTower.k2 CharPTower.k3 CharPTower.e1 CharPTower.e2 CharPTower.f1 CharPTower.f2 CharPTower.f3 CharPTower.a1 CharPTower.a2
namespace CharPTower
variable {p : ℕ} (X : CharPTower p) (V : Subgroup X.F)
def IsFixedBySubgroup₆ (a : X.E) : Prop := ∀ γ ∈ V, γ • a = a
def IsParameterAtPlace (W : ValuationSubring X.E) (s : X.E) : Prop := IsPlaceTrivialOnConstants X.k W ∧ X.IsFixedBySubgroup₆ ⊤ s ∧ W.valuation s < 1 ∧ ∀ a, W.valuation a < 1 → W.valuation a ≤ W.valuation s
def HasValueAtPlace₈ (W : ValuationSubring X.E) (a : X.E) (c : X.k) : Prop := W.valuation (a - algebraMap _ _ c) < 1
def M : Set X.E := {m | (∃ f, X.IsFixedBySubgroup₆ V f ∧ m = X.d f / f) ∧ ∀ W s, X.IsParameterAtPlace W s → m / X.d s ∈ W}
def B (y : X.E) : Set X.E := {a | X.IsFixedBySubgroup₆ V a ∧ IsIntegral (Algebra.adjoin X.k {y}) a}
def IsUnramifiedOrdinary : Prop := (∀ c : X.k, ∃ n ≠ 0, c ^ p ^ n = c) ∧ (∀ U : OpenSubgroup X.F, ∃ e, U.toSubgroup.index = p ^ e) ∧ (∀ a : X.E, IsOpen {γ : X.F | γ • a = a}) ∧ X.IsFixedBySubgroup₆ ⊤ X.x ∧ X.d X.x = 1 ∧ (∀ (γ : X.F) a, X.d (γ • a) = γ • X.d a) ∧
  (∃ L : IntermediateField X.k⟮X.x⟯ X.E, FiniteDimensional X.k⟮X.x⟯ L ∧ ∀ a, a ∈ L ↔ X.IsFixedBySubgroup₆ ⊤ a) ∧ (∀ (W : ValuationSubring X.E) (γ : X.F), IsPlaceTrivialOnConstants X.k W → γ • W = W → γ = 1) ∧ ∀ U : OpenSubgroup X.F, ∃ n, 2 ≤ n ∧
    Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ n ∧ (∃ m : Fin n → X.E, (∀ i, m i ∈ X.M U) ∧ LinearIndependent X.k m) ∧
    ∀ (a : Fin (n + 1) → X.E) (j : ℕ), (∀ i, X.x ^ j * a i ∈ X.B U X.x) → ∃ c : Fin (n + 1) → X.k, c ≠ 0 ∧ ∑ i, c i • a i ∈ X.B U X.x + X.B U X.x⁻¹
def HasPolarPartOnOrbit (W : ValuationSubring X.E) (s φ : X.E) (c : X.F → X.k) : Prop := (∀ W', IsPlaceTrivialOnConstants X.k W' → ((∃ γ ∈ V, W' = γ • W) → φ - s ∈ W') ∧ ((∀ γ ∈ V, W' ≠ γ • W) → φ ∈ W')) ∧ ∀ γ ∈ V, γ • φ = φ + algebraMap _ _ (c γ)
def FormsDualToClasses (μ : X.F → X.E) : Prop := μ '' V = X.M V ∧ ∀ W s, X.IsParameterAtPlace W s → ∀ γ ∈ V, ∃ f : PowerSeries X.k, (∀ N, (μ γ / X.d s - Polynomial.aeval s (trunc N f)) / s ^ N ∈ W) ∧ ∀ n φ c, X.HasPolarPartOnOrbit V W (s⁻¹ ^ (n + 1)) φ c → c γ = coeff n f
def IsMovingPointTrivialisation (W : ValuationSubring X.E) (s : X.E) (u : PowerSeries X.E) (χ : V →* PowerSeries X.k) : Prop := constantCoeff u = 1 ∧ (∀ (γ : V) n, γ.1 • coeff n u = coeff n (map (algebraMap _ _) (χ γ) * u)) ∧
  ∀ W' n, IsPlaceTrivialOnConstants X.k W' → ((∃ γ ∈ V, W' = γ • W) → coeff n (u * PowerSeries.mk fun i => s⁻¹ ^ i) ∈ W') ∧ ((∀ γ ∈ V, W' ≠ γ • W) → coeff n u ∈ W')
def ConstantAutomorphismCondition (σ : X.k ≃+* X.k) : Prop := ∀ n (m : Fin n → X.E) (P : MvPolynomial (Fin n) X.k) e, (∀ i, m i ∈ X.M V) → P.IsHomogeneous e → MvPolynomial.aeval m P = 0 → MvPolynomial.aeval m (P.map σ.toRingHom) = 0
def DegreeAddSubgroup (n : ℕ) : AddSubgroup X.E := AddSubgroup.closure {a | ∃ m : Fin n → X.E, (∀ i, m i ∈ X.M V) ∧ a = ∏ i, m i}
end CharPTower
def ForAllCurvesWithLayer (T : ∀ (p : ℕ) (X : CharPTower p), OpenSubgroup X.F → Prop) : Prop := ∀ (p : ℕ) (X : CharPTower p) V, p.Prime → X.IsUnramifiedOrdinary → T p X V
def P1 : Prop := ForAllCurvesWithLayer fun _ X V => (∀ W, IsPlaceTrivialOnConstants X.k W → (∃ s, X.IsParameterAtPlace W s) ∧ (∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) ∧ ∀ a b, b ≠ 0 → ∃ a', X.IsFixedBySubgroup₆ ⊤ a' ∧ (a - a') / b ∈ W) ∧ (∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c) ∧ ∀ (a : ValuationSubring X.E → X.E) (S : Finset (ValuationSubring X.E)),
  (∀ W, X.IsFixedBySubgroup₆ V (a W) ∧ (∀ γ ∈ V, a (γ • W) = a W) ∧ (a W ∈ W ∨ ∃ γ ∈ V, γ • W ∈ S)) → ∃ φ, ∀ W, IsPlaceTrivialOnConstants X.k W → φ - a W ∈ W
def P2 : Prop := ForAllCurvesWithLayer fun _ X V => (∃ μ, X.FormsDualToClasses V μ) ∧ (X.M V).Finite ∧ ∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V, W.valuation (m / X.d s) = 1
def P3 : Prop := ForAllCurvesWithLayer fun _ X V => ∀ W s, X.IsParameterAtPlace W s → ∃ (u : _) (χ : V.toSubgroup →* PowerSeries X.k), X.IsMovingPointTrivialisation V W s u χ ∧ ∀ (γ : V.toSubgroup) (f : PowerSeries X.k),
  (∀ n φ c, X.HasPolarPartOnOrbit V W (s⁻¹ ^ (n + 1)) φ c → c γ = coeff n f) → derivative (R := _) (χ γ) = -(χ γ * f)
def P4 : Prop := ForAllCurvesWithLayer fun _ X V => ∀ W s u χ (U : Subgroup V.toSubgroup) (N : ℕ) φ c, X.IsParameterAtPlace W s → X.IsMovingPointTrivialisation V W s u χ → U.Normal → U.index ≠ 0 → (∀ γ ∈ U, PowerSeries.X ^ N ∣ χ γ - 1) → X.HasPolarPartOnOrbit (U.map V.toSubgroup.subtype) W s⁻¹ φ c →
  ∃ b e : (PowerSeries X.k)ˣ, ∀ γ, PowerSeries.X ^ N ∣ b.1 * (1 - χ γ) - PowerSeries.X * e.1 * ∑ᶠ q : V.toSubgroup ⧸ U, c ((γ • q).out⁻¹ * γ * q.out).1 • χ q.out⁻¹
def P5 : Prop := ForAllCurvesWithLayer fun _ X V => ∃ U ≤ V, ∀ W s W' s' (σ : X.k ≃+* X.k) (c : X.k), X.IsParameterAtPlace W s → X.IsParameterAtPlace W' s' → (∀ m ∈ X.M U.toSubgroup, ∀ a, X.HasValueAtPlace₈ W (m / X.d s) a → X.HasValueAtPlace₈ W' (m / X.d s') (c * σ a)) → X.ConstantAutomorphismCondition V σ
def S1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (R B k : Type) [CommRing R] [CommRing B] [Algebra (ZMod p) R] [Algebra.FiniteType (ZMod p) R] [Algebra R B] [Field k] [CharP k p] [IsAlgClosed k] (s : B), IsIntegral R s → Algebra.adjoin R {s} = ⊤ →
  (∀ f g : B →+* k, f.comp (algebraMap R B) = g.comp (algebraMap R B) → f s = g s) → ∃ a r, s ^ p ^ a = algebraMap R B r
def P6 : Prop := ForAllCurvesWithLayer fun p X V => ∃ U ≤ V, ∀ U' ≤ U, ∀ c : X.k, (∀ σ, X.ConstantAutomorphismCondition V σ → σ c = c) → ∀ m ∈ X.M U'.toSubgroup, ∃ a, (c • m) ^ p ^ a ∈ X.DegreeAddSubgroup U'.toSubgroup (p ^ a)
def P7 : Prop := ForAllCurvesWithLayer fun p X V => ∃ U : OpenNormalSubgroup X.F, U.toOpenSubgroup ≤ V ∧ ∀ n ≠ 0, ∀ w ∈ X.DegreeAddSubgroup U.toSubgroup n, X.IsFixedBySubgroup₆ ⊤ w → ∃ a, ∃ P ∈ X.DegreeAddSubgroup U.toSubgroup (n * p ^ a), w ^ p ^ a = ∑ᶠ q : X.F ⧸ U.toSubgroup, q.out • P
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK)
def PreservesLogFormRelations (O : Subgroup Y.Q) (σ : Qb p ≃ₐ[ℚ_[p]] Qb p) : Prop := ∀ n (y : Fin n → T.KK) (P : MvPolynomial (Fin n) (Qb p)) e m, (∀ i, y i ^ p ∈ fx (Qb p) T.af O) → m = (fun i => p * D (y i) / y i) → P.IsHomogeneous e → (∀ j, ‖P.coeff j‖ ≤ 1) →
  v (MvPolynomial.aeval m P) < 1 → v (MvPolynomial.aeval m (P.map σ.toRingEquiv.toRingHom)) < 1
def K0 (c : Qb p) : Prop := ‖c‖ ≤ 1 ∧ ∃ O : OpenSubgroup Y.Q, AuxiliaryGroupSubset T v ⊆ O ∧ ∀ σ, PreservesLogFormRelations T v D O σ → ‖σ c - c‖ < 1
end
def P0 : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => IsTowerFrame T v D x ⊤ → ∃ (X : CharPTower p) (A : Subring T.KK) (r : A →+* X.E) (ρ : Y.Q →* X.F), X.IsUnramifiedOrdinary ∧ (∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a) ∧ (∀ a, r a = 0 ↔ v a < 1) ∧ Continuous ρ ∧
  Function.Surjective ρ ∧ (ρ.ker : Set Y.Q) = AuxiliaryGroupSubset T v ∧ (∀ d (a a' : A), a' = T.af d a → r a' = ρ d • r a) ∧ (∀ b, (∃ c, b = algebraMap X.k _ c) ↔ ∃ (a : A) (c : Qb p), a.1 = algebraMap _ _ c ∧ r a = b) ∧
  ∀ (U : OpenSubgroup X.F) m, m ∈ X.M U ↔ ∃ (a : A) (y : T.KK), y ^ p ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ) ∧ a = p * D y / y ∧ r a = m
def MeansOverUnramifiedLayer : Prop := F.ForAllSmoothInertialTowers fun p _ Y T v D ζ t => ∀ (O : OpenSubgroup Y.Q) (a n : ℕ) (y : Fin n → Fin (p ^ a) → T.KK), t.ker ≤ O → (∀ i j, y i j ^ p ∈ fx (Qb p) T.af O) →
  ∃ (μ : T.KK) (U : OpenSubgroup Y.Q) (e : U.toSubgroup →* Multiplicative ℤ_[p]), t.range ⊓ O ≤ U ∧ IsLeadApproximation T v D ζ e μ 1 ∧ v (μ ^ p ^ a - ∑ i, ∏ j, p * D (y i j) / y i j) < 1
def ConstantFormsAreLeadingTerms : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => IsTowerFrame T v D x ⊤ → ∀ (ζ : ℕ → Qb p) (t : Y.Q →* Y.Q), (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → IsRetractionOfRank Y.g t → (t.ker : Set Y.Q) = AuxiliaryGroupSubset T v →
  ∀ c y, K0 T v D c → y ^ p ∈ fx (Qb p) T.af ⊤ → c • (p * D y / y) ∈ LeadSet T v D ζ t
def OfS : Prop := (P1 → P2 ∧ P3 ∧ P4) ∧ (P1 → P2 → P3 → P4 → P5) ∧ (P1 → P2 → P5 → S1 → P6) ∧ (P1 → P2 → P7) ∧ (ResidueDiscLemma → TowerFrameLemma → G.A1 → A5 → D1 → LogarithmicFormsLemma → P0) ∧ (TowerFrameLemma → P0 → P6 → P7 → MeansOverUnramifiedLayer → ConstantFormsAreLeadingTerms)
end ProPGrothendieck.CurveTowers.S
