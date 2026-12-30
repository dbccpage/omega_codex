import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F) (W : ValuationSubring F) (s : F)
variable (p) in
def IsUnramifiedSubfield (N : Subfield F) : Prop := ∀ a ∈ N, a ≠ 0 → ∃ z : ℤ, v a = (p : ℝ) ^ z
def IsCanonicalMapRamifiedAt : Prop := ∀ m m', ReducesToRegularForm v D L m → ReducesToRegularForm v D L m' → W.valuation ((m * D m' - m' * D m) / D s ^ 3) < 1
end
def HasFormAtWeierstrassPoint {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (N : Subfield T.KK) : Prop := IsUnramifiedSubfield p v N ∧ x ∈ N ∧ ∃ W, ∃ s ∈ N, IsSpecialFibrePoint₂ p v W ∧ s ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧
  IsParameterAt (fx (Qb p) T.af ⊤) W s ∧ IsCanonicalMapRamifiedAt v D (fx _ T.af ⊤) W s ∧ ∃ (n : ℕ) (y : Fin n → T.KK) (c : Fin n → Qb p), (∀ i, y i ^ p ∈ fx (Qb p) T.af ⊤ ∧ S.K0 T v D (c i)) ∧ W.valuation ((∑ i, c i • (p * D (y i) / y i)) / D s) = W.valuation s ^ (2 * Y.g - 2)
def ForAllHyperellipticCurves (R : ℕ → (_ _ _ : Prop) → Prop) : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ (K κ E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  N ι (j : Y.Q →* E) (π : E →* (κ ≃ₐ[K] κ)), Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → M.IsNormalFormOfCurve T N → M.Lc T N ι j π → IsTowerFrame T v D x ⊤ → R p (HasFormAtWeierstrassPoint T v D x N) (M.CyclicLayersMotivic j π) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def HyperellipticOrdinaryTheorem : Prop := ForAllHyperellipticCurves fun _ f m c => f → (c ↔ m)
def CurveMembersStatement : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllHyperellipticCurves fun p f _ c => p = q → f → ¬ c
def HyperellipticOrbitLemma : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D x => ∀ N, M.IsNormalFormOfCurve T N → IsTowerFrame T v D x ⊤ → HasFormAtWeierstrassPoint T v D x N → ∀ S : OpenSubgroup Y.Q, (∀ q, ∃ s ∈ S, s⁻¹ * q ∈ AuxiliaryGroupSubset T v) → ∃ O ≤ S, ContainsCharacterBall p (M.CharacterHasAllTails T N O.toSubgroup)
def OfH : Prop := CurveOfCurveAtOnePlace → TowerFrameLemma → HyperellipticOrbitLemma → M.LC → M.ClosedCurveAuxiliaryStatement → HyperellipticOrdinaryTheorem
end ProPGrothendieck.CurveTowers.V
