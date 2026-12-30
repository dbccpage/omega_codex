import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.PointMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ExistsTransportedLifts : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ]
    [Field F] [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C)
    (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (m : ℕ) (i i' : Fin M.n) (Φ : M.Fb i →+* M.Fb i')
    (hΦa : Φ (algebraMap κ _ a) = algebraMap κ _ a),
  OnK s g → (∀ c, b.j (g c) = σ (b.j c)) → Iso σ → s.σ M.t = M.t →
  (∀ z, z ∈ M.V i' ↔ s.σ z ∈ M.V i) → (∀ x, M.red i' (s.σ.symm x) ^ l ^ m = Φ (M.red i x)) →
  ∀ (v : PtL a (M.Fb i)) (x y : F), M.LiftsAffineCoordinates a i v x y →
    (∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) →
    M.LiftsAffineCoordinates a i' (LegendrePointMap Φ hΦa v) (s.σ.symm x ^ l ^ m) (s.σ.symm y ^ l ^ m) ∧
    (∀ j, (X.w j).1 = i' → ∀ n < (0 : ℤ), S.C.co (X.ex (s.σ.symm x ^ l ^ m)) j n = 0 ∧
      S.C.co (X.ex (s.σ.symm y ^ l ^ m)) j n = 0) ∧
    ∀ (j j1 : Fin (r + 1)) (z z1 : Ω), (X.w j).1 = i' → ‖b.j z‖ < 1 → ‖b.j z1‖ < 1 → HPlace.push s (X.Q j z) = X.Q j1 z1 →
      (X.w j1).1 = i ∧ S.C.ev (X.ex (s.σ.symm x ^ l ^ m)) j (b.j z) = σ.symm (S.C.ev (X.ex x) j1 (b.j z1)) ^ l ^ m ∧
      S.C.ev (X.ex (s.σ.symm y ^ l ^ m)) j (b.j z) = σ.symm (S.C.ev (X.ex y) j1 (b.j z1)) ^ l ^ m

end PadicSections.G.LocalCurveModels
