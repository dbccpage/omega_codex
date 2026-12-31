import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.SmoothCurveNoNode
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure FinitelyRamifiedTower {X : Ctx p} (A : Arith X) extends Pre0 A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : ArithSemidirectProduct₂ A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : ArithSemidirectProduct₂ A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1

section
variable {X : Ctx p} {A : Arith X}
def toFinitelyRamifiedTower (T : Pre A) : FinitelyRamifiedTower A := ⟨T.toPre0, T.ram⟩
def Leg (T : Pre0 A) : Prop := ∃ (O : Place (Qb p) T.KK) (c : Fin X.n) (t d : X.F),
  d ≠ 1 ∧ T.MapsPlaceTo₃ d O O ∧ d ∈ Cyc (t * X.x c * t⁻¹)
def Node (T : Pre0 A) : Prop := ∃ (O : Place (Qb p) T.KK) (d : X.F), T.MapsPlaceTo₃ d O O ∧ d ∉ Cusp X.x
end
variable (p)

def ConnectingDifferentialProperties : Prop := ∀ (X : Ctx p) (A : Arith X) (T : FinitelyRamifiedTower A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ WeightOneHomomorphisms A V, (∃! g, T.IsFormOfHomomorphism V w g) ∧ ∀ g, T.IsFormOfHomomorphism V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ WeightOneHomomorphisms A V' ∧ T.IsFormOfHomomorphism V' w g) ∧
      (∀ w' ∈ WeightOneHomomorphisms A V, ∀ g', T.IsFormOfHomomorphism V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHomomorphisms A V ∧
        T.IsFormOfHomomorphism V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', SemidirectProduct.inl v' = (e : ArithSemidirectProduct₂ A) * SemidirectProduct.inl v * (e : ArithSemidirectProduct₂ A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : ArithSemidirectProduct₂ A).right * (((e : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ WeightOneHomomorphisms A V' ∧ T.IsFormOfHomomorphism V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)

def KeyBranchesThroughOneClass : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) → ∃ (M : Mod X) (n : ℕ) (G : GaussField₂ p n) (E : ℕ → Fin M.h → Fin n → G.CC),
      M.IsFull ∧ M.V ≤ N ∧ ∀ T : FinitelyRamifiedTower A, Two T.toPre0 N → ∀ (O : Place (Qb p) T.KK) (v d : X.F), v ∈ M.V → d ≠ 1 →
        T.MapsPlaceTo₃ d O O → d ∈ Cyc (v * (t * X.x c * t⁻¹) * v⁻¹) →
        ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
          (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPt T.toPre0 M.V G (io i) (q i) ∧
            G.hy (fun δ => M.ab (q i δ)) = E i) ∧
          ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun i => ‖io i a‖) (hyperfilter ℕ) (𝓝 0)

end
end AbsoluteGrothendieck.SmoothCurveNoNode
