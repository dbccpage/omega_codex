import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W80
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CommutingEndomorphismKillsPointAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (x : z.G.CC) (e : M.B →ₗ[ℤ_[p]] M.B)
    (H : Subgroup (padicInertiaSubgroup p)), z.Cl x → IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab w = e (M.ab v) →
      M.ab (X.ρ u w) = e (M.ab (X.ρ u v))) →
    (∀ i k, ∑ i', z.G.zp (e (Pi.single i' 1) i) * z.eta x i' k = 0) →
    ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → e (z.P x σ) = 0

def EveryPointVisibleAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∃ k0 : ℕ,
    ∀ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), M'.IsFull → k0 ≤ s.k → s.Stab M.V → ∀ᶠ N in atTop,
      (∀ (y : Fin (M'.d + 1) → z'.G.CC) (x1' x2' : z'.G.CC) (x1 x2 : z.G.CC), (s.pt N).Cl x1' → (s.pt N).Cl x2' →
        (s.pt N).HasBlockPointAt x1' y → (s.pt N).HasBlockPointAt x2' y → (s.scale N).Par x1' x1 → (s.scale N).Par x2' x2 →
        z.eta x1 = z.eta x2) ∧
      ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x' : z'.G.CC), (s.pt N).Cl x' → (s.pt N).HasBlockPointAt x' y → (s.pt N).IsVisible₂ y

def EigensectionValueClusterLimitAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z') (κ : z.G.CC)
    (w : Fin M'.R → PowerSeries z.G.CC), z.Cl κ →
    w ∈ KK (fun a => z.β (s.π a)) (M'.T.map (onS z.G.io fun a => z.β (s.π a))) (fun r => M'.ab (M'.b r)) κ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ v ∈ Submodule.span z'.G.CC
      {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' κ ∧ ∃ w' ∈ (s.pt N).K x', v = ev0 w'},
      ∀ r, ‖v r - s.φ (ev0 w r)‖ ≤ ε

section
variable {p}
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

def twAtEveryPrime (z' : PtAtEveryPrime M') (q : M'.B →ₗ[ℤ_[p]] M'.B) (γ : RingAut z'.G.CC) (y : Fin M'.h → z'.G.CC) (i : Fin M'.h) :
    z'.G.CC := ∑ i0, z'.G.zp (q (Pi.single i0 1) i) * γ (y i0)

def IsPairGroupAction₂AtEveryPrime (s : StepAtEveryPrime z z') (Γ : Subgroup (X.F × RingAut z'.G.CC)) (mp : Γ →* Equiv.Perm z'.G.CC)
    (q : X.F → (M'.B →ₗ[ℤ_[p]] M'.B)) : Prop :=
  (∀ v ∈ M.V, ∀ w ∈ M'.V, q v (M'.ab w) = M'.ab (v * w * v⁻¹)) ∧
  (∀ g : Γ, g.1.1 ∈ M.V ∧ (∀ a, ‖g.1.2 a‖ = ‖a‖) ∧ (∀ a, g.1.2 (z'.G.io a) = z'.G.io a) ∧
    (∀ x, z'.Cl x → ∀ i j, z'.eta (mp g x) i (s.ι j) = twAtEveryPrime z' (q g.1.1) g.1.2 (fun i0 => z'.eta x i0 (s.ι j)) i) ∧
    (g.1.1 ∈ M'.V → (∀ a ∈ z'.G.FF, g.1.2 a = a) ∧ ∀ x, mp g x = g.1.2 x + z'.β (M'.ab g.1.1))) ∧
  ∀ x' κ, z'.Cl x' → z.Cl κ → s.Clu x' κ → ∀ δ : z.G.De, Eqv z.β κ (δ.1 κ) →
    ∃ g : Γ, mp g x' = x' ∧ (∀ a, g.1.2 (s.φ a) = s.φ ((δ ^ M.R.factorial).1 a)) ∧
      Cong s.k (M.ab g.1.1) (-((M.R.factorial : ℤ_[p]) • z.P κ δ))

end

def PairGroupsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), M'.IsFull →
    s.Stab M.V → ∀ᶠ N in atTop, ∃ Γ mp q, IsPairGroupAction₂AtEveryPrime (s.scale N) Γ mp q

def I_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ l1 l2 a : M.B,
    LinearIndependent ℤ_[p] ![l1, l2] → a ≠ 0 → ∃ k0 : ℕ, ∀ k, k0 ≤ k → ∀ M' : ModAtEveryPrime X, M'.IsFull →
    M.IsModPowerKernel k M'.V → ∀ g1 ∈ M.V, ∀ g2 ∈ M.V, ∀ v ∈ M.V, Cong k (M.ab g1) l1 → Cong k (M.ab g2) l2 →
    Cong k (M.ab v) a → M'.ab (v * (g1 * g2 * g1⁻¹ * g2⁻¹) * v⁻¹) ≠ M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹)

def DerivationKernelAlgebraicAtEveryPrime : Prop := ∀ (g g' : ℕ) (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g ↪ Fin g') (φ : G.CC →+* G'.CC),
    (∀ a, ‖φ a‖ = ‖a‖) → (∀ a, φ (G.io a) = G'.io a) → (∀ j, φ (G.θ j) = G'.θ (ι j)) →
    ∀ (L : Subfield G'.CC) (x0 : G'.CC) (F : Polynomial G'.CC) (hL : GaussFieldAbelConverse.GenOver G'.FF L x0 F)
      (D : Fin g' → G'.CC → G'.CC), isLogDerivations (G'.ext hL) D → ∀ f ∈ L, (∀ l, l ∉ Set.range ι → D l f = 0) →
      ∃ (f0 : G.CC) (Q : Polynomial G.CC), f = φ f0 ∧ Q ≠ 0 ∧ (∀ i, Q.coeff i ∈ G.FF) ∧ Q.eval f0 = 0 ∧
        Q.natDegree ≤ F.natDegree

def IsometryFixesDerivationKernelAtEveryPrime : Prop := ∀ n : ℕ, ∃ la : ℝ, 0 < la ∧ ∀ (g g' : ℕ) (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g ↪ Fin g')
    (φ : G.CC →+* G'.CC), (∀ a, ‖φ a‖ = ‖a‖) → (∀ a, φ (G.io a) = G'.io a) → (∀ j, φ (G.θ j) = G'.θ (ι j)) →
    ∀ (L : Subfield G'.CC) (x0 : G'.CC) (F : Polynomial G'.CC) (hL : GaussFieldAbelConverse.GenOver G'.FF L x0 F)
      (D : Fin g' → G'.CC → G'.CC), isLogDerivations (G'.ext hL) D → F.natDegree ≤ n →
    ∀ (j0 : Fin g) (y : Fin g' → G'.CC) (S : Finset (Fin g')), (∀ l, l ∈ S ↔ l ∉ Set.range ι) →
      (∀ l ∈ S, y l ∈ L ∧ ‖y l‖ ≤ la ∧
        ∀ l' ∈ S, D l' (y l) / G'.θ l' = y l' * (D (ι j0) (y l) / G'.θ (ι j0))) →
    ∀ γ : RingAut G'.CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (φ a) = φ a) →
      γ (∑ l ∈ S, G'.θ l * y l) = ∑ l ∈ S, G'.θ l * y l →
      ∀ f ∈ L, (∀ l' ∈ S, D l' f / G'.θ l' = y l' * (D (ι j0) f / G'.θ (ι j0))) → γ f = f

def ClosedFormWeightSeparationAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
    (∀ y : Fin M.h → z.G.CC, (∀ j, z.G.frm (z.c j) y = 0) → (∀ c, M.FormHasWeight 0 c → z.G.frm c y = 0) → y = 0) ∧
    ∀ x, z.Cl x → ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
      (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D ∧
      F.natDegree ≤ M.R ∧ (∀ i k, z.eta x i k ∈ L) ∧
      ∀ i k l, D l (z.eta x i k) / z.G.θ l = D k (z.eta x i l) / z.G.θ k

def IsometryFixesPointAtEveryPrime : Prop := ∀ n : ℕ, ∃ la : ℝ, 0 < la ∧ ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M')
    (s : StepAtEveryPrime z z') (x' : z'.G.CC) (j0 : Fin (M.d + 1)), M'.R ≤ n → M'.IsFull → z'.Level → z'.Cl x' →
    z'.E x' (s.ι j0) (s.ι j0) ≠ 0 →
    (∀ l, l ∉ Set.range s.ι → ‖z'.E x' l (s.ι j0)‖ ≤ la * ‖z'.E x' (s.ι j0) (s.ι j0)‖) →
    ∀ γ : RingAut z'.G.CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (s.φ a) = s.φ a) →
    (∀ j, γ (z'.E x' (s.ι j) (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) =
      z'.E x' (s.ι j) (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) →
    ∀ i, γ (z'.eta x' i (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) = z'.eta x' i (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)

def CommutingEndomorphismReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EtaExistsUnique p → ClassesOfPointAtEveryPrime p → EtaBoundByIndex p → W71.ArithmeticFormsExistDense p → CommutingEndomorphismKillsPointAtEveryPrime p

def PairsReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → ClassesOfPointAtEveryPrime p → TransportPreservesMultiplicityAtEveryPrime p → TransportsAndPairsExistAtEveryPrime p → StepPropertiesAtEveryPrime p → PairGroupsExistAtEveryPrime p

def UnramifiedNormReduction₂AtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p → I_Cut_atEveryPrime p

def DerivationKernelReductionAtEveryPrime : Prop := SmallMoveExtendsNearIdentity p → DerivationKernelAlgebraicAtEveryPrime p → IsometryFixesDerivationKernelAtEveryPrime p

def ClosedFormSeparationReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EtaExistsUnique p → ClassesOfPointAtEveryPrime p → ClosedFormWeightSeparationAtEveryPrime p

def IsometryFixesPointReductionAtEveryPrime : Prop := ClassesOfPointAtEveryPrime p → LevelEtaRankOneAtEveryPrime p → ClosedFormWeightSeparationAtEveryPrime p → IsometryFixesDerivationKernelAtEveryPrime p → IsometryFixesPointAtEveryPrime p

def VisibilityReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EtaExistsUnique p → ClassesOfPointAtEveryPrime p → LevelEtaRankOneAtEveryPrime p → StepPropertiesAtEveryPrime p → CommutingEndomorphismKillsPointAtEveryPrime p → PairGroupsExistAtEveryPrime p →
  I_Cut_atEveryPrime p → ClosedFormWeightSeparationAtEveryPrime p → IsometryFixesPointAtEveryPrime p → EveryPointVisibleAtEveryPrime p

def EigenbasisSplittingReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → BaseChangeStatement p → ClassesOfPointAtEveryPrime p →
  StepPropertiesAtEveryPrime p → EigensectionValueClusterLimitAtEveryPrime p

end

end AbsoluteGrothendieck.W80
