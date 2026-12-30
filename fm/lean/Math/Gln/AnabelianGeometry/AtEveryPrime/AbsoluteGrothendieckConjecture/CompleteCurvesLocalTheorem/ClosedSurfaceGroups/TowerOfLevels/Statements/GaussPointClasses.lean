import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SectionGivesBlock₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) ∧
    (z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
      (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
      ∃ x, z.Cl x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) ∧ ∀ σ : isometricAutFixing A.H,
        z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))

def NoUniversalUnramifiedNormAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ y : X.F,
    (∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∃ hy : y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨y, hy⟩ = 0) →
    ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∀ l, IsHom p W l → l y = 0

def CofinalityStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ℕ → ModAtEveryPrime X) (k : ℕ → ℕ),
    (∀ j, (M j).IsFull ∧ (∃ z : PtAtEveryPrime (M j), z.Level) ∧ 1 ≤ k j ∧ (M j).IsModPowerKernel (k j) (M (j + 1)).V) →
    ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∃ j, (M j).V ≤ W

def LevelEtaRankOneAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ x, z.Cl x →
    (∃ (r : z.G.CC) (y : Fin M.h → z.G.CC), r ≠ 0 ∧ ∀ i k, z.eta x i k = r * y i * z.G.frm (z.c k) y) ∧
    ∀ Q : z.G.De → Prop, z.G.HoldsOnOpenGaussSubgroup Q → ∃ σ τ, Q σ ∧ Q τ ∧ LinearIndependent ℤ_[p] ![z.P x σ, z.P x τ]

def IsChowAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (δ : ℕ)
    (Ch : MvPolynomial (Fin (M.d + 1) ⊕ Fin (M.d + 1)) ℂ_[p]) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ) ∧
  (∀ f : MvPolynomial (Fin (M.d + 1)) ℂ_[p], MvPolynomial.rename Sum.inl f ∣ Ch → IsUnit f) ∧
  ∃ (c : z.G.CC) (y : Fin δ → Fin (M.d + 1) → z.G.CC), c ≠ 0 ∧ (∀ i, z.IsVisiblePoint₂ (y i)) ∧
    (∀ y', z.IsVisiblePoint₂ y' → ∃! i, ∃ la : z.G.CC, y' = la • y i) ∧ polynomialInSecondVariables p Ch z.G.θ = linProd c y

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Cof_Of_atEveryPrime : Prop := ClosedGroupDataExist₂AtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p → CofinalityStatementAtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InCAtEveryPrime : Prop where
  ex : ClosedGroupDataExist₂AtEveryPrime p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPointAtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def scAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (e : Fin (M.d + 1) → ℕ) : PtAtEveryPrime M where
  c := fun l => (p : ℂ_[p]) ^ e l • z.c l
  c_wt := fun l => by
    have h := (z.scale ∅ (e l)).c_wt l
    simpa [PtAtEveryPrime.scale] using h
  c_ind := by
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h := z.c_ind.units_smul fun l => Units.mk0 (p : ℂ_[p]) hp ^ e l
    convert h using 2 with l
    simp [Units.smul_def]
  G := z.G

def scSAtEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (e : Fin (M.d + 1) → ℕ)
    (e' : Fin (M'.d + 1) → ℕ) (h : ∀ j, e' (s.ι j) = e j) : StepAtEveryPrime (scAtEveryPrime z e) (scAtEveryPrime z' e') where
  k := s.k
  hV := s.hV
  π := s.π
  hπ := s.hπ
  ι := s.ι
  hc := fun j a => by
    change form ((p : ℂ_[p]) ^ e' (s.ι j) • z'.c (s.ι j)) a = form ((p : ℂ_[p]) ^ e j • z.c j) (s.π a)
    rw [form_smul, form_smul, h, s.hc]
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ

def cHAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : ℝ := Classical.epsilon fun c : ℝ =>
  ∀ (z : PtAtEveryPrime M) (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    ∀ᶠ N in atTop, ∀ x', (s.pt N).Cl x' → ∀ i j, ‖(s.pt N).eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + c)

def cjAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (e : ArithSemidirectProductAtEveryPrime A) (v : X.F) : X.F := e.left * A.ρ1 e.right v * e.left⁻¹

abbrev glAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (e : ArithSemidirectProductAtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W77

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

def RankFormulaAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), M.R + 2 * M.V.index = M.V.index * (2 * X.g + X.n) + 1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80
export _root_.AbsoluteGrothendieck.W80 (IsometryFixesDerivationKernelAtEveryPrime)
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CommutingEndomorphismKillsPointAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (x : z.G.CC) (e : M.B →ₗ[ℤ_[p]] M.B)
    (H : Subgroup (padicInertiaSubgroup p)), z.Cl x → IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab w = e (M.ab v) →
      M.ab (X.ρ u w) = e (M.ab (X.ρ u v))) →
    (∀ i k, ∑ i', z.G.zp (e (Pi.single i' 1) i) * z.eta x i' k = 0) →
    ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → e (z.P x σ) = 0

def EveryPointVisibleAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), 3 ≤ M.h → M.IsFull → z.Level → ∃ k0 : ℕ,
    ∀ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), M'.IsFull → k0 ≤ s.k → s.Stab M.V → ∀ᶠ N in atTop,
      (∀ (y : Fin (M'.d + 1) → z'.G.CC) (x1' x2' : z'.G.CC) (x1 x2 : z.G.CC), (s.pt N).Cl x1' → (s.pt N).Cl x2' →
        (s.pt N).BlockHasPointAt x1' y → (s.pt N).BlockHasPointAt x2' y → (s.scale N).Par x1' x1 → (s.scale N).Par x2' x2 →
        z.eta x1 = z.eta x2) ∧
      ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x' : z'.G.CC), (s.pt N).Cl x' → (s.pt N).BlockHasPointAt x' y → (s.pt N).IsVisiblePoint₂ y

section
variable {p}
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

def twAtEveryPrime (z' : PtAtEveryPrime M') (q : M'.B →ₗ[ℤ_[p]] M'.B) (γ : RingAut z'.G.CC) (y : Fin M'.h → z'.G.CC) (i : Fin M'.h) :
    z'.G.CC := ∑ i0, z'.G.zp (q (Pi.single i0 1) i) * γ (y i0)

def IsPairGroupActionAtEveryPrime (s : StepAtEveryPrime z z') (Γ : Subgroup (X.F × RingAut z'.G.CC)) (mp : Γ →* Equiv.Perm z'.G.CC)
    (q : X.F → (M'.B →ₗ[ℤ_[p]] M'.B)) : Prop :=
  (∀ v ∈ M.V, ∀ w ∈ M'.V, q v (M'.ab w) = M'.ab (v * w * v⁻¹)) ∧
  (∀ g : Γ, g.1.1 ∈ M.V ∧ (∀ a, ‖g.1.2 a‖ = ‖a‖) ∧ (∀ a, g.1.2 (z'.G.io a) = z'.G.io a) ∧
    (∀ x, z'.Cl x → ∀ i j, z'.eta (mp g x) i (s.ι j) = twAtEveryPrime z' (q g.1.1) g.1.2 (fun i0 => z'.eta x i0 (s.ι j)) i) ∧
    (g.1.1 ∈ M'.V → (∀ a ∈ z'.G.FF, g.1.2 a = a) ∧ ∀ x, mp g x = g.1.2 x + z'.β (M'.ab g.1.1))) ∧
  ∀ x' κ, z'.Cl x' → z.Cl κ → s.Clu x' κ → ∀ δ : z.G.De, Eqv z.β κ (δ.1 κ) →
    ∃ g : Γ, mp g x' = x' ∧ (∀ a, g.1.2 (s.φ a) = s.φ ((δ ^ M.R.factorial).1 a)) ∧
      Cong s.k (M.ab g.1.1) (-((M.R.factorial : ℤ_[p]) • z.P κ δ))

end

def PairGroupsAndClassStabilisersAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), M'.IsFull →
    s.Stab M.V → ∀ᶠ N in atTop, ∃ Γ mp q, IsPairGroupActionAtEveryPrime (s.scale N) Γ mp q

def I_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), 3 ≤ M.h → M.IsFull → z.Level → ∀ l1 l2 a : M.B,
    LinearIndependent ℤ_[p] ![l1, l2] → a ≠ 0 → ∃ k0 : ℕ, ∀ k, k0 ≤ k → ∀ M' : ModAtEveryPrime X, M'.IsFull →
    M.IsModPowerKernel k M'.V → ∀ g1 ∈ M.V, ∀ g2 ∈ M.V, ∀ v ∈ M.V, Cong k (M.ab g1) l1 → Cong k (M.ab g2) l2 →
    Cong k (M.ab v) a → M'.ab (v * (g1 * g2 * g1⁻¹ * g2⁻¹) * v⁻¹) ≠ M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹)

def ClosedFormWeightSeparationAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
    (∀ y : Fin M.h → z.G.CC, (∀ j, z.G.frm (z.c j) y = 0) → (∀ c, M.ClosedFormHasWeight 0 c → z.G.frm c y = 0) → y = 0) ∧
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

def GaussPointAuxiliaryProperty₂AtEveryPrime : Prop := ClosedGroupDataExist₂AtEveryPrime p → EtaExistsUnique p → ClassesOfPointAtEveryPrime p → EtaBoundByIndex p → W71.ArithmeticFormsExistDense p → CommutingEndomorphismKillsPointAtEveryPrime p

def GaussPointPairsPropertyAtEveryPrime : Prop := ClosedGroupDataExist₂AtEveryPrime p → ClassesOfPointAtEveryPrime p → TransportPreservesMultiplicityAtEveryPrime p → TransportsAndPairsExistAtEveryPrime p → StepPropertiesAtEveryPrime p → PairGroupsAndClassStabilisersAtEveryPrime p

def GaussPointClosednessPropertyAtEveryPrime : Prop := ClosedGroupDataExist₂AtEveryPrime p → EtaExistsUnique p → ClassesOfPointAtEveryPrime p → ClosedFormWeightSeparationAtEveryPrime p

def GaussPointSecondAuxiliaryPropertyAtEveryPrime : Prop := ClassesOfPointAtEveryPrime p → LevelEtaRankOneAtEveryPrime p → ClosedFormWeightSeparationAtEveryPrime p → IsometryFixesDerivationKernelAtEveryPrime p → IsometryFixesPointAtEveryPrime p

def GaussPointVisibilityPropertyAtEveryPrime : Prop := ClosedGroupDataExist₂AtEveryPrime p → EtaExistsUnique p → ClassesOfPointAtEveryPrime p → LevelEtaRankOneAtEveryPrime p → StepPropertiesAtEveryPrime p → CommutingEndomorphismKillsPointAtEveryPrime p → PairGroupsAndClassStabilisersAtEveryPrime p →
  I_Cut_atEveryPrime p → ClosedFormWeightSeparationAtEveryPrime p → IsometryFixesPointAtEveryPrime p → EveryPointVisibleAtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80

end
