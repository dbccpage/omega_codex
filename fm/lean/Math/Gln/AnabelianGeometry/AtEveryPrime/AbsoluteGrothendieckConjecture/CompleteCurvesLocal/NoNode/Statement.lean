import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerPoints.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime PreAtEveryPrime SurfaceWeightOneHomsAtEveryPrime LogFormPullbackAt)
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic form chi)
open AbsoluteGrothendieck.L1 (IsCurve1)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure FinitelyRamifiedPretowerAtEveryPrime {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X) extends Pre0AtEveryPrime A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : ArithSemidirectProductAtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : ArithSemidirectProductAtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1

section
variable {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

def Pts1AtEveryPrime : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), SpnAtEveryPrime A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gVAtEveryPrime X V ∧ ∀ (T : FinitelyRamifiedPretowerAtEveryPrime A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsDifferentialFormOf V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j
variable {A}

def toFinitelyRamifiedPretowerAtEveryPrime (T : PreAtEveryPrime A) : FinitelyRamifiedPretowerAtEveryPrime A := ⟨T.toPre0AtEveryPrime, T.ram⟩

def NodeAtEveryPrime (T : Pre0AtEveryPrime A) : Prop := ∃ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 ∧ T.MapsTowerPlaceTo d O O

end
variable (p)

def DifferentialOfPadicHomAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : FinitelyRamifiedPretowerAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)), -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      (∀ z : T.M V, (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) → z ∈ Submodule.span (Qb p) (Set.range g)) ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      ∀ l : X.F → ℤ_[p], IsHom p V l → ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν)

def DifferentialOfCharacterAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : FinitelyRamifiedPretowerAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ SurfaceWeightOneHomsAtEveryPrime A V, (∃! g, T.IsDifferentialFormOf V w g) ∧ ∀ g, T.IsDifferentialFormOf V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ SurfaceWeightOneHomsAtEveryPrime A V' ∧ T.IsDifferentialFormOf V' w g) ∧
      (∀ w' ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∀ g', T.IsDifferentialFormOf V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SurfaceWeightOneHomsAtEveryPrime A V ∧
        T.IsDifferentialFormOf V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', SemidirectProduct.inl v' = (e : ArithSemidirectProductAtEveryPrime A) * SemidirectProduct.inl v * (e : ArithSemidirectProductAtEveryPrime A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : ArithSemidirectProductAtEveryPrime A).right * (((e : ArithSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ SurfaceWeightOneHomsAtEveryPrime A V' ∧ T.IsDifferentialFormOf V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)

def ConjugationStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : FinitelyRamifiedPretowerAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A), ∃ (T' : FinitelyRamifiedPretowerAtEveryPrime A) (φ : T.KK ≃+* T'.KK),
    (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s)) ∧
    φ T.x = T'.x ∧ (∀ e : ArithSemidirectProductAtEveryPrime A, f * e * f⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
    (∀ (e : T.E) (e' : T'.E), (e' : ArithSemidirectProductAtEveryPrime A) = f * e * f⁻¹ → ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
    (∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p f.right * ((f.right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ SurfaceWeightOneHomsAtEveryPrime A V' ↔ w ∈ SurfaceWeightOneHomsAtEveryPrime A V) ∧ ∀ g, T'.IsDifferentialFormOf V' w' (φ g) ↔ T.IsDifferentialFormOf V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.HasOpenGroup → T'.HasOpenGroup)

def HyperplanePointGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (T : FinitelyRamifiedPretowerAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC), z.Alg A →
    (∀ j : Fin (M.d + 1), T.IsDifferentialFormOf M.V (fun v : X.F => form (z.c j) (M.ab v)) (g j)) → g ≠ 0 →
    GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsEmbeddingOverConstantsAtEveryPrime T.toPre0AtEveryPrime z.G io → ∑ j : Fin (M.d + 1), z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ : z.G.De => M.ab (q δ))

def NodalStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), ¬ NoStableNoncuspidalProcyclic p A.ρ1 (nil X.F) →
    ∃ (T : FinitelyRamifiedPretowerAtEveryPrime A) (N : Subgroup X.F), NodeAtEveryPrime T.toPre0AtEveryPrime ∧ IsOpen (N : Set X.F) ∧ TwoAtEveryPrime T.toPre0AtEveryPrime N

def ClassPointsOfHypothesesAtEveryPrime : Prop := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedGroupDataExistAtEveryPrime p → AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClassesOfPointAtEveryPrime p → Pt.AlgebraicFormsSpanAtEveryPrime p → HyperplanePointGivesBlockAtEveryPrime p →
    ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → Pts1AtEveryPrime A

def CoreStatement₂AtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T' : FinitelyRamifiedPretowerAtEveryPrime A) (N : Subgroup X.F), Pts1AtEveryPrime A → ExistsOpenTowerAtEveryPrime A →
    IsOpen (N : Set X.F) → TwoAtEveryPrime T'.toPre0AtEveryPrime N → ¬ NodeAtEveryPrime T'.toPre0AtEveryPrime

def TowerPropertyAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    T.E = ⊤ → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) = X.g → T.Tower

def CompleteCurveGivesTowerAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ),
    2 ≤ g → CurveSurfaceGroup.Act p ρ1 ρ → IsCurve1 p ρ1 (nil F) g →
    ∃ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (φ : X.F ≃* F) (T : PreAtEveryPrime A) (_ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)),
      Continuous φ ∧ A.G1 ≤ G1 ∧ (∀ (τ : A.G1) (σ : G1), (τ : padicAbsGaloisGroup p) = σ →
        ∃ u : F, ∀ y : X.F, φ (A.ρ1 τ y) = u * ρ1 σ (φ y) * u⁻¹) ∧ UniformWeights.HasHodgeTateMetabelianJets p X.ρ ∧ T.E = ⊤ ∧
      FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) = X.g

def SmoothCurveGroupNoNodeAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ),
    2 ≤ g → CurveSurfaceGroup.Act p ρ1 ρ → IsCurve1 p ρ1 (nil F) g → NoStableNoncuspidalProcyclic p ρ1 (nil F)

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N
