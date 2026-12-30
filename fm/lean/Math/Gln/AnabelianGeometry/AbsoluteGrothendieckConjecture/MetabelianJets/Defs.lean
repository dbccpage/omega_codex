import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.WeightStatement

namespace AbsoluteGrothendieck.TM
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (GaussField₂ form chi)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def MetabelianJetsHodgeTate (ρ : H0 →* MulAut F) : Prop := ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∀ j : ℕ,
  Spd p ρ {f | IsJetFunctional p N j f}
end

structure SurfaceGroupLiftData where
  H0 : Subgroup (padicInertiaSubgroup p)
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : H0 →* MulAut F
  hyp : GalHypS p H0 F ρ
  Ph : Type
  [jG : Group Ph]
  [liftTopology : TopologicalSpace Ph]
  [jTG : IsTopologicalGroup Ph]
  [liftCompact : CompactSpace Ph]
  [jH : T2Space Ph]
  [jD : TotallyDisconnectedSpace Ph]
  g : ℕ
  gen : Fin g × Fin 2 → Ph
  pr : Ph →* F
  ρt : H0 →* MulAut Ph
  e : Multiplicative ℤ_[p] →* Ph
  lift : IsSpecialLift p ρ Ph g gen pr ρt e
  s : ℤ → ℕ
  unif : SenWeightsSurfaceGroups.Unif p ρ s

attribute [instance] SurfaceGroupLiftData.iG SurfaceGroupLiftData.iT SurfaceGroupLiftData.iTG SurfaceGroupLiftData.iC SurfaceGroupLiftData.iH SurfaceGroupLiftData.iD SurfaceGroupLiftData.jG SurfaceGroupLiftData.liftTopology SurfaceGroupLiftData.jTG SurfaceGroupLiftData.liftCompact SurfaceGroupLiftData.jH
  SurfaceGroupLiftData.jD
variable {p}

structure OpenSubgroupAugmentationModule (X : SurfaceGroupLiftData p) extends Dat p where
  V : Subgroup X.F
  V_open : IsOpen (V : Set X.F)
  ab : X.F → Fin h → ℤ_[p]
  pair : Pair p X.ρ V act ab
  full : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0
  b : Fin R → V.comap X.pr
  free : IsFreeProPBasis p (V.comap X.pr) R b
  D : X.Ph → Fin R → padicIntMvPowerSeries p h
  foxDerivationMatrix : IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b Fin.elim0 D U
  δ_eq : ∀ r, δ r = ab (X.pr (b r))
  q : Fin f → X.Ph
  cos : ∀ y : X.Ph, ∃! k, y * (q k)⁻¹ ∈ V.comap X.pr
  ρ_eq : ∀ k, ρ k = D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹)
  pin : ∀ k : ℕ, Pin p act N (torsionPointRadius p k) U T

def HasEigenbasesAtTorsionPoints (X : SurfaceGroupLiftData p) : Prop := ∀ M : OpenSubgroupAugmentationModule X, M.L1 ∧ ∀ b : ℕ, 1 ≤ b → M.L2 b (M.V.index * X.s (-(b : ℤ)) - 1)

variable (p) in
structure Ctx extends SurfaceGroupLiftData p where
  jet : HasEigenbasesAtTorsionPoints toSurfaceGroupLiftData

instance : CoeOut (Ctx p) (SurfaceGroupLiftData p) := ⟨Ctx.toSurfaceGroupLiftData⟩

abbrev Mod (X : Ctx p) : Type := OpenSubgroupAugmentationModule X.toSurfaceGroupLiftData

variable (p)
def NoNegativeWeightOfMetabelianJets : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b →
    ∀ s : ℤ → ℕ, SenWeightsSurfaceGroups.Unif p ρ s → MetabelianJetsHodgeTate p ρ → NoNeg p ρ
def AuxiliaryGroupStatement : Prop := ∀ X : SurfaceGroupLiftData p, HasEigenbasesAtTorsionPoints X → NoNeg p X.ρ
def NoNegativeWeightWithLift : Prop := ∀ X : Ctx p, NoNeg p X.ρ
def MetabelianModulesExist : Prop := ∀ X : Ctx p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : Mod X, M.V = V) ∧
    ∀ M : Mod X, M.f = M.V.index ∧ M.n = (2 * X.g - 2) * M.V.index ∧
      (∀ (w : ℤ) (c : Fin M.h → ℂ_[p]), WtF p M.act w c ↔ (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V w) ∧
      ∀ φ : M.V → ℂ_[p], isContinuousHomToCp p M.V φ → ∃ c : Fin M.h → ℂ_[p], φ = fun v : M.V => form c (M.ab v)

def EigenbasisWeightCount : Prop := ∀ (X : Ctx p) (M : Mod X), M.L1 ∧ ∀ b : ℕ, 1 ≤ b →
    M.L2 b (M.V.index * X.s (-(b : ℤ)) - 1)

def TwistedConjugationAction : Prop := ∀ (X : Ctx p) (M : Mod X) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ), M.IsPt c b w →
    ∀ (v : X.F) (σ : X.H0) (γ : G.CC ≃+* G.CC) (α : Fin g → ℂ_[p]) (α' : Fin m → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)),
    (∀ y, v * X.ρ σ y * v⁻¹ ∈ M.V ↔ y ∈ M.V) → (∀ y, v * y * v⁻¹ ∈ M.V ↔ y ∈ M.V) → (∀ x, ‖γ x‖ = ‖x‖) →
    (∀ x, γ (G.io x) = G.io (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • x)) →
    (∀ i, ∀ y ∈ M.V, M.bt G c b i (M.ab (v * X.ρ σ y * v⁻¹)) =
      G.io (chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ (Fin.cons 1 w : Fin (m + 1) → ℤ) i * γ (M.bt G c b i (M.ab y))) →
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρ τ v * v⁻¹ ∈ M.V ∧
      (∀ k, form (c k) (M.ab (X.ρ τ v * v⁻¹)) =
        chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α k - α k) ∧
      ∀ i, form (b i) (M.ab (X.ρ τ v * v⁻¹)) =
        chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w i * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α' i - α' i) →
    ∃ y : (M.at' G c b w).Iso, y.γ = γ ∧
      (∀ i, y.u i = G.io (chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ (Fin.cons 1 w : Fin (m + 1) → ℤ) i) ∧
      y.a = Fin.cons (-∑ k, G.θ k * G.io (α k)) fun i => -((w i : G.CC) * G.io (α' i))

def SeparatedSubgroupShrinking : Prop := ∀ (X : Ctx p) (M M' : Mod X) (g : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (c' : Fin g → Fin M'.h → ℂ_[p]) (μ : ℝ), M.IsPt c Fin.elim0 Fin.elim0 → M'.V ≤ M.V →
    (∀ k, ∀ v ∈ M'.V, form (c' k) (M'.ab v) = form (c k) (M.ab v)) → 0 < μ →
    (∀ v ∈ M.V, ‖(M.ln G c).β 0 (M.ab v)‖ ≤ μ → v ∈ M'.V) →
    (∃ r, (M.ln G c).Good μ r) → (∃ r, (M'.ln G c').Good μ r) →
    ∀ x, (M'.ln G c').mul μ x = (M.ln G c).mul μ x

def WeightOneOccurs : Prop := ∀ (X : Ctx p) (M : Mod X), (∃ c : Fin M.h → ℂ_[p], c ≠ 0 ∧ WtF p M.act 1 c) ∧
    ∀ b : ℕ, 1 ≤ b → (∃ c : Fin M.h → ℂ_[p], c ≠ 0 ∧ WtF p M.act (-(b : ℤ)) c) → 1 ≤ X.s (-(b : ℤ))

def HolonomyAssembly : Prop := MetabelianModulesExist p → EigenbasisWeightCount p → TwistedConjugationAction p → SeparatedSubgroupShrinking p → ThickLeafTheorem p → ClassesStatement p → T0.BaseChangeStatement p →
    ThickLeafPointLemma p → SimpleObjectsUpToTwist p → NoNegativeWeightWithLift p

end
end AbsoluteGrothendieck.TM
