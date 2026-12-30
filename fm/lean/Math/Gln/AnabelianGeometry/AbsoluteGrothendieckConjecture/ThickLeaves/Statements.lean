import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements

namespace AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NoNeg {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) : Prop :=
  ∀ V U : Subgroup F, IsOpen (V : Set F) → IsOpen (U : Set F) → TowerIntersection p ρ V ≤ U → U ≤ V →
    ∀ (k : ℤ) (φ : U → ℂ_[p]), k < 0 → φ ∈ HomsOfWeight₂ p ρ U k → (∀ u : U, (u : F) ∈ TowerIntersection p ρ V → φ u = 0) → φ = 0

def ThickLeavesTheorem : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b →
    ∀ s : ℤ → ℕ, SenWeightsSurfaceGroups.Unif p ρ s → AugmentationJetsHodgeTate p ρ → NoNeg p ρ
def NoNegativeWeightWithLift : Prop := ∀ X : Ctx p, NoNeg p X.ρ
def WeightsZeroAndOne : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b →
    NoStableMaximalProcyclicClass p ρ → AugmentationJetsHodgeTate p ρ → OnlyWeightsZeroOne p ρ

def ThickLeafModulesExist : Prop := ∀ X : Ctx p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : Mod X, M.V = V) ∧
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

def ThickLeafTheorem : Prop := ∀ (M : Dat p) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ), M.L1 → M.IsPt c b w → ∀ μ δ0 : ℝ, 0 < μ → 0 < δ0 →
    ∃ (Γ : Finset G.CC) (δ : Fin m → ℝ), (∀ i, 0 < δ i ∧ δ i ≤ δ0) ∧ ∀ r0 : ℝ, ∃ r : ℝ, r0 ≤ r ∧
      Gen (M.bt G c b) (Fin.cons r fun i => δ i * r) ∧ (M.at' G c b w).Acts (Fin.cons r fun i => δ i * r) Γ μ

open Classical in
def ClassesStatement : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ)
    (L : LeafModule₂ p CC 0 M.h M.R M.f) (μ : ℝ), L = M.lf io β w → M.L1 → M.Tan io β w → 0 < μ → (∃ r, L.Good μ r) →
    (∀ r r', L.Good μ r' → r 0 ≤ r' 0 → Gen β r → 1 ≤ μ * r 0 → L.Good μ r) ∧
    (∀ r r' x, L.Good μ r → L.Good μ r' → L.GrowthClassSpan r μ x = L.GrowthClassSpan r' μ x) ∧
    (∀ r x x', L.Good μ r → Near (β 0) μ x x' → L.GrowthClassSpan r μ x = L.GrowthClassSpan r μ x') ∧
    (∃ XX, L.Reps μ XX) ∧
    (∀ XX, L.Reps μ XX → ∑ x ∈ XX, L.mul μ x = M.n ∧ (∀ r, L.Good μ r → L.W0 ⊔ ⨆ x ∈ XX, L.GrowthClassSpan r μ x = L.W1) ∧
      ∀ μ', μ ≤ μ' → ∀ x', L.mul μ' x' = ∑ x ∈ XX.filter (fun x => Near (β 0) μ' x' x), L.mul μ x) ∧
    ∀ (y : L.Iso) (x : CC), L.mul μ (y.map x) = L.mul μ x

def BaseChangeStatement : Prop := ∀ (M : Dat p) (CC CC' : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] [NontriviallyNormedField CC'] [IsUltrametricDist CC']
    [CompleteSpace CC'] [IsAlgClosed CC'] (io : ℂ_[p] →+* CC) (φ : CC →+* CC')
    (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ) (μ : ℝ), M.L1 → M.Tan io β w → (∀ x, ‖φ x‖ = ‖x‖) → 0 < μ →
    (∀ r0 : ℝ, ∃ r, r0 ≤ r 0 ∧ (M.lf io β w).Good μ r) →
    (∀ r0 : ℝ, ∃ r, r0 ≤ r 0 ∧ (M.lf (φ.comp io) (fun i a => φ (β i a)) w).Good μ r) →
    ∀ x, (M.lf (φ.comp io) (fun i a => φ (β i a)) w).mul μ (φ x) = (M.lf io β w).mul μ x

def ThickLeafPointLemma : Prop := ∀ (M : Dat p) (g : ℕ) (G : GaussField₂ p g) (c e : Fin g → Fin M.h → ℂ_[p]) (μ : ℝ), M.L1 →
    M.IsPt c Fin.elim0 Fin.elim0 → (∀ N : ℕ, M.IsPt (c + (p : ℂ_[p]) ^ N • e) Fin.elim0 Fin.elim0) → 0 < μ →
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ x, (M.ln G (c + (p : ℂ_[p]) ^ N • e)).mul μ x = (M.ln G c).mul μ x

def ThickLeafAuxiliaryLemma : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (β : Fin 2 → (Fin M.h → ℤ_[p]) → CC) (b cnt : ℕ)
    (L : LeafModule₂ p CC 1 M.h M.R M.f) (L0 : LeafModule₂ p CC 0 M.h M.R M.f) (μ : ℝ) (r : Fin 2 → ℝ),
    L = M.lf io β ![1, -(b : ℤ)] → L0 = M.lf io ![β 0] ![1] → 1 ≤ b → M.L1 → M.L2 b cnt →
    M.Tan io β ![1, -(b : ℤ)] → 0 < μ → L.Good μ r →
    L0.Good μ ![r 0] ∧
    (∀ x, Module.finrank (LeafSeriesFractionField 1 CC) (L.GrowthClassSpan r μ x) = L0.mul μ x + 1 ∧ L.W0 ≤ L.GrowthClassSpan r μ x ∧
      (∀ ψ ∈ L.GrowthClassSpan r μ x, L.LeafThetaConnection ψ ∈ L.GrowthClassSpan r μ x) ∧ ∀ x', Near (β 0) μ x x' → L.GrowthClassSpan r μ x = L.GrowthClassSpan r μ x') ∧
    (∀ y : L.Iso, ‖y.a 1‖ * r 1 ≤ μ * r 0 → ∀ x ψ,
      (fun i => ∑ l, y.γK (ψ l) * ik (y.J' l i)) ∈ L.GrowthClassSpan r μ (y.map x) ↔ ψ ∈ L.GrowthClassSpan r μ x) ∧
    ∀ XX, L0.Reps μ XX → L.W0 ⊔ ⨆ x ∈ XX, L.GrowthClassSpan r μ x = L.W1 ∧ ∃ l : ℕ, ∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions β r),
      ∃ φ : CC → Fin M.R → LeafSeriesFractionField 1 CC, (∀ x ∈ XX, φ x ∈ L.GrowthClassSpan r μ x ∧ φ x ∈ L.KernelPreservingRows (HolomorphicFunctions β r)) ∧
        sK 1 CC ^ l • ψ - ∑ x ∈ XX, φ x ∈ L.W0

def Closed {CC Ω : Type} [NontriviallyNormedField CC] {h : ℕ} (β : (Fin h → ℤ_[p]) → CC) (μ : ℝ)
    (ed : CC → Ω → Prop) (S : Set CC) : Prop :=
  ∀ x ∈ S, ∀ x', (Near β μ x x' ∨ ∃ y, ed x y ∧ ed x' y) → x' ∈ S

def SimpleObjectsUpToTwist : Prop := ∀ (M : Dat p) (g : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (ζ : Fin M.h → ℂ_[p])
    (b cnt : ℕ) (L : LeafModule₂ p G.CC 1 M.h M.R M.f) (μ : ℝ) (r : Fin 2 → ℝ), L = M.at' G c ![ζ] ![-(b : ℤ)] → 1 ≤ b →
    M.L1 → M.L2 b cnt → M.IsPt c ![ζ] ![-(b : ℤ)] → 0 < μ → L.Good μ r →
    ∃ (Ω : Type) (tn : G.CC → Ω → Ω) (ac : (G.CC ≃+* G.CC) → G.CC → Ω → Ω) (ed : G.CC → Ω → Prop)
      (ν : Set G.CC → ℕ),
      (∀ y, tn 0 y = y) ∧ (∀ a a' y, tn (a + a') y = tn a (tn a' y)) ∧
      (∀ x x' y, Near (L.β 0) μ x x' → ed x y → ed x' y) ∧
      (∀ x, ∃ Y : Finset Ω, Y.card ≤ (M.ln G c).mul μ x ∧ (∀ y, ed x y ↔ y ∈ Y) ∧
        (0 < (M.ln G c).mul μ x → Y.Nonempty)) ∧
      (∀ x y a, ed x y → tn a y = y → ∃ (t : ℕ) (a' : Fin M.h → ℤ_[p]), 1 ≤ t ∧ t ≤ (M.ln G c).mul μ x ∧
        ‖(t : G.CC) * a + (b : G.CC) * L.β 1 a'‖ * r 1 ≤ 1) ∧
      (∀ j j' : L.Iso, ∀ y, ac (j'.γ.trans j.γ) (j.u 1 * j.γ (j'.u 1)) y = ac j.γ (j.u 1) (ac j'.γ (j'.u 1) y)) ∧
      (∀ j : L.Iso, Function.Bijective (ac j.γ (j.u 1)) ∧
        (∀ a y, ac j.γ (j.u 1) (tn a y) = tn (j.u 1 * j.γ a) (ac j.γ (j.u 1) y)) ∧
        ((∀ x, j.γ (G.io x) = G.io x) → j.u 1 = 1 → ∀ x y, ed x y → ac j.γ (j.u 1) y = y) ∧
        (‖j.a 1‖ * r 1 ≤ μ * r 0 → (∀ x y, ed (j.map x) (tn (j.a 1) (ac j.γ (j.u 1) y)) ↔ ed x y) ∧
          ∀ S, Closed p (L.β 0) μ ed S → ν (j.map '' S) = ν S)) ∧
      ν Set.univ = cnt ∧
      (∀ S S', Closed p (L.β 0) μ ed S → Closed p (L.β 0) μ ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S') ∧
      ∀ S, (∀ x ∈ S, (M.ln G c).mul μ x = 0) → ν S = 0

def HolonomyAssembly : Prop := ThickLeafModulesExist p → EigenbasisWeightCount p → TwistedConjugationAction p → SeparatedSubgroupShrinking p → ThickLeafTheorem p → ClassesStatement p → BaseChangeStatement p →
    ThickLeafPointLemma p → SimpleObjectsUpToTwist p → NoNegativeWeightWithLift p

end
end AbsoluteGrothendieck.T0
