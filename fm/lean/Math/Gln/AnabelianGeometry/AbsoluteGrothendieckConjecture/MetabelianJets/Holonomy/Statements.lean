import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.TM.HolonomyTower
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
abbrev ch {X : AbsoluteGrothendieck.TM.Ctx p} (σ : X.H0) : ℂ_[p] := chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
abbrev ga {X : AbsoluteGrothendieck.TM.Ctx p} (σ : X.H0) (x : ℂ_[p]) : ℂ_[p] := ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • x

structure Tow (X : AbsoluteGrothendieck.TM.Ctx p) where
  V : Subgroup X.F
  b : ℕ
  b_pos : 1 ≤ b
  ζ : X.F → ℂ_[p]
  H : Subgroup X.H0
  H_open : ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ X.H0 ∧
    ∀ σ : X.H0, σ ∈ H ↔ (σ : padicInertiaSubgroup p) ∈ H'
  hom : isContinuousHomToCp p V fun v => ζ v
  eig : ∀ σ ∈ H, ∀ v ∈ V, ζ (X.ρ σ v) = ch σ ^ (-(b : ℤ)) * ga σ (ζ v)
  ne : ∃ v ∈ V, ζ v ≠ 0
  opn : ∀ i, IsOpen (tow p X.ρ V i : Set X.F)
  anti : ∀ i, tow p X.ρ V (i + 1) ≤ tow p X.ρ V i
  keep : ∀ i, ∀ v ∈ V, ∀ σ ∈ H, ∀ y, v * X.ρ σ y * v⁻¹ ∈ tow p X.ρ V i ↔ y ∈ tow p X.ρ V i
  pw : ∀ i, ∀ y ∈ tow p X.ρ V i, y ^ p ∈ tow p X.ρ V (i + 1)
  ker : ∀ i (y : tow p X.ρ V i), (∀ φ ∈ HomsOfWeight₂ p X.ρ (tow p X.ρ V i) 1, φ y = 0) → (y : X.F) ∈ tow p X.ρ V (i + 1)
  small : ∀ ε : ℝ, 0 < ε → ∃ i0, ∀ i, i0 ≤ i → ∀ y ∈ tow p X.ρ V i, ‖ζ y‖ ≤ ε

abbrev Tow.W {X : AbsoluteGrothendieck.TM.Ctx p} (T : Tow X) (i : ℕ) : Subgroup X.F := tow p X.ρ T.V i

structure Lat {X : AbsoluteGrothendieck.TM.Ctx p} (T : Tow X) (i : ℕ) (M : AbsoluteGrothendieck.TM.Mod X) where
  hV : M.V = T.W i
  g : ℕ
  lv : Fin g → ℕ
  levelLe : ∀ l, lv l ≤ i
  existsLevelEqZero : ∃ l, lv l = 0
  C : Fin g → X.F → ℂ_[p]
  C_wt : ∀ l, (fun y : T.W (lv l) => C l y) ∈ HomsOfWeight₂ p X.ρ (T.W (lv l)) 1
  c : Fin g → Fin M.h → ℂ_[p]
  c_eq : ∀ l, ∀ y ∈ T.W i, form (c l) (M.ab y) = C l y
  c_wt : ∀ l, WtF p M.act 1 (c l)
  c_ind : LinearIndependent ℂ_[p] c
  z : Fin M.h → ℂ_[p]
  z_eq : ∀ y ∈ T.W i, form z (M.ab y) = T.ζ y
  z_wt : WtF p M.act (-(T.b : ℤ)) z
  z_ne : z ≠ 0
  sep : ∀ k, k ≤ i → ∀ y ∈ T.W k, (∀ l, lv l ≤ k → C l y = 0) → y ∈ T.W (k + 1)
  mat : ∀ v ∈ T.V, ∀ σ ∈ T.H, ∃ N N' : Matrix (Fin g) (Fin g) ℂ_[p], (∀ l j, ‖N l j‖ ≤ 1) ∧ (∀ l j, ‖N' l j‖ ≤ 1) ∧
    N' * N = 1 ∧ N * N' = 1 ∧ (∀ l j, lv l ≠ lv j → N l j = 0 ∧ N' l j = 0) ∧
    (∀ l, ∀ y ∈ T.W i, C l (v * X.ρ σ y * v⁻¹) = ch σ * ∑ j, N l j * ga σ (C j y)) ∧
    (σ = 1 → ∀ l j, v ∈ T.W (lv l) → N l j = if l = j then 1 else 0)

def pt {g h : ℕ} (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) (n : ℕ → ℕ) (k : ℕ) : Fin g → Fin h → ℂ_[p] :=
  fun l => if lv l ≤ k then (p : ℂ_[p]) ^ n (lv l) • c l else 0

def Sub {g g0 : ℕ} (G : GaussField₂ p g) (lv : Fin g → ℕ) (k : ℕ) (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin g)
    (ψ : G0.CC →+* G.CC) : Prop :=
  (∀ l, l ∈ Set.range ι ↔ lv l ≤ k) ∧ (∀ a, ‖ψ a‖ = ‖a‖) ∧ (∀ a, ψ (G0.io a) = G.io a) ∧ ∀ j, ψ (G0.θ j) = G.θ (ι j)

def Lat.bk {X : AbsoluteGrothendieck.TM.Ctx p} {T : Tow X} {i : ℕ} {M : AbsoluteGrothendieck.TM.Mod X} (Λ : Lat T i M) (G : GaussField₂ p Λ.g) (n : ℕ → ℕ) (k : ℕ)
    (v : X.F) : G.CC := ∑ l, if Λ.lv l ≤ k then G.θ l * G.io ((p : ℂ_[p]) ^ n (Λ.lv l) * Λ.C l v) else 0

def Lat.HasBoundedPrimitives {X : AbsoluteGrothendieck.TM.Ctx p} {T : Tow X} {i : ℕ} {M : AbsoluteGrothendieck.TM.Mod X} (Λ : Lat T i M) (B : ℝ) : Prop :=
  (∀ l, ∀ y ∈ T.W (Λ.lv l), ‖Λ.C l y‖ ≤ B) ∧ ∀ v ∈ T.V, ∃ (α : Fin Λ.g → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ (∀ l, ‖α l‖ ≤ B) ∧ (∀ l, v ∈ T.W (Λ.lv l) → α l = Λ.C l v) ∧
    ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → τ ∈ T.H ∧ X.ρ τ v * v⁻¹ ∈ T.W i ∧
      ∀ l, Λ.C l (X.ρ τ v * v⁻¹) = ch τ * ga τ (α l) - α l
end

variable (p : ℕ) [Fact p.Prime]

def ReductionToTower : Prop := AbsoluteGrothendieck.TM.MetabelianModulesExist p → ∀ X : AbsoluteGrothendieck.TM.Ctx p, ¬ NoNeg p X.ρ → Nonempty (Tow X)

def GradedStableLatticeExists : Prop := AbsoluteGrothendieck.TM.MetabelianModulesExist p → AbsoluteGrothendieck.TM.WeightOneOccurs p → ∀ (X : AbsoluteGrothendieck.TM.Ctx p) (T : Tow X) (i : ℕ) (M : AbsoluteGrothendieck.TM.Mod X),
    M.V = T.W i → Nonempty (Lat T i M)

def BoundedPrimitivesSeparation : Prop := ∀ (X : AbsoluteGrothendieck.TM.Ctx p) (T : Tow X) (i : ℕ) (M : AbsoluteGrothendieck.TM.Mod X) (Λ : Lat T i M),
    (∃ B : ℝ, 0 < B ∧ Λ.HasBoundedPrimitives B) ∧ ∃ m0 : ℝ, 0 < m0 ∧ ∀ k, k ≤ i → ∀ y ∈ T.W k, y ∉ T.W (k + 1) →
      ∃ l, Λ.lv l ≤ k ∧ m0 ≤ ‖Λ.C l y‖

def NotFiniteExponentAction : Prop := AbsoluteGrothendieck.TM.MetabelianModulesExist p → ∀ (X : AbsoluteGrothendieck.TM.Ctx p) (T : Tow X) (K : ℕ), 1 ≤ K →
    ¬ ∀ σ ∈ T.H, ∀ v ∈ T.V, T.ζ (X.ρ (σ ^ K) v) = T.ζ v

def ClassesNearLevelFields : Prop := T0.ThickLeafTheorem p → T0.ClassesStatement p → T0.BaseChangeStatement p → T0.ThickLeafPointLemma p → ∀ (M : Dat p) (g : ℕ) (G : GaussField₂ p g)
    (lv : Fin g → ℕ) (c : Fin g → Fin M.h → ℂ_[p]) (i : ℕ) (m0 B : ℝ), M.L1 → (∀ l, WtF p M.act 1 (c l)) →
    LinearIndependent ℂ_[p] c → (∃ l, lv l = 0) → (∀ l, lv l ≤ i) → 0 < m0 → 0 < B →
    ∃ (n : ℕ → ℕ) (μ : ℕ → ℝ), (∀ k, 0 < μ k) ∧ (∀ k, μ (k + 1) ≤ μ k) ∧
      (∀ j k, j ≤ k → μ k < m0 * (p : ℝ) ^ (-(n j : ℤ))) ∧ (∀ j k, k < j → B * (p : ℝ) ^ (-(n j : ℤ)) ≤ μ k) ∧
      ∀ k, k ≤ i → ∃ (g0 : ℕ) (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin g) (ψ : G0.CC →+* G.CC), Sub G lv k G0 ι ψ ∧
        ∀ x, 0 < (M.ln G (pt lv c n i)).mul (μ i) x →
          ∃ κ, Near ((M.ln G (pt lv c n k)).β 0) (μ k) (ψ κ) x

def LinePlaneAutomorphisms : Prop := AbsoluteGrothendieck.TM.TwistedConjugationAction p → ∀ (X : AbsoluteGrothendieck.TM.Ctx p) (T : Tow X) (i : ℕ) (M : AbsoluteGrothendieck.TM.Mod X) (Λ : Lat T i M)
    (G : GaussField₂ p Λ.g) (n : ℕ → ℕ) (B : ℝ), Λ.HasBoundedPrimitives B →
    M.IsPt (pt Λ.lv Λ.c n i) Fin.elim0 Fin.elim0 ∧ M.IsPt (pt Λ.lv Λ.c n i) ![Λ.z] ![-(T.b : ℤ)] ∧
    (∀ k, k ≤ i → ∀ y ∈ T.W i, (M.ln G (pt Λ.lv Λ.c n k)).β 0 (M.ab y) = Λ.bk G n k y) ∧
    (∀ σ ∈ T.H, ∃ (j : (M.at' G (pt Λ.lv Λ.c n i) ![Λ.z] ![-(T.b : ℤ)]).Iso) (j0 : (M.ln G (pt Λ.lv Λ.c n i)).Iso),
      (∀ x, j0.map x = j.map x) ∧ (∀ a, j.γ (G.io a) = G.io (ga σ a)) ∧ j.u 0 = G.io (ch σ) ∧
      j.u 1 = G.io (ch σ ^ (-(T.b : ℤ))) ∧ j.a 1 = 0) ∧
    ∀ (k g0 : ℕ) (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin Λ.g) (ψ : G0.CC →+* G.CC) (μ : ℝ), k ≤ i → Sub G Λ.lv k G0 ι ψ →
      0 ≤ μ → (∀ j, k < j → B * (p : ℝ) ^ (-(n j : ℤ)) ≤ μ) → ∀ v ∈ T.W k,
      ∃ (j : (M.at' G (pt Λ.lv Λ.c n i) ![Λ.z] ![-(T.b : ℤ)]).Iso) (j0 : (M.ln G (pt Λ.lv Λ.c n i)).Iso),
        (∀ x, j0.map x = j.map x) ∧ (∀ a, j.γ (ψ a) = ψ a) ∧ j.u 0 = 1 ∧ j.u 1 = 1 ∧
        j.a 1 = (T.b : G.CC) * G.io (T.ζ v) ∧ ‖j.a 0 + Λ.bk G n k v‖ ≤ μ

def HolonomyArgumentAssembly : Prop := ClassOrbitHolonomy → InvariantBlockHolonomy → ReductionToTower p → GradedStableLatticeExists p → BoundedPrimitivesSeparation p → NotFiniteExponentAction p → ClassesNearLevelFields p →
    LinePlaneAutomorphisms p → AbsoluteGrothendieck.TM.WeightOneOccurs p → AbsoluteGrothendieck.TM.HolonomyAssembly p

end
end AbsoluteGrothendieck.TM.HolonomyTower
