import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.StableStepInduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure sc_B0 {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) where
  M : ModAtEveryPrime X
  z : PtAtEveryPrime M
  full : M.IsFull
  alg : (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A
  lev : z.Level
  n3 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3AtEveryPrime X V
  E0 : Subgroup (CrossedProductAtEveryPrime A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  U0_le : U0 ≤ A.G1
  mem0 : ∀ e : CrossedProductAtEveryPrime A, e ∈ E0 ↔ e.left ∈ M.V ∧ glAtEveryPrime e ∈ U0
  law : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
    ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

structure sc_St {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (b : sc_B0 A) where
  M : ModAtEveryPrime X
  z : PtAtEveryPrime M
  full : M.IsFull
  alg : (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A
  N : CrossedProductAtEveryPrime A → Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  N_int : ∀ e ∈ b.E0, ∀ i j, ‖N e i j‖ ≤ 1
  N_eq : ∀ e ∈ b.E0, ∀ v ∈ M.V, cjAtEveryPrime e v ∈ M.V ∧ ∀ i, form (z.c i) (M.ab (cjAtEveryPrime e v)) =
    chi p (glAtEveryPrime e) * ∑ j, N e i j * glAtEveryPrime e • form (z.c j) (M.ab v)

def StableInductionStep {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (b : sc_B0 A) : Prop :=
  ∀ (L : sc_St b) (k : ℕ), 1 ≤ k → ∃ (L' : sc_St b) (s : StepAtEveryPrime L.z L'.z), s.k = k ∧ ∀ e ∈ b.E0, s.Blk s (L'.N e)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_b0 {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (hD : M.IsFull) (hl : z.Level) (hz : (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A)
    (h3 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3AtEveryPrime X V) :
    ∃ b : sc_B0 A, (⟨b.M, b.z⟩ : Σ M : ModAtEveryPrime X, PtAtEveryPrime M) = ⟨M, z⟩ := by
  obtain ⟨U, hU, hU2⟩ := hz
  obtain ⟨U', hU', -, hco⟩ := A.co_small M.V (exists_pair_foxDerivationMatrix₂_atEveryPrime M).1
  let U0 : Subgroup (padicAbsGaloisGroup p) := U ⊓ (U' ⊓ A.G1)
  let E0 : Subgroup (CrossedProductAtEveryPrime A) :=
    { carrier := {e | e.left ∈ M.V ∧ glAtEveryPrime e ∈ U0}
      mul_mem' := fun {a c} ha hc => by
        refine ⟨?_, ?_⟩
        · rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.mul_left]
          exact mul_mem (mul_mem ha.1 (hU2 a.right ha.2.1 c.left hc.1).1) (hco _ _ ha.2.2.1 hc.2.2.1)
        · change ((a * c).right : padicAbsGaloisGroup p) ∈ U0
          rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.mul_right, Subgroup.coe_mul]
          exact mul_mem ha.2 hc.2
      one_mem' := by
        refine ⟨?_, ?_⟩
        · rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.one_left]; exact one_mem _
        · change ((1 : CrossedProductAtEveryPrime A).right : padicAbsGaloisGroup p) ∈ U0
          rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.one_right]; exact one_mem _
      inv_mem' := fun {a} ha => by
        have hi : ((a.right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U := by
          rw [Subgroup.coe_inv]; exact inv_mem ha.2.1
        refine ⟨?_, ?_⟩
        · rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inv_left]
          have hi' : ((a.right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U' := by
            rw [Subgroup.coe_inv]; exact inv_mem ha.2.2.1
          exact mul_mem (inv_mem (hco _ _ hi' ha.2.2.1)) (hU2 a.right⁻¹ hi a.left⁻¹ (inv_mem ha.1)).1
        · change ((a⁻¹).right : padicAbsGaloisGroup p) ∈ U0
          rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inv_right, Subgroup.coe_inv]
          exact inv_mem ha.2 }
  exact ⟨sc_B0.mk M z hD ⟨U, hU, hU2⟩ hl h3 E0 U0 (hU.inter (hU'.inter A.G1_open)) (inf_le_right.trans inf_le_right) (fun e => Iff.rfl)
    (fun u hu v hv => hU2 u hu.1 v hv), rfl⟩

def sc_L0 {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (b : sc_B0 A) : sc_St b where
  M := b.M
  z := b.z
  full := b.full
  alg := b.alg
  N := fun _ => 1
  N_int := fun e _ i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  N_eq := fun e he v hv => by
    have he' := (b.mem0 e).1 he
    have h := b.law e.right he'.2 v hv
    refine ⟨mul_mem (mul_mem he'.1 h.1) (inv_mem he'.1), fun i => ?_⟩
    simp only [cjAtEveryPrime]
    rw [AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime.sc_ab_conj b.M he'.1 h.1, h.2 i]
    simp [Matrix.one_apply]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {b : sc_B0 A} (hc : StableInductionStep b) (κ : KapAtEveryPrime X)

def sc_kf (L : sc_St b) : ℕ := max 1 (κ b.M b.z L.M)

def sc_next (L : sc_St b) : sc_St b := Classical.choose (hc L (sc_kf κ L) (le_max_left _ _))

def sc_step (L : sc_St b) : StepAtEveryPrime L.z (sc_next hc κ L).z :=
  Classical.choose (Classical.choose_spec (hc L (sc_kf κ L) (le_max_left _ _)))

theorem sc_step_spec (L : sc_St b) : (sc_step hc κ L).k = sc_kf κ L ∧
    ∀ e ∈ b.E0, (sc_step hc κ L).Blk (sc_step hc κ L) ((sc_next hc κ L).N e) :=
  Classical.choose_spec (Classical.choose_spec (hc L (sc_kf κ L) (le_max_left _ _)))

def sc_seq (l : ℕ) : sc_St b := Nat.rec (sc_L0 b) (fun _ L => sc_next hc κ L) l

theorem sc_seq_le (l : ℕ) : (sc_seq hc κ l).M.V ≤ b.M.V := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact fun v hv => ih (((sc_step hc κ (sc_seq hc κ l)).hV v).1 hv).1

def sc_mk : ScAtEveryPrime A where
  M l := (sc_seq hc κ l).M
  z l := (sc_seq hc κ l).z
  s l := sc_step hc κ (sc_seq hc κ l)
  full l := (sc_seq hc κ l).full
  kpos l := by rw [(sc_step_spec hc κ _).1]; exact le_max_left _ _
  alg l := (sc_seq hc κ l).alg
  lev0 := b.lev
  E0 := b.E0
  U0 := b.U0
  U0_open := b.U0_open
  mem0 := b.mem0
  N l := (sc_seq hc κ l).N
  N_int l := (sc_seq hc κ l).N_int
  N_eq l := (sc_seq hc κ l).N_eq
  N_zero _ _ := rfl
  N_blk l := (sc_step_spec hc κ (sc_seq hc κ l)).2
  n3 l := b.n3 _ (exists_pair_foxDerivationMatrix₂_atEveryPrime (sc_seq hc κ l).M).1 (sc_seq_le hc κ l)

theorem sc_mk_big : (sc_mk hc κ).Big κ := fun l => by
  change κ b.M b.z (sc_seq hc κ l).M ≤ (sc_step hc κ (sc_seq hc κ l)).k
  rw [(sc_step_spec hc κ _).1]
  exact le_max_right _ _

end

theorem sc_ScEx_of_core (hcore : ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (b : sc_B0 A), StableInductionStep b) :
    StableStepChainsExistAtEveryPrime p := fun X A M z h1 h2 h3 h4 κ => by
  obtain ⟨b, hb⟩ := sc_b0 A M z h1 h2 h3 h4
  exact ⟨sc_mk (hcore X A b) κ, sc_mk_big (hcore X A b) κ, hb⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.ScAtEveryPrime

end
