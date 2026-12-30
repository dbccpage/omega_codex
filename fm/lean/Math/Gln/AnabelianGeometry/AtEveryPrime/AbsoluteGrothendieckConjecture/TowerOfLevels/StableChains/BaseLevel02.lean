import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.BaseLevel02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Defs02


namespace AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_ab_conj {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {w x : X.F} (hw : w ∈ M.V) (hx : x ∈ M.V) :
    M.ab (w * x * w⁻¹) = M.ab x := by
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := M.ex
  funext i
  have h : ∀ x ∈ M.V, ∀ y ∈ M.V, M.ab (x * y) i = M.ab x i + M.ab y i := (hpair.2.2.1 i).2
  have h1 : M.ab 1 i = 0 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    linear_combination -this
  have h2 : M.ab w i + M.ab w⁻¹ i = 0 := by
    rw [← h w hw w⁻¹ (inv_mem hw), mul_inv_cancel, h1]
  rw [h (w * x) (mul_mem hw hx) w⁻¹ (inv_mem hw), h w hw x hx]
  linear_combination h2

theorem sc_b0 {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (hD : M.IsFull) (hl : z.Level) (hz : z.Alg A)
    (h3 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3AtEveryPrime X V) :
    ∃ b : sc_B0 A, (⟨b.M, b.z⟩ : Σ M : ModAtEveryPrime X, PtAtEveryPrime M) = ⟨M, z⟩ := by
  obtain ⟨U, hU, hU2⟩ := hz
  let U0 : Subgroup (padicAbsGaloisGroup p) := U ⊓ A.G1
  let E0 : Subgroup (ArithSemidirectProduct₂AtEveryPrime A) :=
    { carrier := {e | e.left ∈ M.V ∧ glAtEveryPrime e ∈ U0}
      mul_mem' := fun {a c} ha hc => by
        refine ⟨?_, ?_⟩
        · rw [SemidirectProduct.mul_left]
          exact mul_mem ha.1 (hU2 a.right ha.2.1 c.left hc.1).1
        · change ((a * c).right : padicAbsGaloisGroup p) ∈ U0
          rw [SemidirectProduct.mul_right, Subgroup.coe_mul]
          exact mul_mem ha.2 hc.2
      one_mem' := by
        refine ⟨?_, ?_⟩
        · rw [SemidirectProduct.one_left]; exact one_mem _
        · change ((1 : ArithSemidirectProduct₂AtEveryPrime A).right : padicAbsGaloisGroup p) ∈ U0
          rw [SemidirectProduct.one_right]; exact one_mem _
      inv_mem' := fun {a} ha => by
        have hi : ((a.right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ U := by
          rw [Subgroup.coe_inv]; exact inv_mem ha.2.1
        refine ⟨?_, ?_⟩
        · rw [SemidirectProduct.inv_left]
          exact (hU2 a.right⁻¹ hi a.left⁻¹ (inv_mem ha.1)).1
        · change ((a⁻¹).right : padicAbsGaloisGroup p) ∈ U0
          rw [SemidirectProduct.inv_right, Subgroup.coe_inv]
          exact inv_mem ha.2 }
  exact ⟨sc_B0.mk M z hD ⟨U, hU, hU2⟩ hl h3 E0 U0 (hU.inter A.G1_open) inf_le_right (fun e => Iff.rfl)
    (fun u hu v hv => hU2 u hu.1 v hv), rfl⟩

def sc_L0 {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (b : sc_B0 A) : sc_St b where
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
    rw [sc_ab_conj b.M he'.1 h.1, h.2 i]
    simp [Matrix.one_apply]

end

end AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
