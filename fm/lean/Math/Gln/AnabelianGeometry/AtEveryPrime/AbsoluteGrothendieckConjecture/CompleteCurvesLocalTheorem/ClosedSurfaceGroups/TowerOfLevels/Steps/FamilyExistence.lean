import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.FamilyExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.TowerDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem step_property_change_forms_atEveryPrime {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} (Q : ∀ z1 : PtAtEveryPrime M', StepAtEveryPrime z0 z1 → Prop) (z1 : PtAtEveryPrime M') (s : StepAtEveryPrime z0 z1)
    (c : Fin (M'.d + 1) → Fin M'.h → ℂ_[p]) (h : c = z1.c) (wt : ∀ j, M'.ClosedFormHasWeight 1 (c j)) (ind : LinearIndependent ℂ_[p] c)
    (hc : ∀ j a, form (c (s.ι j)) a = form (z0.c j) (s.π a)) (hQ : Q z1 s) :
    Q ⟨c, wt, ind, z1.G⟩ ⟨s.k, s.hV, s.π, s.hπ, s.ι, hc, s.φ, s.φ_norm, s.mapCompEmbedding, s.φ_θ⟩ := by
  subst h
  exact hQ

theorem scale_zero_eq_self_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) : scAtEveryPrime z (fun _ => 0) = z := by
  have h : ∀ (c : Fin (M.d + 1) → Fin M.h → ℂ_[p]) (_ : c = z.c) wt ind, (⟨c, wt, ind, z.G⟩ : PtAtEveryPrime M) = z := by
    intro c h wt ind
    subst h
    rfl
  exact h _ (funext fun j => by simp) _ _

def IsFineStep₂AtEveryPrime (t : ℕ) {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} (z1 : PtAtEveryPrime M') (s : StepAtEveryPrime z0 z1) : Prop :=
  z1.Level ∧ (∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ s.Fine μ C) ∧
  (∀ x', z1.Cl x' → ∀ i j, ‖z1.eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + cHAtEveryPrime M)) ∧
  ∀ (T : TrAtEveryPrime z0 z0) (T' : TrAtEveryPrime z1 z1) (v : X.F), T'.y.Conj v → s.Compat s T T' → ∀ x' κ, z1.Cl x' →
    s.Clu x' κ → s.Clu (T'.map x') (T.map κ)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem exists_representative_cluster_atEveryPrime {M M' : L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ C : ℝ} (h : s.Fine μ C)
    {XX : Finset z.G.CC} (hX : z.Reps XX) {x' : z'.G.CC} (hx : z'.Cl x') :
    ∃ x ∈ XX, ∃ r : Fin M.h → ZMod (p ^ s.k), s.Clu x' (x + z.β fun i => ((r i).val : ℤ_[p])) := by
  obtain ⟨κ, h1, -⟩ := h.2.2.2.1 x' hx
  obtain ⟨x, h2, a, rfl⟩ := hX.2.2 κ h1.1
  have : ∀ i, ∃ b : ℤ_[p], ((PadicInt.toZModPow s.k (a i)).val : ℤ_[p]) - a i = (p : ℤ_[p]) ^ s.k * b := fun i => by
    haveI : NeZero (p ^ s.k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    refine Ideal.mem_span_singleton.1 ?_
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  choose b hb using this
  refine ⟨x, h2, fun i => PadicInt.toZModPow s.k (a i), _, b, h1, ?_⟩
  rw [add_assoc, ← top_beta_add_atEveryPrime]
  congr 2
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hb]
  ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm

end
