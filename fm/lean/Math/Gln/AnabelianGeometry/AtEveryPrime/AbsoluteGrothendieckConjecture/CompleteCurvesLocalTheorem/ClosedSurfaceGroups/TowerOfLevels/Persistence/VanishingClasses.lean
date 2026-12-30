import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.VanishingClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.TowerDefs

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {Φ : FamAtEveryPrime A}

theorem exists_eventually_mem_coset_and_pow_dvd_sub_atEveryPrime (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) {h : ℕ} (k : ℕ) (v : ℕ → X.F)
    (b : ℕ → Fin h → ℤ_[p]) (Q : ℕ → Prop) (hQ : ∀ᶠ t in NonprincipalUltrafilter, Q t) :
    ∃ t0, Q t0 ∧ ∀ᶠ t in NonprincipalUltrafilter, (v t0)⁻¹ * v t ∈ W ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ b t i - b t0 i := by
  haveI : Finite (X.F ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let F : ℕ → (X.F ⧸ W) × (Fin h → ZMod (p ^ k)) := fun t =>
    (QuotientGroup.mk (v t), fun i => PadicInt.toZModPow k (b t i))
  obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ t in NonprincipalUltrafilter, F t = c :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun t => ⟨F t, rfl⟩)
  obtain ⟨t0, h1, h2⟩ := (hQ.and hc).exists
  refine ⟨t0, h1, hc.mono fun t ht => ?_⟩
  have e : F t0 = F t := h2.trans ht.symm
  refine ⟨QuotientGroup.eq.1 (congrArg Prod.fst e), fun i => ?_⟩
  have e2 : PadicInt.toZModPow k (b t0 i) = PadicInt.toZModPow k (b t i) := congrFun (congrArg Prod.snd e) i
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, e2, sub_self]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp

end
