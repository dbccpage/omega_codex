import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Main

noncomputable section
namespace ProPGrothendieck.IR
def IrreducibleFrattiniLayerExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension ℚ_[p] fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b → Algebra.trdeg ℚ_[p] F = d → ¬ G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}
def FrattiniLayerExample : Prop := ∀ q r d : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p = q → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ R j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Algebra.trdeg K F = d → MarkedSurfaceGroups.CyclotomicOnInertiaAtPoint p j π R a b → ¬ G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}
theorem irreducibleFrattiniLayerExample_holds : IrreducibleFrattiniLayerExample := fun p _ r d hp hr hd H => if_head.2 p r d hp hr hd (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u x e t o
  subst e
  exact H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 a b s u x t ((BB_and_BA_and_traceDeterminantExample.1 p ℚ_[p] hp (MarkedSurfaceGroups.Sp_padic₂ p) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u x).2
    ((if_head.1 p ℚ_[p] hp (MarkedSurfaceGroups.Sp_padic₂ p) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u x).1 o)))
theorem frattiniLayerExample_holds : FrattiniLayerExample := fun q r d hq hp hr hd H => inertiaCharacterCriterion_and_example_and_proP.2.1 q r d hq hp hr hd (by
  intro p _ K _ _ Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 g a b s u e e' t x gl
  subst e'
  have : T2Space Q := .of_injective_continuous c2 c1
  obtain ⟨V, o, ph⟩ := exists_isOpen_frattini s
  obtain ⟨O, le, cr, ir⟩ := exists_irreducible_layer_le gl V o
  exact H p K e Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 a b s u t x ⟨O, cr, fun f c => le.trans (ph f c), ir⟩)
end ProPGrothendieck.IR
