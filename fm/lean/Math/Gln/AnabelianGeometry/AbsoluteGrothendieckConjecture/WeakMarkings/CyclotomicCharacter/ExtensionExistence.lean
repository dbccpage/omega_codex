import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Main

namespace AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse AbsoluteGrothendieck.NodalDataConverse.In
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def wt_v3 : GraphFlag 0 3 → Fin (0 + 1) := fun _ => 0

theorem wt_ok3 : (in_sh 0 wt_v3).IsStableConnectedWithLeg := by
  refine ⟨by decide, ?_, fun A h0 _ v => ?_⟩
  · change ∀ v : Fin (0 + 1), 3 ≤ 2 * 0 + Fintype.card {b : GraphFlag 0 3 // wt_v3 b = v}
    decide
  · rw [Fin.fin_one_eq_zero v]
    exact h0

variable (p : ℕ) [Fact p.Prime]

theorem wt_inst : WeakMarkingExtensionExists p := by
  intro hp Γ hΓ
  obtain ⟨ε, hε⟩ := ((MarkedGraphOfGroups.induced_isomorphism_inputs_hold p).grp (Qb p) (RatFunc (Qb p)) (AlgebraicClosure (RatFunc (Qb p))) ∅).1
  obtain ⟨δ, hδ, -⟩ := in_dat p Γ 0 3 (in_sh 0 wt_v3) (fun _ => 1) (fun _ _ => 0) (fun _ => rfl)
    fun e => e.elim0
  obtain ⟨E, i1, i2, i3, i4, i5, i6, π, g, α, β, x, A, -, ⟨-, h1, h2, h3, h4, h5, h6⟩, -, h7, -⟩ :=
    proPNodalDatumRealised_holds p hp Γ 0 3 _ δ ε hΓ wt_ok3 hδ hε
  refine ⟨E, i1, i2, i3, i4, i5, i6, π, g, 3, α, β, x, padicCyclotomicChar.comp Γ.subtype, h1, h2, h3, h4, h5,
    ⟨padicCyclotomicChar_cont.comp continuous_subtype_val, ⊤, isOpen_univ, fun _ _ _ => rfl⟩, h6, fun c hc hx k => ?_⟩
  obtain ⟨e, -⟩ := (h7 c hc hx).1 k
  exact e.elim0

end
end AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
