import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodalInstances.MarkedExtensionsWithNode
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse.In
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def bouquetFlagVertex (g : ℕ) : GraphFlag g 0 → Fin (0 + 1) := fun _ => 0

theorem ok0_nodal_shape_of_two_le_genus {g : ℕ} (hg : 2 ≤ g) : IsStableConnectedLegless (in_sh 0 (bouquetFlagVertex g)) := by
  refine ⟨by omega, ?_, fun A h0 _ v => ?_⟩
  · change ∀ v : Fin (0 + 1), 3 ≤ 2 * 0 + Fintype.card {b : GraphFlag g 0 // bouquetFlagVertex g b = v}
    intro v
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun b => Subsingleton.elim (α := Fin 1) _ _)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · rw [Fin.fin_one_eq_zero v]
    exact h0

variable (p : ℕ) [Fact p.Prime]

theorem closedNodalExtensionsExist_of_datum (hEx : NodalExtensionExistsOfDatum p) (hC : NodeGivesCircleWithSection p) : ClosedNodalExtensionsExist p := by
  intro hp Γ g hΓ hg
  obtain ⟨ε, hε⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  obtain ⟨δ, hδ, -⟩ := in_dat p Γ g 0 (in_sh 0 (bouquetFlagVertex g)) (fun _ => 1) (fun _ _ => 0) (fun _ => rfl)
    fun _ => ⟨continuous_const, fun _ _ => by rw [mul_zero, add_zero]⟩
  obtain ⟨E, i1, i2, i3, i4, i5, i6, π, g', a, b, A, -, h1, h0, h2, -⟩ := hEx hp Γ g _ δ ε hΓ (ok0_nodal_shape_of_two_le_genus hg) hδ hε
  have h4 : (∑ _v : Fin (0 + 1), 0) + g = g' + 0 := h2.2.2.2.1
  rw [Finset.sum_const_zero] at h4
  obtain rfl : g' = g := by omega
  exact ⟨E, i1, i2, i3, i4, i5, i6, π, a, b, h1, h0, hC hp Γ E π g' a b h1 h0⟩

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
