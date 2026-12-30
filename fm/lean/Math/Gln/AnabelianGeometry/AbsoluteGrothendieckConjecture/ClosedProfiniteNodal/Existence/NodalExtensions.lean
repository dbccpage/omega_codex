import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivalenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.Instances
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Examples.ExistenceEveryGenus

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.NodalDataConverse.In (in_sh)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ex_inst (hEx : NodalExtensionExistsOfDatum p) (hB : ClosedNodalConverse p) (hp : p ≠ 2) (Γ : Subgroup (padicAbsGaloisGroup p))
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {k r g : ℕ} (vx : GraphFlag k 0 → Fin (r + 1)) (hS : IsStableConnectedShape (in_sh r vx)) (hg : g + r = k) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (G : CuspidalGraphOfGroups π.ker k 0),
      IsClosedSurfaceExtensionInertiaOnH2 p π α β ∧ LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G := by
  obtain ⟨ε, hε⟩ := NodalCurveGraphOfGroups.in_eps p
  obtain ⟨δ, hδ, -⟩ := NodalCurveGraphOfGroups.in_inst p Γ k 0 (in_sh r vx) (fun _ => 1) (fun _ _ => 0) (fun _ => rfl)
    fun _ => ⟨continuous_const, fun _ _ => by rw [mul_zero, add_zero]⟩
  obtain ⟨E, i1, i2, i3, i4, i5, i6, π, g', α, β, A, -, h1, h2, -⟩ := hEx hp Γ k _ δ ε hΓ hS hδ hε
  have h4 : (∑ _v : Fin (r + 1), 0) + k = g' + r := h2.2.2.2.1
  rw [Finset.sum_const_zero] at h4
  obtain rfl : g' = g := by omega
  obtain ⟨h5, h6⟩ := hB hp Γ E π g' α β k _ h1 h2
  exact ⟨E, i1, i2, i3, i4, i5, i6, π, α, β, A.gr, h5, h2, h6⟩

def ex_v : GraphFlag 3 0 → Fin (1 + 1)
  | Sum.inl (_, s) => if s then 1 else 0
  | Sum.inr _ => 0

theorem isStableConnectedShape_example : IsStableConnectedShape (in_sh 1 ex_v) := by
  refine ⟨by decide, ?_, fun A h0 h => ?_⟩
  · change ∀ v : Fin (1 + 1), 3 ≤ 2 * 0 + Fintype.card {b : GraphFlag 3 0 // ex_v b = v}
    decide
  · exact Fin.forall_fin_two.2 ⟨h0, (h 0).1 h0⟩

theorem closedProfiniteNodalExists_of_converse (hEx : NodalExtensionExistsOfDatum p) (hB : ClosedNodalConverse p) : ClosedProfiniteNodalExists p := fun hp Γ hΓ =>
  ex_inst p hEx hB hp Γ hΓ ex_v isStableConnectedShape_example rfl

theorem closedProfiniteNodalExistsGenus_of_converse (hEx : NodalExtensionExistsOfDatum p) (hB : ClosedNodalConverse p) : ClosedProfiniteNodalExistsGenus p := fun hp Γ g hΓ hg =>
  ex_inst p hEx hB hp Γ hΓ (ClosedProPSurfaceNodal.bouquetFlagVertex g) (ClosedProPSurfaceNodal.ok0_nodal_shape_of_two_le_genus hg) rfl

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
