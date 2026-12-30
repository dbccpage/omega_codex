import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodalInstances.LineCoefficientAction

namespace AbsoluteGrothendieck.NodalDataConverse.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

abbrev in_sh {k n : ℕ} (r : ℕ) (vx : GraphFlag k n → Fin (r + 1)) : NodalGraphShape k n where
  r := r
  vx := vx
  gv _ := 0
  nv v := Fintype.card {b : GraphFlag k n // vx b = v}
  ev _ := (Fintype.equivFin _).symm

def in_v1 : GraphFlag 1 1 → Fin (0 + 1) := fun _ => 0
def in_v2 : GraphFlag 1 4 → Fin (1 + 1)
  | Sum.inl (_, s) => if s then 1 else 0
  | Sum.inr j => if j.1 < 2 then 0 else 1

theorem oneVertex_nodalShape_valid : (in_sh 0 in_v1).IsStableConnectedWithLeg := by
  refine ⟨le_rfl, ?_, fun A h0 _ v => ?_⟩
  · change ∀ v : Fin (0 + 1), 3 ≤ 2 * 0 + Fintype.card {b : GraphFlag 1 1 // in_v1 b = v}
    decide
  · rw [Fin.fin_one_eq_zero v]
    exact h0

theorem twoVertex_nodalShape_valid : (in_sh 1 in_v2).IsStableConnectedWithLeg := by
  refine ⟨by decide, ?_, fun A h0 h => ?_⟩
  · change ∀ v : Fin (1 + 1), 3 ≤ 2 * 0 + Fintype.card {b : GraphFlag 1 4 // in_v2 b = v}
    decide
  · exact Fin.forall_fin_two.2 ⟨h0, (h 0).1 h0⟩

variable (p : ℕ) [Fact p.Prime]

theorem in_one (hEx : ProPNodalDatumRealised p) (hV : MarkedGraphOfGroups.GraphVertexProperties p) (hG : CurveSurfaceGroup.CurveGroupExists p) (hp : p ≠ 2)
    (Γ : Subgroup (padicAbsGaloisGroup p)) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {n r g : ℕ} (vx : GraphFlag 1 n → Fin (r + 1))
    (hS : (in_sh r vx).IsStableConnectedWithLeg) (hg : g + r = 1) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (x : Fin n → π.ker),
      Hyp p π α β x ∧ ¬ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x := by
  obtain ⟨ε, hε⟩ := (hG (Qb p) (RatFunc (Qb p)) (AlgebraicClosure (RatFunc (Qb p))) ∅).1
  obtain ⟨δ, hδ, -⟩ := in_dat p Γ 1 n (in_sh r vx) (fun _ => 1) (fun _ _ => 0) (fun _ => rfl)
    fun _ => ⟨continuous_const, fun _ _ => by rw [mul_zero, add_zero]⟩
  obtain ⟨E, i1, i2, i3, i4, i5, i6, π, g', α, β, x, A, -, h1, h2, h3, -⟩ := hEx hp Γ 1 n _ δ ε hΓ hS hδ hε
  have h4 : (∑ _v : Fin (r + 1), 0) + 1 = g' + r := h2.2.2.2.1
  rw [Finset.sum_const_zero] at h4
  obtain rfl : g' = g := by omega
  exact ⟨E, i1, i2, i3, i4, i5, i6, π, α, β, x, h1, fun h =>
    one_ne_zero ((hV hp Γ E π g' n α β x 1 A.gr ε h1 h2 h3 hε).2.2.2.2.2.1 h)⟩

theorem in_node (hEx : ProPNodalDatumRealised p) (hV : MarkedGraphOfGroups.GraphVertexProperties p) (hG : CurveSurfaceGroup.CurveGroupExists p) : NodalInstance p := by
  intro hp Γ g n hΓ h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact in_one p hEx hV hG hp Γ hΓ in_v1 oneVertex_nodalShape_valid rfl
  · exact in_one p hEx hV hG hp Γ hΓ in_v2 twoVertex_nodalShape_valid rfl

end
end AbsoluteGrothendieck.NodalDataConverse.In
