import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.FamilyMorphisms.Core

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.MarkedExtensionEquivalence
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ IsContinuousIsoOver)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : ℕ} {S : NodalGraphShape k 0} {Γ : Subgroup (padicAbsGaloisGroup p)} {δ : GaloisNodalDatum p Γ S} {ε : ℕ → Qb p}

theorem exists_flag_at_vertex₆ (hS : IsStableConnectedLegless S) (v : Fin (S.r + 1)) : ∃ b : GraphFlag k 0, S.vx b = v := by
  by_contra hc
  have h : ∀ b : GraphFlag k 0, S.vx b ≠ v := fun b hb => hc ⟨b, hb⟩
  by_cases h0 : v = 0
  · have h1 := hS.2.2 {w : Fin (S.r + 1) | w = v} h0.symm
      (fun e => ⟨fun a => absurd a (h _), fun a => absurd a (h _)⟩) (S.vt ⟨0, hS.1⟩)
    exact h _ h1
  · exact hS.2.2 {w : Fin (S.r + 1) | w ≠ v} (fun a => h0 a.symm) (fun e => ⟨fun _ => h _, fun _ => h _⟩) v rfl

theorem one_le_valence_of_stable_legless (hS : IsStableConnectedLegless S) (v : Fin (S.r + 1)) : 1 ≤ S.nv v := by
  obtain ⟨b, hb⟩ := exists_flag_at_vertex₆ hS v
  exact Nat.pos_of_ne_zero fun h => (h ▸ (S.ev v).symm ⟨b, hb⟩ : Fin 0).elim0

theorem core_fixes_vertex (hS : IsStableConnectedLegless S) {γ : Γ} (hγ : γ ∈ δ.core) (v : Fin (S.r + 1)) : (δ.act γ).σ v = v := by
  obtain ⟨b, rfl⟩ := exists_flag_at_vertex₆ hS v
  rw [← (δ.act γ).hvx, mem_datum_core_iff.1 hγ]; rfl

theorem core_vertexPerm_eq_refl (hS : IsStableConnectedLegless S) {γ : Γ} (hγ : γ ∈ δ.core) : (δ.act γ).σ = Equiv.refl _ :=
  Equiv.ext (core_fixes_vertex hS hγ)

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
