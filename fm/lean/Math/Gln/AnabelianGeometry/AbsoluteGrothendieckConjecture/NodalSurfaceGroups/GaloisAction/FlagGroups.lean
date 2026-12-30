import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.LocalIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.FlagGroups

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem mem_procyclic_iff_conjNormal_of_padicPow (hH : IsCyclotomicSurfaceExtension p π α β) {e : E} {y y' d : π.ker}
    (H : IsPadicPower₄ p y' (chE π e) (d⁻¹ * MulAut.conjNormal e y * d)) (z : π.ker) :
    z ∈ Cyc y ↔ MulAut.conjNormal (((d⁻¹ : π.ker) : E) * e) z ∈ Cyc y' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have h1 : Cyc (d⁻¹ * MulAut.conjNormal e y * d) = Cyc y' := cyc_eq_of_padicPower_unit (u := padicCyclotomicChar (π e : padicAbsGaloisGroup p)) H
  rw [← h1]
  refine as_cyc_iff _ (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π _) ?_ z
  rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, inv_inv]

theorem mem_procyclic_iff_conj_of_edge_relation (hH : IsCyclotomicSurfaceExtension p π α β) {t y1 y2 : π.ker} (H : t * y2 * t⁻¹ * y1 = 1) (z : π.ker) :
    z ∈ Cyc y2 ↔ t * z * t⁻¹ ∈ Cyc y1 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  rw [eq_inv_of_mul_eq_one_right H, as_cyc_inv]
  refine ⟨conj_mem_cyc_conj_of_mem₂ t, fun hz => ?_⟩
  have := inv_conj_mem_cyc_of_mem_cyc_conj₂ hz
  rwa [show t⁻¹ * (t * z * t⁻¹) * t = z by group] at this

theorem mem_procyclic_iff_conjNormal_across_edge (hH : IsCyclotomicSurfaceExtension p π α β) {a : E} {t t' y1 y2 y1' y2' : π.ker} (H : t * y2 * t⁻¹ * y1 = 1)
    (H' : t' * y2' * t'⁻¹ * y1' = 1) (hc : ∀ d : π.ker, d ∈ Cyc y1 ↔ MulAut.conjNormal a d ∈ Cyc y1')
    (z : π.ker) : z ∈ Cyc y2 ↔ MulAut.conjNormal ((t' : E)⁻¹ * a * t) z ∈ Cyc y2' := by
  rw [mem_procyclic_iff_conj_of_edge_relation hH H, mem_procyclic_iff_conj_of_edge_relation hH H', hc]
  refine iff_of_eq (congrArg (fun u : π.ker => u ∈ Cyc y1') (Subtype.ext ?_))
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem ac_same (hH : IsCyclotomicSurfaceExtension p π α β) {a a' : E} (hae : π a' = π a) {y y' : π.ker} (hy : MaxCyc y')
    (h1 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a d ∈ Cyc y')
    (h2 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a' d ∈ Cyc y') : ∃ c ∈ Cyc y', a' = (c : E) * a := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨c, hc⟩ : ∃ c : π.ker, a' = (c : E) * a :=
    ⟨⟨a' * a⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hae, mul_inv_cancel]⟩, by simp⟩
  refine ⟨c, as_norm hH.2.2.2.1 hH.2.2.2.2.1 hy ?_, hc⟩
  obtain ⟨d, rfl⟩ := (MulAut.conjNormal a : MulAut π.ker).surjective y'
  have := (h2 d).1 ((h1 d).2 (grp_self _))
  rwa [hc, map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂] at this

end
end AbsoluteGrothendieck.NodalSurfaceGroup
