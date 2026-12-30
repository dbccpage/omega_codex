import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.Conjugation

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [TotallyDisconnectedSpace E]

theorem conj_cusp_eq_of_normalizes (hp : p ≠ 2) (π : E →* Γ) [CompactSpace π.ker] {g n : ℕ} {α β : Fin g → π.ker}
    {x : Fin n → π.ker} (hP : ProP p π.ker) (hMS : MarkSys p α β x) (c : Fin n) (e : E)
    (w t1 : π.ker) (ht1 : e * (x c : E) * e⁻¹ = ((t1 * w * t1⁻¹ : π.ker) : E)) (hw : w ∈ Cyc (x c))
    (y : π.ker) (hy1 : y ≠ 1) (hy : y ∈ Cyc (x c)) (hn : ∃ y' ∈ Cyc y, (y' : E) = e * y * e⁻¹) :
    e * (x c : E) * e⁻¹ = w := by
  obtain ⟨y', hy', hye⟩ := hn
  let φ : π.ker →* π.ker := (MulAut.conjNormal e : MulAut π.ker).toMonoidHom
  have hφc : Continuous φ := InertiaExtension.continuous_conjNormal_ker p π e
  have hd : φ y = y' := Subtype.ext (by
    show ((MulAut.conjNormal e y : π.ker) : E) = y'
    rw [MulAut.conjNormal_apply, hye])
  have hxz : φ (x c) = t1 * w * t1⁻¹ := Subtype.ext (by
    show ((MulAut.conjNormal e (x c) : π.ker) : E) = _
    rw [MulAut.conjNormal_apply, ht1])
  have hd1 : y' ≠ 1 := by
    intro h1
    apply hy1
    have h2 : (MulAut.conjNormal e : MulAut π.ker) y = 1 := by
      rw [← h1]; exact hd
    simpa using h2
  have h1 : y' ∈ Cyc (1 * x c * 1⁻¹) := by
    simpa using AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_le_of_mem hy hy'
  have h2 : y' ∈ Cyc (t1 * x c * t1⁻¹) := by
    have h3 : y' ∈ Cyc (t1 * w * t1⁻¹) := by
      rw [← hd, ← hxz]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem φ hφc hy
    have h4 := (AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc t1 w y').1 h3
    exact (AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc t1 (x c) y').2 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_le_of_mem hw h4)
  obtain ⟨-, ht⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hMS c c 1 t1 y' hd1 h1 h2
  have ht' : t1 ∈ Cyc (x c) := by simpa using ht
  have hc : t1 * w = w * t1 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_comm ht' hw
  rw [ht1, hc, mul_inv_cancel_right]
end

end
end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
