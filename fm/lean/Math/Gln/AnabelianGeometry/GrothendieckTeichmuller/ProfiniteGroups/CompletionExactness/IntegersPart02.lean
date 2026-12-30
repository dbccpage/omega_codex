import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1
open Filter Topology

private theorem inv_zp_mul_zp_mem_openNormalSubgroup {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    (N : OpenNormalSubgroup P) (g h : P) (hh : g⁻¹ * h ∈ N.toSubgroup) (m : ProfiniteInt₃) :
    (zp g m)⁻¹ * zp h m ∈ N.toSubgroup := by
  have hc : Continuous fun m : ProfiniteInt₃ => (zp g m)⁻¹ * zp h m :=
    (Hat.lift (zpowersHom P g)).continuous_toFun.inv.mul
      (Hat.lift (zpowersHom P h)).continuous_toFun
  have hcl : IsClosed (N.toSubgroup : Set P) := N.toOpenSubgroup.isClosed
  refine Hat.dense.induction_on (p := fun m => (zp g m)⁻¹ * zp h m ∈ N.toSubgroup) m
    (hcl.preimage hc) ?_
  intro n
  simp only [zp, Hat.lift_of, zpowersHom_apply]
  rw [← QuotientGroup.eq] at hh ⊢
  rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, hh]

theorem powersJointlyContinuous_holds : PowersJointlyContinuous := by
  intro P _ _ _
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨g, m⟩ hx
  have hV : IsOpen ((fun y => zp g m * y) ⁻¹' U) := hU.preimage (by fun_prop)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV
    (by simpa using hx)
  have ho : IsOpen (N.toSubgroup : Set P) := N.toOpenSubgroup.isOpen
  have c1 : Continuous fun x : P × ProfiniteInt₃ => g⁻¹ * x.1 := by fun_prop
  have c2 : Continuous fun x : P × ProfiniteInt₃ => (zp g m)⁻¹ * zp g x.2 :=
    continuous_const.mul ((Hat.lift (zpowersHom P g)).continuous_toFun.comp continuous_snd)
  have h1 := (ho.preimage c1).mem_nhds (x := (g, m)) (by simp)
  have h2 := (ho.preimage c2).mem_nhds (x := (g, m)) (by simp)
  filter_upwards [h1, h2] with x a b
  have := hN (N.toSubgroup.mul_mem b (inv_zp_mul_zp_mem_openNormalSubgroup N g x.1 a x.2))
  simpa [mul_assoc] using this

end P1
end PadicSections.GrothendieckTeichmullerTheory
