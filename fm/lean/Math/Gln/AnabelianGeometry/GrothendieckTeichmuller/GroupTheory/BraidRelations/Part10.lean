import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

theorem opP_holds : OpP := by
  intro m f hf P _ _ _ _ _
  have dropL : ∀ a b c d : P, Commute c a → Commute c b → Commute d a → Commute d b →
      ∀ w : F2, ev (a * c) (b * d) w = ev a b w * ev c d w := by
    intro a b c d hca hcb hda hdb w
    have cm : ∀ v u : F2, Commute (ev c d v) (ev a b u) := fun v u =>
      (comm_ev (comm_ev hca hcb u).symm (comm_ev hda hdb u).symm v).symm
    let S : Subgroup F2 :=
      { carrier := {w | ev (a * c) (b * d) w = ev a b w * ev c d w}
        mul_mem' := by
          intro v u hv hu
          simp only [Set.mem_ofPred_eq, map_mul] at *
          rw [hv, hu]
          rw [mul_assoc, mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_assoc, (cm v u).eq]
        one_mem' := by simp
        inv_mem' := by
          intro v hv
          simp only [Set.mem_ofPred_eq, map_inv] at *
          rw [hv, mul_inv_rev, ((cm v v).inv_inv).eq] }
    exact f2_ind S (isClosed_eq (ev _ _).continuous ((ev a b).continuous.mul (ev c d).continuous))
      (by simp [S]) (by simp [S]) w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g a b; exact ev_conj g a b f
  · intro g a; exact zp_conj_eq_conj_zp g a m
  · exact ev_der (Commute.refl 1) hf.der
  · intro a b c d hca hcb hda hdb hcd
    show ev (a * c) (b * d) f = ev a b f
    rw [dropL a b c d hca hcb hda hdb f, ev_der hcd hf.der, mul_one]
  · intro a b h; exact mul_profinitePow_of_commute h m
  · intro a b
    have := congrArg (ev a b) hf.two
    simpa [ph, ev_map] using this
  · intro a b
    have := congrArg (ev a b) hf.three
    simpa [ph, mu, ev_map, map_profinitePow] using this

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
