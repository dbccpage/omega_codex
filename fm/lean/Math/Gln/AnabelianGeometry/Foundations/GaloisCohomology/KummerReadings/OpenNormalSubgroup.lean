import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.Equivariance
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.DegreeResidues

noncomputable section

namespace PadicSections
namespace G

theorem exists_open_normal_conjChar_eq_zero_dvd_index {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (deg : G → ProfiniteInteger) (hd : IsProfiniteDegree deg) (hon : ∀ a : ProfiniteInteger, ∃ g, deg g = a)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (r : ℕ) (hr : r.Prime) (be : G → ZMod r)
    (hbe : IsOpenKernelCharOn r N be) :
    ∃ M : Subgroup G, IsOpenNormalSubgroup M ∧ M ≤ N ∧ (∀ x ∈ M, conjCharFunction N r be x = 0) ∧ r ∣ M.index := by
  classical
  have hadd := hbe.1
  have hb1 : be 1 = 0 := by
    have := hadd 1 N.one_mem 1 N.one_mem
    simpa using this
  let Mq : Subgroup G :=
    { carrier := {x | x ∈ N ∧ conjCharFunction N r be x = 0}
      mul_mem' := fun {a c} ha hc => ⟨N.mul_mem ha.1 hc.1, by
        rw [conjCharFunction_mul N r be hadd _ _ ha.1 hc.1, ha.2, hc.2, add_zero]⟩
      one_mem' := ⟨N.one_mem, by
        apply ZModValuedFunctions.ext'; intro ga; rw [conjCharFunction_ev]; simp [hb1]⟩
      inv_mem' := fun {a} ha => ⟨N.inv_mem ha.1, by
        have := conjCharFunction_mul N r be hadd _ _ (N.inv_mem ha.1) ha.1
        rw [inv_mul_cancel, ha.2, add_zero] at this
        rw [← this]
        apply ZModValuedFunctions.ext'; intro ga; rw [conjCharFunction_ev]; simp [hb1]⟩ }
  have hMqn : Mq.Normal := ⟨fun x hx c => ⟨‹N.Normal›.conj_mem x hx.1 c, by
    rw [conjCharFunction_conj N r be hadd x hx.1 c, hx.2, smul_zero]⟩⟩
  have hMqo : IsOpen (Mq : Set G) := by
    have hS : (Mq : Set G) = (N : Set G) ∩ ⋂ ga : G ⧸ N,
        (fun x => ga.out * x * ga.out⁻¹) ⁻¹' {z | z ∈ N ∧ be z = 0} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, hq⟩
        refine ⟨hx, fun ga => ⟨‹N.Normal›.conj_mem x hx _, ?_⟩⟩
        have := congrArg (fun f => ZModValuedFunctions.ev f ga) hq
        simpa [conjCharFunction_ev] using this
      · rintro ⟨hx, h⟩
        exact ⟨hx, ZModValuedFunctions.ext' fun ga => by rw [conjCharFunction_ev]; exact (h ga).2⟩
    rw [hS]
    have hNo : IsOpen (N : Set G) := by
      have h2 := hbe.2
      apply Subgroup.isOpen_mono (H₁ := Subgroup.closure {x | x ∈ N ∧ be x = 0})
      · exact (Subgroup.closure_le N).2 fun x hx => hx.1
      · apply Subgroup.isOpen_of_mem_nhds
        apply Filter.mem_of_superset (h2.mem_nhds ⟨N.one_mem, hb1⟩)
        exact Subgroup.subset_closure
    refine hNo.inter (isOpen_iInter_of_finite fun ga => ?_)
    exact hbe.2.preimage (by fun_prop)
  let rP : ℕ+ := ⟨r, hr.pos⟩
  let Kr := (degreeResidueHom deg hd rP).ker
  have hKro : IsOpen (Kr : Set G) := degreeResidueHom_open deg hd _
  refine ⟨Mq ⊓ Kr, ⟨hMqo.inter hKro, inferInstance⟩, fun x hx => hx.1.1, fun x hx => hx.1.2, ?_⟩
  have hidx : Kr.index = r := by
    rw [Subgroup.index_ker]
    have hs : Function.Surjective (degreeResidueHom deg hd rP) := by
      intro c
      obtain ⟨g, hg⟩ := hon (ProfiniteInteger.ofNat (Multiplicative.toAdd c).val)
      refine ⟨g, ?_⟩
      apply Multiplicative.toAdd.injective
      show (deg g).1 rP = Multiplicative.toAdd c
      rw [hg]
      show ((Multiplicative.toAdd c).val : ZMod r) = Multiplicative.toAdd c
      exact ZMod.natCast_zmod_val _
    rw [(MonoidHom.range_eq_top).2 hs, Subgroup.card_top]
    show Nat.card (ZMod r) = r
    rw [Nat.card_zmod]
  rw [← hidx]
  exact Subgroup.index_dvd_of_le inf_le_right

end G
end PadicSections
