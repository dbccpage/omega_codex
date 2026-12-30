import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.StabilizerSubgroupNormal
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem closure_stabilizerUnionOver_eq_normalClosure (hB : twBase k L A l) {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∉ S)
    (W : towerPlace k L A l (insert x S)) (hW : W.1.comap (algebraMap L _) = x.1) :
    Subgroup.closure (stabilizerUnionOver (A := A) (l := l) (insert x S) (insert x S \ S)) =
      Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S))) := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).2 ?_
    intro u hu
    simp only [stabilizerUnionOver, Set.mem_iUnion] at hu
    obtain ⟨W', ⟨V, ⟨hVi, hVS⟩, hW'V⟩, hu⟩ := hu
    have hVx : V = x := by
      rcases Set.mem_insert_iff.1 hVi with h | h
      · exact h
      · exact absurd h hVS
    subst hVx
    obtain ⟨h, hh⟩ := towerTransitiveOnPlaces_holds k L A l (insert V S) hB W W' (by rw [hW, hW'V])
    have hc : h⁻¹ * u * h ∈ twStab W := by
      intro b
      change h.symm (u (h b)) ∈ W.1 ↔ b ∈ W.1
      have e1 := (hh (u (h b))).symm
      have e2 : u (h b) ∈ W'.1 ↔ h b ∈ W'.1 := hu (h b)
      have e3 := hh (h b)
      rw [AlgEquiv.symm_apply_apply] at e3
      exact (e1.trans e2).trans e3
    have hn : (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert V S)))).Normal :=
      Subgroup.normalClosure_normal
    have := hn.conj_mem _ (Subgroup.subset_normalClosure hc) h
    simpa [mul_assoc] using this
  · have := closure_stabilizerUnionOver_normal (A := A) (l := l) (insert x S) (insert x S \ S)
    refine Subgroup.normalClosure_le_normal ?_
    intro u hu
    refine Subgroup.subset_closure ?_
    simp only [stabilizerUnionOver, Set.mem_iUnion]
    exact ⟨W, ⟨x, ⟨Set.mem_insert x S, hx⟩, hW⟩, hu⟩

end G
end PadicSections

end
