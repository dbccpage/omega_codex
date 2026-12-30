import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.RootsMovedStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.ThirdClause

noncomputable section

namespace PadicSections
namespace G

private theorem finiteDimensional_adjRoots₂ {K : Type} [Field K] (l : ℕ) (hl : 0 < l) :
    FiniteDimensional K (HE.adjRoots (K := K) l 1) := by
  classical
  have hS : {x : HE.Cl K | x ^ (l ^ 1) = 1} =
      ((Polynomial.nthRoots (l ^ 1) (1 : HE.Cl K)).toFinset : Set (HE.Cl K)) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_nthRoots (pow_pos hl 1)]
  haveI : Finite {x : HE.Cl K | x ^ (l ^ 1) = 1} := by rw [hS]; exact Finset.finite_toSet _
  exact IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)

theorem geometric_elements_move_roots : PadicSections.G.GeometricElementsMoveRoots := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR m y hy hF m' hm U hU h1U
  by_contra hno
  push_neg at hno
  obtain ⟨E, hEfin, hEU⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) U).1 (hU.mem_nhds h1U)
  haveI := hEfin
  haveI : FiniteDimensional K (D.Km m') := (hR.2.1.2.2.2.2.2.2.2.1 m').1
  haveI := finiteDimensional_adjRoots₂ (K := K) l hl.pos
  let F : IntermediateField K (HE.Cl K) := E ⊔ (D.Km m' ⊔ HE.adjRoots (K := K) l 1)
  have hUo : IsOpen (F.fixingSubgroup : Set (HE.GK K)) := F.fixingSubgroup_isOpen
  refine hy (fixedRootsImpliesConstant_holds p l Fact.out hl hpl ka K hK y F.fixingSubgroup hUo ?_)
  intro c g hg hgb w hw
  have hfix : ∀ x ∈ F, g x = x := fun x hx ↦ (mem_fixingSubgroup_iff _).1 hg x hx
  have hgU : g ∈ U := hEU ((mem_fixingSubgroup_iff _).2 fun x hx ↦ hfix x
    ((le_sup_left : E ≤ F) hx))
  have hgD : IsGeometricOfLevel p l D m' g := by
    refine ⟨hgb, 1, le_rfl, (mem_fixingSubgroup_iff _).2 fun x hx ↦ hfix x ?_⟩
    exact (le_sup_right : D.Km m' ⊔ HE.adjRoots (K := K) l 1 ≤ F) hx
  exact hno g hgU hgD c w hw

end G
end PadicSections
