import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.InertiaLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

theorem closure_algebraic_over_H_eq_univ (A : GaussFieldArithmeticForm S) : closure {s : CC | isAlgebraicOverSubfield A.H s} = Set.univ := by
  let Om : Subfield CC := (algebraicClosure A.H CC).toSubfield
  have hOm : ∀ s, s ∈ Om ↔ isAlgebraicOverSubfield A.H s := fun s =>
    (mem_algebraicClosure_iff' (F := A.H)).trans isAlgebraicOverSubfield_iff_isIntegral.symm
  have : IsAlgClosed Om := (IsAlgClosure.isAlgClosed A.H : IsAlgClosed (algebraicClosure A.H CC))
  let T := Om.topologicalClosure
  have hTc : IsClosed (T : Set CC) := Subfield.isClosed_topologicalClosure _
  let _ : NontriviallyNormedField T :=
    { (inferInstance : NormedField T) with
      non_trivial := ⟨(p : T)⁻¹, by
        change 1 < ‖(((p : T)⁻¹ : T) : CC)‖
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hc : ((p : T) : CC) = p := by simp
        rw [Subfield.coe_inv, hc, norm_inv, S.norm_p, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace T := hTc.completeSpace_coe
  let _ : Algebra Om T := (Subfield.inclusion Om.le_topologicalClosure).toAlgebra
  have : IsAlgClosed T := IsAlgClosed.of_denseRange (K := Om) (by
    rw [Metric.denseRange_iff]
    intro x e he
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp x.2 e he
    exact ⟨⟨y, hy⟩, hxy⟩)
  have hH : A.H ≤ T := fun a ha => Om.le_topologicalClosure ((hOm a).2 (isAlgebraicOverSubfield_of_mem ha))
  have hC : ∀ c ∈ S.C', c ∈ T := fun c hc => by
    obtain ⟨z, rfl⟩ := (A.memIffMemRangeEmbedding c).1 hc
    refine Metric.mem_closure_iff.2 fun e he => ?_
    obtain ⟨y, hy, hzy⟩ := completedMaxUnramified_dense z e he
    refine ⟨A.io y, (mem_algebraicClosure_iff (F := A.H)).2 (hy.ringHom_of_comp_eq
      ((A.io.comp (completedMaxUnramified p).subtype).codRestrict A.H
        (fun k => re_H0_le A (re_fix_H0 A (mem_fixSet_of_mem_completedMaxUnramified A k.2)))) A.io (RingHom.injective _)
      (by ext; rfl)), by rwa [dist_eq_norm, ← map_sub, A.io_norm]⟩
  have hF : S.FF ≤ T := by
    rw [S.FF_eq, Subfield.closure_le]
    rintro _ (h | rfl)
    · exact FF0_le T hTc hC (fun j => hH (re_H0_le A (re_y_H0 A j))) h
    · exact hH (re_x_H A)
  have h1 : {s : CC | isAlgebraicOverSubfield S.FF s} ⊆ T := fun s hs => by
    have hi := (AbsoluteGrothendieck.GaussPointSenTheory.G.isAlgebraic_subfield_mono hF (isAlgebraicOverSubfield_iff_isIntegral.1 hs).isAlgebraic).isIntegral
    obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one T s
      (IsAlgClosed.degree_eq_one_of_irreducible T (minpoly.irreducible hi))
    rw [← hz]; exact z.2
  rw [← Set.univ_subset_iff, ← S.dense]
  refine (closure_minimal h1 hTc).trans (closure_mono fun s hs => (hOm s).1 hs)

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
