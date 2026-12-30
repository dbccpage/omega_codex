import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.BasisSpan
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem constantExtension_isFunField_finrank_eq {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F] [IsAlgClosed Om]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤)
    (hk : PadicSections.B.IsFunField k L) :
    ∃ x : L, Transcendental k x ∧ PadicSections.B.IsFunField Om F ∧
      0 < Module.finrank Om⟮algebraMap L F x⟯ F ∧
      Module.finrank Om⟮algebraMap L F x⟯ F = Module.finrank k⟮x⟯ L := by
  classical
  obtain ⟨⟨S, hS⟩, ⟨x, hx, halg⟩, -⟩ := hk
  have hfd : FiniteDimensional k⟮x⟯ L := by
    have hS' : IntermediateField.adjoin k⟮x⟯ (S : Set L) = ⊤ := by
      apply eq_top_iff.2
      intro a _
      have ha : a ∈ IntermediateField.adjoin k (S : Set L) := by rw [hS]; trivial
      have hle : IntermediateField.adjoin k (S : Set L) ≤
          (IntermediateField.adjoin k⟮x⟯ (S : Set L)).restrictScalars k :=
        IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin k⟮x⟯ _)
      exact hle ha
    have h1 : FiniteDimensional k⟮x⟯ (IntermediateField.adjoin k⟮x⟯ (S : Set L)) :=
      IntermediateField.finiteDimensional_adjoin
        (fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral)
    rw [hS'] at h1
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  set e := Module.finBasis k⟮x⟯ L
  set K := Om⟮algebraMap L F x⟯
  let eF : Module.Basis (Fin (Module.finrank k⟮x⟯ L)) K F :=
    Module.Basis.mk (linearIndependent_basis_over_constantExtension hli hx e) (top_le_span_algebraMap_basis hc htop halg e)
  have hrk : Module.finrank K F = Module.finrank k⟮x⟯ L := by
    rw [Module.finrank_eq_card_basis eF, Fintype.card_fin]
  haveI : FiniteDimensional K F := Module.Finite.of_basis eF
  refine ⟨x, hx, ⟨?_, ⟨algebraMap L F x, ?_, Algebra.IsAlgebraic.of_finite K F⟩, ?_⟩, ?_, hrk⟩
  · refine ⟨insert (algebraMap L F x) (Finset.univ.image (fun i => algebraMap L F (e i))), ?_⟩
    apply eq_top_iff.2
    intro f hf0
    clear hf0
    set T := IntermediateField.adjoin Om ((insert (algebraMap L F x)
      (Finset.univ.image (fun i => algebraMap L F (e i))) : Finset F) : Set F)
    have hKT : K ≤ T := IntermediateField.adjoin.mono _ _ _ (by
      intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; simp)
    have hf : f ∈ Submodule.span K (Set.range (fun i => algebraMap L F (e i))) :=
      top_le_span_algebraMap_basis hc htop halg e trivial
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact IntermediateField.subset_adjoin _ _ (by simp)
    | zero => exact T.zero_mem
    | add a b _ _ ha hb => exact T.add_mem ha hb
    | smul r a _ ha => rw [Algebra.smul_def]; exact T.mul_mem (hKT r.2) ha
  · rw [transcendental_iff_injective, injective_iff_map_eq_zero]
    intro p hp
    have hli2 := linearIndependent_iff'.1 (hli _ _ (linearIndependent_pow_of_transcendental₆ hx))
    ext n
    rw [coeff_zero]
    rw [aeval_eq_sum_range] at hp
    have hp' : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • algebraMap L F (x ^ i) = 0 := by
      rw [← hp]; simp [map_pow]
    by_cases hn : n < p.natDegree + 1
    · exact hli2 _ _ hp' n (Finset.mem_range.2 hn)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro a ha
    haveI := IntermediateField.adjoin.finiteDimensional ha.isIntegral
    haveI : Algebra.IsAlgebraic Om Om⟮a⟯ := Algebra.IsAlgebraic.of_finite _ _
    have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic Om⟮a⟯
    have ha' : a ∈ Om⟮a⟯ := IntermediateField.mem_adjoin_simple_self Om a
    rw [hbot] at ha'
    exact IntermediateField.mem_bot.1 ha'
  · rw [hrk]; exact Module.finrank_pos

end G
end PadicSections
