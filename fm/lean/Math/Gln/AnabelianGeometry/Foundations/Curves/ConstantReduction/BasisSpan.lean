import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.BasisIndependent

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F]

theorem algebraMap_aeval_eq_aeval_map_constants
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (x : L) (r : k[X]) :
    algebraMap L F (aeval x r) = aeval (algebraMap L F x) (r.map (algebraMap k Om)) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext c; simp [hc]

theorem algebraMap_mem_adjoin_simple_of_mem
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (x : L) (a : L) (ha : a ∈ k⟮x⟯) : algebraMap L F a ∈ Om⟮algebraMap L F x⟯ := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  rw [map_div₀, algebraMap_aeval_eq_aeval_map_constants hc, algebraMap_aeval_eq_aeval_map_constants hc]
  refine div_mem ?_ ?_ <;>
    exact algebra_adjoin_le_adjoin Om _ (aeval_mem_adjoin_singleton Om _)

def RationalFieldBaseChangeMap
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (x : L) : k⟮x⟯ →+* Om⟮algebraMap L F x⟯ :=
  ((algebraMap L F).comp (k⟮x⟯.val : k⟮x⟯ →+* L)).codRestrict
    (Om⟮algebraMap L F x⟯.toSubfield) (fun a => algebraMap_mem_adjoin_simple_of_mem hc x a a.2)

theorem top_le_span_algebraMap_basis
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤)
    {x : L} (halg : Algebra.IsAlgebraic k⟮x⟯ L) {ι : Type} [Fintype ι]
    (e : Module.Basis ι k⟮x⟯ L) :
    ⊤ ≤ Submodule.span Om⟮algebraMap L F x⟯ (Set.range (fun i => algebraMap L F (e i))) := by
  classical
  set K := Om⟮algebraMap L F x⟯
  set ψ := RationalFieldBaseChangeMap hc x
  have hψ : ∀ a, (ψ a : F) = algebraMap L F a := fun _ => rfl
  have hLs : ∀ a : L, algebraMap L F a ∈
      Submodule.span K (Set.range (fun i => algebraMap L F (e i))) := by
    intro a
    rw [← e.sum_repr a, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have : algebraMap L F (e.repr a i • e i) = ψ (e.repr a i) • algebraMap L F (e i) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have halgF : ∀ y ∈ Set.range (algebraMap L F), IsAlgebraic K y := by
    rintro _ ⟨a, rfl⟩
    exact (halg.isAlgebraic a).ringHom_of_comp_eq ψ (algebraMap L F) ψ.injective (by ext; rfl)
  have htopK : IntermediateField.adjoin K (Set.range (algebraMap L F)) = ⊤ := by
    apply eq_top_iff.2
    intro f _
    have hf : f ∈ IntermediateField.adjoin Om (Set.range (algebraMap L F)) := by
      rw [htop]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin Om (Set.range (algebraMap L F)) ≤
        (IntermediateField.adjoin K (Set.range (algebraMap L F))).restrictScalars Om :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin K _)
    exact hle hf
  intro f _
  have h1 : f ∈ (IntermediateField.adjoin K (Set.range (algebraMap L F))).toSubalgebra := by
    rw [htopK]; trivial
  rw [adjoin_toSubalgebra_of_isAlgebraic halgF] at h1
  have h2 : f ∈ Subalgebra.toSubmodule (Algebra.adjoin K (Set.range (algebraMap L F))) := h1
  rw [Algebra.adjoin_eq_span] at h2
  refine Submodule.span_le.2 ?_ h2
  intro y hy
  have hcl : Submonoid.closure (Set.range (algebraMap L F)) ≤
      MonoidHom.mrange ((algebraMap L F : L →+* F) : L →* F) :=
    Submonoid.closure_le.2 (fun y ⟨a, ha⟩ => ⟨a, ha⟩)
  obtain ⟨a, rfl⟩ := hcl hy
  exact hLs a

end G
end PadicSections
