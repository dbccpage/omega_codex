import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SpanOfConstants
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Automorphisms
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Trace
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Galois

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

theorem conormSectionsSpanned_holds : ConormSectionsSpanned := by
  intro ka K ka' K' _ _ _ _ _ _ _ _ _ m bl hK hC hm D D' hD
  have hF := constantExtension_card_places_above_eq_gcd ka K ka' K' m bl hK hC hm
  obtain ⟨hfr, hfd, hdeg⟩ := constantExtension_finrank_eq ka K ka' K' m bl hK hC hm
  haveI := hfd
  haveI := constantExtension_isGalois ka K ka' K' m bl hK hC hm
  obtain ⟨hcard, -, hc, hcl, hbl⟩ := hC
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  haveI : FiniteDimensional ka ka' := Module.Finite.of_finite
  let α := Module.finBasis ka ka'
  have hι : ∀ (r : ka) (z : ka'), algebraMap ka' K' (r • z) = (algebraMap ka K r) • algebraMap ka' K' z := by
    intro r z
    rw [Algebra.smul_def r z, map_mul, ← hc, Algebra.smul_def (algebraMap ka K r)]
  let w0 : Fin (Module.finrank ka ka') → K' := fun j => algebraMap ka' K' (α j)
  have hexp : ∀ z : ka', algebraMap ka' K' z = ∑ j, (algebraMap ka K (α.repr z j)) • w0 j := by
    intro z
    conv_lhs => rw [← α.sum_repr z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hι _ _
  have hspan : ⊤ ≤ Submodule.span K (Set.range w0) := by
    rw [← span_range_constants_eq_top (ka := ka) hcl, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    rw [hexp z]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hw : LinearIndependent K w0 :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by rw [Fintype.card_fin, hfr, hdeg])
  let w := Module.Basis.mk hw hspan
  have hww : ∀ j, w j = algebraMap ka' K' (α j) := fun j => Module.Basis.mk_apply hw hspan j
  have hnd := traceForm_nondegenerate ka ka'
  let β := (Algebra.traceForm ka ka').dualBasis hnd α
  have hne : ∀ x, ∃ y, bl y = x := fun x => by
    have h0 : 0 < {y | bl y = x}.ncard := by rw [(hF x).1]; exact Nat.gcd_pos_of_pos_left _ (by omega)
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero h0.ne'
    exact ⟨y, hy⟩
  have hu : ∀ y t, IsUnif (bl y) t → IsUnif y (algebraMap K K' t) := fun y t ht =>
    ((hF (bl y)).2 y rfl).2 t ht
  unfold LSp
  rw [Submodule.span_le]
  intro f hf
  have hfL : f ∈ LSp D' := mem_riemannRochSpace_iff_inL₃.2 hf
  have hcoef : ∀ i, w.repr f i ∈ LSp D := by
    intro i
    have htr : Algebra.trace K K' (algebraMap ka' K' (β i) * f) = w.repr f i := by
      conv_lhs => rw [← w.sum_repr f]
      rw [Finset.mul_sum, map_sum]
      have : ∀ j, Algebra.trace K K' (algebraMap ka' K' (β i) * (w.repr f j • w j)) =
          w.repr f j * algebraMap ka K (if j = i then 1 else 0) := by
        intro j
        rw [mul_smul_comm, map_smul, hww j, ← map_mul, trace_algebraMap_const_eq_algebraMap_trace hc α w hww, smul_eq_mul]
        congr 2
        have := (Algebra.traceForm ka ka').apply_dualBasis_left hnd α i j
        rw [Algebra.traceForm_apply] at this
        exact this
      rw [Finset.sum_congr rfl fun j _ => this j]
      simp
    rw [← htr]
    apply mem_riemannRochSpace_iff_inL₃.2
    apply inRiemannRoch_of_inRiemannRoch_conorm ka bl hbl hne hu D D' hD
    rw [trace_eq_sum_automorphisms]
    apply mem_riemannRochSpace_iff_inL₃.1
    apply Submodule.sum_mem
    intro σ _
    apply mem_riemannRochSpace_iff_inL₃.2
    apply inRiemannRoch_conorm_algEquiv_apply ka bl hbl D D' hD σ
    apply mem_riemannRochSpace_iff_inL₃.1
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hfL
  rw [← w.sum_repr f]
  apply Submodule.sum_mem
  intro j _
  have : w.repr f j • w j = α j • algebraMap K K' (w.repr f j) := by
    rw [hww j, Algebra.smul_def, Algebra.smul_def, mul_comm]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hcoef j, rfl⟩)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
