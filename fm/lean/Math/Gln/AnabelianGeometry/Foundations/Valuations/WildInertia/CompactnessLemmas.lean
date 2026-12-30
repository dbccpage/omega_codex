import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Statements

namespace PadicSections
namespace G

section
variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem fixesValuationSubring_iff_forall_apply_mem (u : GaloisClosureAutGroup E A) (W : ValuationSubring A) :
    FixesValuationSubring u W ↔ ∀ a : A, (u a ∈ W ↔ a ∈ W) := by
  unfold FixesValuationSubring ValuationSubringImage
  constructor
  · intro h a
    have := congrArg (fun V : ValuationSubring A => u a ∈ V) h
    simp only [ValuationSubring.mem_comap] at this
    change (u.symm (u a) ∈ W) = (u a ∈ W) at this
    rw [u.symm_apply_apply] at this
    rw [this]
  · intro h
    ext b
    simp only [ValuationSubring.mem_comap]
    change u.symm b ∈ W ↔ b ∈ W
    have := h (u.symm b)
    rw [u.apply_symm_apply] at this
    exact this.symm

theorem closureAut_apply_mem_rootSet_minpoly (hal : Algebra.IsAlgebraic E A) (u : GaloisClosureAutGroup E A) (a : A) :
    u a ∈ (minpoly E a).rootSet A := by
  have hi : IsIntegral E a := (hal.isAlgebraic a).isIntegral
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hi, ?_⟩
  have := Polynomial.aeval_algHom_apply (u.toAlgHom) a (minpoly E a)
  simp only [AlgEquiv.coe_toAlgHom] at this
  rw [this, minpoly.aeval, map_zero]

end

theorem isClosed_setOf_of_depends_on_finset {A : Type} [TopologicalSpace A] [DiscreteTopology A] (s : Finset A)
    (P : (A → A) → Prop) (hP : ∀ f g : A → A, (∀ x ∈ s, f x = g x) → P g → P f) :
    IsClosed {f : A → A | P f} := by
  let r : (A → A) → (s → A) := fun f x => f x
  have hr : Continuous r := continuous_pi (fun x => continuous_apply _)
  have e : {f : A → A | P f} = r ⁻¹' (r '' {f | P f}) := by
    ext f
    constructor
    · intro hf; exact ⟨f, hf, rfl⟩
    · rintro ⟨g, hg, hgf⟩
      exact hP f g (fun x hx => (congrFun hgf ⟨x, hx⟩).symm) hg
  rw [e]
  exact (isClosed_discrete _).preimage hr

end G
end PadicSections
