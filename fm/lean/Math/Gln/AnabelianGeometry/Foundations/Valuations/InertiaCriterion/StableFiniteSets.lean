import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.FiniteLevel

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_stable_finset_superset (hA : Algebra.IsAlgebraic E A) (s : Finset A) :
    ∃ t : Finset A, s ⊆ t ∧ ∀ g : GaloisClosureAutGroup E A, ∀ a ∈ t, g a ∈ t := by
  classical
  refine ⟨s.biUnion (fun a => ((minpoly E a).aroots A).toFinset), ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_biUnion]
    refine ⟨a, ha, ?_⟩
    have hi : IsIntegral E a := (hA.isAlgebraic a).isIntegral
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval E a⟩
  · intro g b hb
    rw [Finset.mem_biUnion] at hb ⊢
    obtain ⟨a, ha, hb⟩ := hb
    refine ⟨a, ha, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hb ⊢
    refine ⟨hb.1, ?_⟩
    have := Polynomial.aeval_algHom_apply (g : A →ₐ[E] A) b (minpoly E a)
    rw [show ((g : A →ₐ[E] A) b) = g b from rfl] at this
    rw [this, hb.2, map_zero]

def FinsetFixer (t : Finset A) : Subgroup (GaloisClosureAutGroup E A) where
  carrier := {g | ∀ a ∈ t, g a = a}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh a ha
    show g (h a) = a
    rw [hh a ha, hg a ha]
  inv_mem' := by
    intro g hg a ha
    show g.symm a = a
    conv_lhs => rw [← hg a ha]
    exact g.symm_apply_apply a

theorem finsetFixer_open {t : Finset A} (ht : ∀ g : GaloisClosureAutGroup E A, ∀ a ∈ t, g a ∈ t) :
    IsOpenNormalGalois (FinsetFixer (E := E) t) := by
  refine ⟨⟨?_⟩, t, fun g hg => hg⟩
  intro n hn g a ha
  have hb : g⁻¹ a ∈ t := ht g⁻¹ a ha
  show g (n (g⁻¹ a)) = a
  rw [hn _ hb]
  exact g.apply_symm_apply a

variable (p : ℕ)

theorem exists_inertia_agree_on_finset (hA : Algebra.IsAlgebraic E A) {r : ℕ} (hr : r.Prime) {x : GaloisClosureAutGroup E A}
    (hpr : IsProPrimeElement r x) (hK : KilledByUnramifiedChars p r x) (s : Finset A) :
    ∃ W : ValuationSubring A, ∃ i : GaloisClosureAutGroup E A, IsInertiaElement i W ∧ ∀ a ∈ s, i a = x a := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_stable_finset_superset hA s
  by_cases hx : x ∈ FinsetFixer (E := E) t
  · refine ⟨⊤, 1, (ClosureInertiaSubgroup ⊤).one_mem, fun a ha => ?_⟩
    rw [hx a (hst ha)]; rfl
  · choose n hn using hpr
    have hM : x ^ (r ^ (t.sup n)) ∈ FinsetFixer (E := E) t := fun a ha =>
      isProPrimeElement_up (hn a) _ (Finset.le_sup ha)
    obtain ⟨W, i, hI, hi⟩ := exists_inertia_congr_mod_openNormal p hr (finsetFixer_open ht) hx hM hK
    refine ⟨W, i, hI, fun a ha => ?_⟩
    have h1 : x.symm (i a) = a := hi a (hst ha)
    calc i a = x (x.symm (i a)) := (x.apply_symm_apply _).symm
      _ = x a := by rw [h1]

end G
end PadicSections
