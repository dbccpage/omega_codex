import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.BottPeriodicity
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.PeriodicTheory
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.LerayHirsch
set_option linter.unusedSectionVars false
namespace ArtinAllFields.ComplexKTheory
open Function Set CategoryTheory Topology KTheoryExactness

theorem KTheoryExactness.bott' (X : CompHaus.{0}) : Bijective (bottMap (hopf (Fin 2) - 1) X) := by
  have := bott X
  rwa [← map_one (pull (.snd : C(X × ComplexProjectiveSpace (Fin 2), _))), ← map_sub] at this

theorem nonempty_cohomology : Nonempty Cohomology := cohomology _ bott'

theorem IsGlue.of_isPushout {A B C D : TopCat.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} (s : IsPushout f g u v)
    (hf : Function.Injective f) : IsGlue f.hom g.hom u.hom v.hom := by
  have t := s.map (forget TopCat)
  refine ⟨ConcreteCategory.congr_hom s.w, hf, Limits.Types.pushoutCocone_inr_injective_of_isColimit t.isColimit hf,
    Limits.Types.eq_or_eq_of_isPushout t, fun b c h => ?_, fun x hx y _ h => ?_⟩
  · exact ((Limits.Types.pushoutCocone_inl_eq_inr_iff_of_isColimit t.isColimit hf b c).1 h).imp fun _ => And.left
  · obtain ⟨d, hd, -⟩ := t.exists_desc (W := Prop) (TypeCat.ofHom fun b => x = b) (TypeCat.ofHom fun _ => False)
      (ConcreteCategory.hom_ext _ _ fun a => eq_false fun k => hx ⟨a, Eq.symm k⟩)
    have k (b : B) : d (u.hom b) = (x = b) := ConcreteCategory.congr_hom hd b
    exact (((k x).symm.trans (congrArg d h)).trans (k y)).mp rfl

section
variable {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
  [CompactSpace A] [CompactSpace B] [CompactSpace C] [CompactSpace D] [T2Space A] [T2Space B] [T2Space C] [T2Space D]
  {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)}

theorem IsGlue.exists_pull (s : IsGlue f g u v) (y : K B) (z : K C) (h : pull f y = pull g z) :
    ∃ w, pull u w = y ∧ pull v w = z := (milnor_of_glue s).k_ex y z h

theorem IsGlue.eq_zero (s : IsGlue f g u v)
    (h : ∀ x : K (A × Circle), ∃ y z a, pull (f.prodMap (.id _)) y + pull (g.prodMap (.id _)) z + pull .fst a = x)
    (w : K D) (hu : pull u w = 0) (hv : pull v w = 0) : w = 0 := by
  obtain ⟨w, rfl⟩ := (fg_bij D).2 w
  obtain ⟨x, rfl⟩ := (RelativeKTheory.exact₁ s w).1 ⟨(fg_bij B).1 (by rw [fg_map, hu, map_zero]), (fg_bij C).1 (by rw [fg_map, hv, map_zero])⟩
  obtain ⟨y, z, a, k⟩ := h (circleSuspensionHom A x)
  obtain ⟨y', hy⟩ := exists_sus_eq_of_pull_slice_eq_zero (y - pull .fst (pull (slice B 1) y)) (by rw [map_sub, pull_cancel _ _ fun _ => rfl, sub_self])
  obtain ⟨z', hz⟩ := exists_sus_eq_of_pull_slice_eq_zero (z - pull .fst (pull (slice C 1) z)) (by rw [map_sub, pull_cancel _ _ fun _ => rfl, sub_self])
  rw [(RelativeKTheory.exact₃ s x).2 ⟨y', z', sus_injective A ?_⟩, map_zero]
  have : pull (f.prodMap (.id Circle)) (pull .fst (pull (slice B 1) y)) + pull (g.prodMap (.id _)) (pull .fst (pull (slice C 1) z)) +
      pull .fst a = pull .fst (pull (slice A 1) (circleSuspensionHom A x)) := by
    simp only [← k, map_add, pull_pull]; rfl
  rw [pull_slice_sus_eq_zero, map_zero] at this
  rw [map_add, suspension_out, suspension_out, hy, hz, map_sub, map_sub]
  linear_combination k - this

theorem IsGlue.eq_zero_of_retraction (s : IsGlue f g u v) (r : C(B, A)) (hr : ∀ a, r (f a) = a)
    (w : K D) (hu : pull u w = 0) (hv : pull v w = 0) : w = 0 :=
  (milnor_of_glue s).k_inj (.of_split (co r) fun φ => ContinuousMap.ext fun a => congrArg φ (hr a)) w hu hv

theorem IsGlue.exists_add (s : IsGlue f g u v) (h : NoOdd D) (x : K A) : ∃ y z, pull f y + pull g z = x := by
  obtain ⟨x, rfl⟩ := (fg_bij A).2 x
  obtain ⟨y, z, rfl⟩ : ∃ (y : RelativeKTheory.Abs B) (z : RelativeKTheory.Abs C), RelativeKTheory.out f y + RelativeKTheory.out g z = x :=
    ((nonempty_link _ bott').some.exact₃ (A := .of A) (B := .of B) (C := .of C) (D := .of D) s x).1 (loop_eq_zero h _)
  exact ⟨fg y, fg z, by rw [map_add, fg_map, fg_map]⟩
end

theorem leray_hirsch {P X ι : Type} [Fintype ι] [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (π : C(P, X)) (e : ι → K P)
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y, X)), (∀ y, f y ∈ U) →
      IsFreeOn (Fib.fst f π) fun i => pull (Fib.snd f π) (e i)) : IsFreeOn π e := leray π e h

end ArtinAllFields.ComplexKTheory
