import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_span_boundedOff_iff {C : Set (HPlace k F)} {G : HDiv k F} {f : F} :
    f ∈ Submodule.span k {f | GrdInOff C G f} ↔ GrdInOff C G f := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun x _ => GrdInOff C G x) (fun x hx => hx) ?_ ?_ ?_ hf
    · intro V t _ _; simp
    · intro x y _ _ hx hy V t hV ht
      exact (V.1.valuation.map_add _ _).trans (max_le (hx V t hV ht) (hy V t hV ht))
    · intro c x _ hx V t hV ht
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans
        (hx V t hV ht)
  · intro h; exact Submodule.subset_span h

theorem mem_span_boundedOn_iff {C : Set (HPlace k F)} {G : HDiv k F} {f : F} :
    f ∈ Submodule.span k {f | GrdInOn C G f} ↔ GrdInOn C G f := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun x _ => GrdInOn C G x) (fun x hx => hx) ?_ ?_ ?_ hf
    · intro V t _ _; simp
    · intro x y _ _ hx hy V t hV ht
      exact (V.1.valuation.map_add _ _).trans (max_le (hx V t hV ht) (hy V t hV ht))
    · intro c x _ hx V t hV ht
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans
        (hx V t hV ht)
  · intro h; exact Submodule.subset_span h

private theorem valuation_unif_zpow_le_of_le₂ {V : HPlace k F} {t : F} (ht : IsUnif V t) {a b : ℤ} (h : a ≤ b) :
    V.1.valuation t ^ b ≤ V.1.valuation t ^ a :=
  zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le h

variable {C : Set (HPlace k F)} {D X Y : HDiv k F}

theorem LSp_left_le_inf_riemannRochAddLocalSubmodule (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : ∀ V, V ∉ C → X V = 0) :
    LSp (-D + X) ≤ LSp (-D + X + Y) ⊓ riemannRochAddLocalSubmodule k C (-D) := by
  intro f hf
  have hf' := mem_LSp_iff_inL.1 hf
  refine ⟨mem_LSp_iff_inL.2 (inL_mono_divisor (by
    intro V; simp only [Finsupp.add_apply]; have := hY0 V; simp at this; omega) hf'), ?_⟩
  refine Submodule.mem_sup_left (mem_span_boundedOff_iff.2 fun V t hV ht => ?_)
  refine (hf' V t ht).trans (le_of_eq ?_)
  simp [hX V hV]

theorem LSp_right_le_inf_riemannRochAddLocalSubmodule (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hY : ∀ V, V ∈ C → Y V = 0) :
    LSp (-D + Y) ≤ LSp (-D + X + Y) ⊓ riemannRochAddLocalSubmodule k C (-D) := by
  intro f hf
  have hf' := mem_LSp_iff_inL.1 hf
  refine ⟨mem_LSp_iff_inL.2 (inL_mono_divisor (by
    intro V; simp only [Finsupp.add_apply]; have := hX0 V; simp at this; omega) hf'), ?_⟩
  refine Submodule.mem_sup_right (mem_span_boundedOn_iff.2 fun V t hV ht => ?_)
  refine (hf' V t ht).trans (le_of_eq ?_)
  simp [hY V hV]

theorem inf_riemannRochAddLocalSubmodule_le_sup (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : ∀ V, V ∉ C → X V = 0)
    (hY : ∀ V, V ∈ C → Y V = 0) :
    LSp (-D + X + Y) ⊓ riemannRochAddLocalSubmodule k C (-D) ≤ LSp (-D + X) ⊔ LSp (-D + Y) := by
  rintro f ⟨hf, hT⟩
  have hf' := mem_LSp_iff_inL.1 hf
  obtain ⟨r, hr, o, ho, hro⟩ := Submodule.mem_sup.1 hT
  have hr' := mem_span_boundedOff_iff.1 hr
  have ho' := mem_span_boundedOn_iff.1 ho
  refine Submodule.mem_sup.2 ⟨r, mem_LSp_iff_inL.2 fun V t ht => ?_, o, mem_LSp_iff_inL.2 fun V t ht => ?_, hro⟩
  · by_cases hV : V ∈ C
    · have hr2 : r = f - o := by rw [← hro]; ring
      rw [hr2]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (hf' V t ht).trans (le_of_eq ?_)
        simp [hY V hV]
      · refine (ho' V t hV ht).trans (valuation_unif_zpow_le_of_le₂ ht ?_)
        have := hX0 V; simp at this; simp; omega
    · refine (hr' V t hV ht).trans (le_of_eq ?_)
      simp [hX V hV]
  · by_cases hV : V ∈ C
    · refine (ho' V t hV ht).trans (le_of_eq ?_)
      simp [hY V hV]
    · have ho2 : o = f - r := by rw [← hro]; ring
      rw [ho2]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (hf' V t ht).trans (le_of_eq ?_)
        simp [hX V hV]
      · refine (hr' V t hV ht).trans (valuation_unif_zpow_le_of_le₂ ht ?_)
        have := hY0 V; simp at this; simp; omega

theorem LSp_inf_LSp_le_of_complementary_support (hX : ∀ V, V ∉ C → X V = 0) (hY : ∀ V, V ∈ C → Y V = 0) :
    LSp (-D + X) ⊓ LSp (-D + Y) ≤ LSp (-D) := by
  rintro f ⟨h1, h2⟩
  have h1' := mem_LSp_iff_inL.1 h1
  have h2' := mem_LSp_iff_inL.1 h2
  refine mem_LSp_iff_inL.2 fun V t ht => ?_
  by_cases hV : V ∈ C
  · refine (h2' V t ht).trans (le_of_eq ?_); simp [hY V hV]
  · refine (h1' V t ht).trans (le_of_eq ?_); simp [hX V hV]

end G
end PadicSections
