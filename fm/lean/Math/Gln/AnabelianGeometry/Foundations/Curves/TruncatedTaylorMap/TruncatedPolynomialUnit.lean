import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RegularFunctions
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem closure_subset_specialization_ring {Ω : Type} [Field Ω] (S : Set Ω) (sp : Sp Ω) (h : ∀ a ∈ S, a ∈ sp.w) :
    ∀ a ∈ Subring.closure S, a ∈ sp.w := by
  intro a ha
  have : Subring.closure S ≤ sp.w.toSubring := Subring.closure_le.mpr h
  exact this ha

theorem specializations_agree_on_closure {Ω : Type} [Field Ω] (S : Set Ω) (sp sp' : Sp Ω)
    (h : ∀ a ∈ S, ∃ b, sp.SpecializesTo₂ a b ∧ sp'.SpecializesTo₂ a b) :
    ∀ a ∈ Subring.closure S, ∃ b, sp.SpecializesTo₂ a b ∧ sp'.SpecializesTo₂ a b := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, ⟨zero_mem sp.w, map_zero sp.ρ⟩, ⟨zero_mem sp'.w, map_zero sp'.ρ⟩⟩
  | one => exact ⟨1, ⟨one_mem sp.w, map_one sp.ρ⟩, ⟨one_mem sp'.w, map_one sp'.ρ⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hx
    obtain ⟨c, ⟨h3, h3'⟩, ⟨h4, h4'⟩⟩ := hy
    refine ⟨b + c, ⟨add_mem h1 h3, ?_⟩, ⟨add_mem h2 h4, ?_⟩⟩
    · have : (⟨x + y, add_mem h1 h3⟩ : sp.w) = ⟨x, h1⟩ + ⟨y, h3⟩ := rfl
      rw [this, map_add, h1', h3']
    · have : (⟨x + y, add_mem h2 h4⟩ : sp'.w) = ⟨x, h2⟩ + ⟨y, h4⟩ := rfl
      rw [this, map_add, h2', h4']
  | neg x _ hx =>
    obtain ⟨b, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hx
    refine ⟨-b, ⟨neg_mem h1, ?_⟩, ⟨neg_mem h2, ?_⟩⟩
    · have : (⟨-x, neg_mem h1⟩ : sp.w) = -⟨x, h1⟩ := rfl
      rw [this, map_neg, h1']
    · have : (⟨-x, neg_mem h2⟩ : sp'.w) = -⟨x, h2⟩ := rfl
      rw [this, map_neg, h2']
  | mul x y _ _ hx hy =>
    obtain ⟨b, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hx
    obtain ⟨c, ⟨h3, h3'⟩, ⟨h4, h4'⟩⟩ := hy
    refine ⟨b * c, ⟨mul_mem h1 h3, ?_⟩, ⟨mul_mem h2 h4, ?_⟩⟩
    · have : (⟨x * y, mul_mem h1 h3⟩ : sp.w) = ⟨x, h1⟩ * ⟨y, h3⟩ := rfl
      rw [this, map_mul, h1', h3']
    · have : (⟨x * y, mul_mem h2 h4⟩ : sp'.w) = ⟨x, h2⟩ * ⟨y, h4⟩ := rfl
      rw [this, map_mul, h2', h4']

theorem specialization_value_unique₂ {Ω : Type} [Field Ω] (sp : Sp Ω) {a b b' : Ω} (h : sp.SpecializesTo₂ a b)
    (h' : sp.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

theorem isUnit_truncated_of_constCoeff_ne_zero {Ω : Type} [Field Ω] {g M : ℕ} (q : MvPolynomial (Fin g) Ω)
    (hq : MvPolynomial.constantCoeff q ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range fun j : Fin g =>
      (MvPolynomial.X j : MvPolynomial (Fin g) Ω) ^ (M + 1))) q) := by
  set I := Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) Ω) ^ (M + 1))
  set c := MvPolynomial.constantCoeff q
  have hX : ∀ j, IsNilpotent (Ideal.Quotient.mk I (MvPolynomial.X j)) := fun j =>
    ⟨M + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  have hspan : Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range MvPolynomial.X)) ≤
      nilradical (MvPolynomial (Fin g) Ω ⧸ I) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact hX j
  have hmem : q - MvPolynomial.C c ∈ Ideal.span (Set.range (MvPolynomial.X : Fin g → _)) := by
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hcon
    push Not at hcon
    have hm0 : m = 0 := by ext i; exact hcon i (Set.mem_univ i)
    rw [hm0, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl,
      ← MvPolynomial.constantCoeff_eq, sub_self] at hm
    exact hm rfl
  have hnil : IsNilpotent (Ideal.Quotient.mk I (q - MvPolynomial.C c)) :=
    hspan (Ideal.mem_map_of_mem _ hmem)
  have hCu : IsUnit (Ideal.Quotient.mk I (MvPolynomial.C c)) :=
    (isUnit_iff_ne_zero.mpr hq).map (MvPolynomial.C.comp (RingHom.id _) |>.comp (RingHom.id _)) |>.map _
  have := hnil.isUnit_add_left_of_commute hCu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end PadicSections.G
