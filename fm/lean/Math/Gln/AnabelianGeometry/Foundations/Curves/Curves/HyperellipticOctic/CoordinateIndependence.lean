import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceValuations

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem sq_mul_ne_sq_of_squarefree [IsAlgClosed K] (hsq : Squarefree f) (hd : f.natDegree ≠ 0) (β p : K[X])
    (hβ : β ≠ 0) : β ^ 2 * f ≠ p ^ 2 := by
  intro h
  have hf0 : f ≠ 0 := hsq.ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root f (by rwa [degree_eq_natDegree hf0, Nat.cast_ne_zero])
  have hl : β ^ 2 * f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hβ) hf0
  have hp : p ≠ 0 := by rintro rfl; exact hl (by rw [h]; ring)
  have h1 : rootMultiplicity α f ≤ 1 := by
    by_contra hc
    have : (X - C α) ^ 2 ∣ f := (le_rootMultiplicity_iff hf0).1 (by omega)
    exact not_isUnit_X_sub_C α (hsq _ (by rw [← sq]; exact this))
  have h2 : 0 < rootMultiplicity α f := (rootMultiplicity_pos hf0).2 hα
  have e1 : rootMultiplicity α (β ^ 2 * f) = 2 * rootMultiplicity α β + rootMultiplicity α f := by
    rw [rootMultiplicity_mul hl, sq, rootMultiplicity_mul (mul_ne_zero hβ hβ)]; ring
  have e2 : rootMultiplicity α (p ^ 2) = 2 * rootMultiplicity α p := by
    rw [sq, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  rw [h, e2] at e1
  omega

theorem y_notMem_adjoin_x (C : KCurve K F f) (hf : ∀ β p : K[X], β ≠ 0 → β ^ 2 * f ≠ p ^ 2) :
    C.y ∉ K⟮C.x⟯ := by
  intro hm
  have inj := transcendental_iff_injective.1 C.tr
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K C.y).1 hm
  by_cases hs : aeval C.x s = 0
  · rw [hs, div_zero] at hrs
    have h0 : aeval C.x f = aeval C.x (0 : K[X]) := by rw [← C.eq, hrs, map_zero]; ring
    have := inj h0
    exact hf 1 0 one_ne_zero (by rw [this]; ring)
  · have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
    apply hf s r hs0
    apply inj
    rw [eq_div_iff hs] at hrs
    simp only [map_mul, map_pow, ← C.eq, ← hrs]
    ring

theorem eq_zero_of_aeval_add_aeval_mul_y (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {P Q : K[X]}
    (h : aeval C.x P + aeval C.x Q * C.y = 0) : P = 0 ∧ Q = 0 := by
  have inj := transcendental_iff_injective.1 C.tr
  by_cases hQ : Q = 0
  · subst hQ
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨inj (h.trans (map_zero _).symm), rfl⟩
  · exfalso
    have hQx : aeval C.x Q ≠ 0 := fun e => hQ (inj (e.trans (map_zero _).symm))
    apply hy
    rw [mem_adjoin_simple_iff K]
    refine ⟨-P, Q, ?_⟩
    rw [eq_div_iff hQx, map_neg]
    linear_combination h

end K
end PadicSections

end
