import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

noncomputable section

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem formIn_of_mem {E : HDiv k F} {ω : KaehlerDifferential k F}
    (hω : ω ∈ BoundedPoleForms k F E) : FormIn E ω := by
  unfold BoundedPoleForms at hω
  induction hω using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro V t _; exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    intro V t ht
    obtain ⟨a, rfl, ha⟩ := hx V t ht
    obtain ⟨b, rfl, hb⟩ := hy V t ht
    exact ⟨a + b, (add_smul a b _).symm, (V.1.valuation.map_add a b).trans (max_le ha hb)⟩
  | smul c x _ hx =>
    intro V t ht
    obtain ⟨a, rfl, ha⟩ := hx V t ht
    refine ⟨algebraMap k F c * a, ?_, ?_⟩
    · rw [mul_smul, algebraMap_smul]
    · rw [map_mul]
      have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      exact (mul_le_of_le_one_left' hc).trans ha

theorem exists_form_eq_smul_of_formIn {E E' : HDiv k F} {η η' : KaehlerDifferential k F} (V : HPlace k F)
    (t : F) (ht : IsUnif V t) (hη : FormIn E η) (hη' : FormIn E' η') (h0 : η' ≠ 0) :
    ∃ c : F, η = c • η' := by
  obtain ⟨a, rfl, -⟩ := hη V t ht
  obtain ⟨b, rfl, -⟩ := hη' V t ht
  have hb : b ≠ 0 := by rintro rfl; exact h0 (zero_smul _ _)
  exact ⟨a / b, by rw [smul_smul, div_mul_cancel₀ a hb]⟩

end

theorem exists_involution_of_finrank_eq_two {K E : Type u} [Field K] [Field E] [Algebra K E] (p : ℕ) [CharP K p]
    (hp : p.Prime) (hp2 : p ≠ 2) (h2 : Module.finrank K E = 2) :
    ∃ ι : E ≃ₐ[K] E, (∃ x, ι x ≠ x) ∧ ∀ x, ι (ι x) = x := by
  have hfin : FiniteDimensional K E := Module.finite_of_finrank_eq_succ h2
  have : Algebra.IsQuadraticExtension K E := { finrank_eq_two' := h2 }
  have : Algebra.IsSeparable K E := by
    refine ⟨fun x => ?_⟩
    show (minpoly K x).Separable
    have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) x)
    rw [Polynomial.separable_iff_derivative_ne_zero hirr]
    intro hd
    have hle : (minpoly K x).natDegree ≤ 2 := h2 ▸ minpoly.natDegree_le x
    have hpos : 0 < (minpoly K x).natDegree := hirr.natDegree_pos
    have he := Polynomial.expand_contract p hd hp.ne_zero
    have hdvd : p ∣ (minpoly K x).natDegree := by
      rw [← he, Polynomial.natDegree_expand]; exact dvd_mul_left _ _
    have h3 := Nat.le_of_dvd hpos hdvd
    have h4 := hp.two_le
    omega
  have : IsGalois K E := inferInstance
  have hcard : Nat.card (E ≃ₐ[K] E) = 2 := (IsGalois.card_aut_eq_finrank K E).trans h2
  obtain ⟨ι, hι⟩ : ∃ ι : E ≃ₐ[K] E, ι ≠ 1 := by
    by_contra h
    push Not at h
    have : Subsingleton (E ≃ₐ[K] E) := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  refine ⟨ι, ?_, fun x => ?_⟩
  · by_contra h
    push Not at h
    exact hι (AlgEquiv.ext h)
  · have h1 : ι ^ 2 = 1 := hcard ▸ pow_card_eq_one'
    have := congrArg (fun φ : E ≃ₐ[K] E => φ x) h1
    simpa [pow_two] using this

theorem eq_odd_pow_of_sq_eq_odd_pow {E : Type u} [Field E] (m : ℕ) {r w : E} (hr : r ≠ 0)
    (h : r ^ 2 = w ^ (2 * m + 1)) : r = (w ^ (m + 1) / r) ^ (2 * m + 1) := by
  rw [div_pow, ← pow_mul, show (m + 1) * (2 * m + 1) = (2 * m + 1) * (m + 1) by ring, pow_mul,
    ← h, ← pow_mul, eq_div_iff (pow_ne_zero _ hr)]
  ring

end Y
end PadicSections

end
