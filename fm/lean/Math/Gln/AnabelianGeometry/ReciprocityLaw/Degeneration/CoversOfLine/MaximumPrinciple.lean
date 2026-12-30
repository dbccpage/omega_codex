import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.GaussPoints
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Domination

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Polynomial IntermediateField Domination

namespace Maximum
variable {q : ℕ} [Fact q.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl q) Ω] {t : Ω}
  {V R : ValuationSubring Ω}

theorem polynomial (hR : IsGauss q t R) (hV : Extends q V) (ht : V.valuation t < 1)
    (p : (PadicAlgCl q)[X]) : ∃ c : PadicAlgCl q,
    R.valuation (aeval t p) = R.valuation (algebraMap _ Ω c) ∧
    V.valuation (aeval t p) ≤ V.valuation (algebraMap _ Ω c) ∧
    ((∀ a, p.IsRoot a → 1 ≤ ‖a‖) → V.valuation (aeval t p) = V.valuation (algebraMap _ Ω c)) := by
  induction p using polynomial_induction with
  | const a => exact ⟨a, by simp⟩
  | mul p r hp hr =>
    obtain ⟨c, h₁, h₂, h₃⟩ := hp
    obtain ⟨d, k₁, k₂, k₃⟩ := hr
    refine ⟨c * d, ?_⟩
    simp only [map_mul, root_mul]
    exact ⟨by rw [h₁, k₁], mul_le_mul' h₂ k₂, fun h => by
      rw [h₃ fun a ha => h a (.inl ha), k₃ fun a ha => h a (.inr ha)]⟩
  | linear a =>
    simp only [map_sub, aeval_X, aeval_C, root_X_sub_C, forall_eq']
    have far (ha : 1 ≤ ‖a‖) := V.valuation.map_sub_eq_of_lt_right (ht.trans_le (hV.one_le.2 ha))
    refine ⟨_, hR.valuation_sub a, ?_⟩
    split_ifs with ha
    · simp only [map_one]
      exact ⟨V.valuation.map_sub_le ht.le (hV.le_one.2 ha),
        fun h => (far h).trans (hV.eq_one.2 (ha.antisymm h))⟩
    · exact ⟨(far (le_of_not_ge ha)).le, far⟩

theorem rational (ht : Transcendental (PadicAlgCl q) t) (hR : IsGauss q t R) {f : Ω}
    (hf : f ∈ (PadicAlgCl q)⟮t⟯) (hfR : f ∈ R) (hfW : ∀ a W, ‖a‖ < 1 → HasValue q t a W → f ∈ W) :
    IsBounded q t f := by
  classical
  intro V hV hVt
  obtain ⟨p, r, hpr, rfl⟩ : ∃ p r : (PadicAlgCl q)[X], IsCoprime p r ∧ f = aeval t p / aeval t r := by
    obtain ⟨p, r, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hf
    by_cases h0 : aeval t r = 0
    · exact ⟨0, 1, isCoprime_one_right, by simp [h0]⟩
    obtain ⟨p, r, d, h, rfl, rfl⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors' p r (by rintro rfl; simp at h0)
    simp only [map_mul] at h0 ⊢
    exact ⟨p, r, h.isCoprime, mul_div_mul_left _ _ (left_ne_zero_of_mul h0)⟩
  by_cases h0 : aeval t r = 0
  · simp [h0]
  have roots (a) (ha : r.IsRoot a) : 1 ≤ ‖a‖ := le_of_not_gt fun h => by
    obtain ⟨W, hW⟩ : ∃ W, HasValue q t a W := (exists_isPlace (t := t - algebraMap _ Ω a) fun h =>
      ht (by simpa using h.add (isAlgebraic_algebraMap a))).imp fun _ h => ⟨h.1, h.2⟩
    have mem := aeval_mem hW.isPlace.2 (t := t)
      (by simpa using add_mem (W.nonunits_subset hW.lt_one) (hW.isPlace.2 a))
    have hr : W.valuation (aeval t r) < 1 := by
      obtain ⟨s, rfl⟩ := dvd_iff_isRoot.2 ha
      simpa [mul_comm] using Domination.mul_lt_one (mem s) hW.lt_one
    have hp := ((valuation_le_iff_div_mem h0).2 (hfW a W h hW)).trans_lt hr
    obtain ⟨u, v, e⟩ := hpr
    have := W.valuation.map_add_lt (Domination.mul_lt_one (mem u) hp) (Domination.mul_lt_one (mem v) hr)
    simp [← map_mul, ← map_add, e] at this
  obtain ⟨c, hc, hp, -⟩ := polynomial hR hV hVt p
  obtain ⟨d, hd, -, hr⟩ := polynomial hR hV hVt r
  rw [← valuation_le_iff_div_mem h0] at hfR ⊢
  rw [hc, hd, hR.constants.le_iff, ← hV.le_iff, ← hr roots] at hfR
  exact hp.trans hfR

end Maximum

theorem maximumPrinciple : MaximumPrinciple := by
  intro q _ Ω _ _ t f ht _ hfR hfW V hV hVt
  obtain ⟨R, hR⟩ := exists_isGauss ht
  let x (c : PadicAlgCl q) : (PadicAlgCl q)⟮t⟯ := AdjoinSimple.gen _ t - algebraMap _ _ c
  have mem {A B : ValuationSubring Ω} (e : (A.valuation.comap (algebraMap (PadicAlgCl q)⟮t⟯ Ω)).IsEquiv
      (B.valuation.comap (algebraMap _ Ω))) (c : PadicAlgCl q) :
      algebraMap _ Ω c ∈ A ↔ algebraMap _ Ω c ∈ B := by
    rw [← A.valuation_le_one_iff, ← B.valuation_le_one_iff]
    exact e.le_one_iff_le_one (x := algebraMap _ _ c)
  refine mem_of_coeff_minpoly_mem (Algebra.IsIntegral.isIntegral (R := (PadicAlgCl q)⟮t⟯) f) fun i =>
    Maximum.rational ht hR (Subtype.prop _)
      (coeff_minpoly_mem (F := (PadicAlgCl q)⟮t⟯) R (fun R' e => ?_) i)
      (fun a W ha hW => coeff_minpoly_mem (F := (PadicAlgCl q)⟮t⟯) W (fun W' e => ?_) i) V hV hVt
  · exact hfR R' ⟨fun c => (mem e c).symm.trans (hR.constants c),
      fun c hc => (e.eq_one_iff_eq_one (x := x c)).1 (hR.unit c hc)⟩
  · have lt : W'.valuation (t - algebraMap _ Ω a) < 1 := (e.lt_one_iff_lt_one (x := x a)).1 hW.lt_one
    by_cases h : W' = ⊤
    · simp [h]
    exact hfW a W' ha ⟨⟨h, fun c => (mem e c).1 (hW.isPlace.2 c)⟩, lt⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
