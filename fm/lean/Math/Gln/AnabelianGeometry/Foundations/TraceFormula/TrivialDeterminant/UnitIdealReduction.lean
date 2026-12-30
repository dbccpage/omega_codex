import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.UnitIdealStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem frobeniusDifferencesSpanTop_of_separation (hSep : RegularFunctionsSeparatePlaces) (hMax : MaximalIdealCentredAtPlace) :
    FrobeniusDifferencesSpanTop := by
  classical
  intro k F _ _ _ _ p a s C hS S D H hA i hi hfix
  have hF : IsFunField k F := hS.2.2.2.1
  have hS0 : S ≠ 0 := hA.2.1
  have hinv : ∀ P, S (HPlace.push s P) = S P := hA.2.2.2.1
  obtain ⟨V0, hV0⟩ : ∃ V0, S V0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hS0 (Finsupp.ext h)
  have hq : p ^ a ≠ 0 := pow_ne_zero _ hS.1.ne_zero
  set τ : F → F := grdFr s (p ^ a) 1 with hτ
  have hR : ∀ f ∈ regularOffSubalgebra S, τ f ∈ regularOffSubalgebra S := by
    intro f hf V hV
    have h1 : f ∈ (HPlace.push s V).1 := hf _ (by rw [hinv]; exact hV)
    have h2 : s.σ.symm f ∈ V.1 := by
      simpa [HPlace.push, ValuationSubring.mem_comap] using h1
    show 1 * (s.σ.symm f) ^ (p ^ a) ∈ V.1
    exact V.1.mul_mem _ _ V.1.one_mem (V.1.pow_mem h2 _)
  have hRi : ∀ n : ℕ, ∀ f ∈ regularOffSubalgebra S, τ^[n] f ∈ regularOffSubalgebra S := by
    intro n
    induction n with
    | zero => intro f hf; simpa using hf
    | succ n ih => intro f hf; rw [Function.iterate_succ_apply']; exact hR _ (ih f hf)
  have hT : ∀ (Q : HPlace k F) (y : F), (HPlace.push s Q).1.valuation y < 1 →
      Q.1.valuation (τ y) < 1 := by
    intro Q y h
    have h' : (HPlace.push s Q).1.valuation y < (HPlace.push s Q).1.valuation 1 := by
      rwa [map_one]
    have h3 := (HPlace.push_lt_iff s Q y 1).1 h'
    rw [map_one, map_one] at h3
    show Q.1.valuation (1 * (s.σ.symm y) ^ (p ^ a)) < 1
    rw [one_mul, map_pow]
    exact pow_lt_one₀ zero_le h3 hq
  have hTi : ∀ (n : ℕ) (P : HPlace k F) (y : F),
      ((HPlace.push s)^[n] P).1.valuation y < 1 → P.1.valuation (τ^[n] y) < 1 := by
    intro n
    induction n with
    | zero => intro P y h; exact h
    | succ n ih =>
      intro P y h
      rw [Function.iterate_succ_apply'] at h
      rw [Function.iterate_succ_apply]
      exact ih P (τ y) (hT _ _ h)
  have hSi : ∀ (n : ℕ) (P : HPlace k F), S ((HPlace.push s)^[n] P) = S P := by
    intro n
    induction n with
    | zero => intro P; rfl
    | succ n ih => intro P; rw [Function.iterate_succ_apply', hinv, ih]
  let A := (regularOffSubalgebra S).toSubring
  let gens : Set A := {z | ∃ y : A, (z : F) = τ^[i] (y : F) - y}
  have htop : Ideal.span gens = ⊤ := by
    by_contra hI
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨P, hP0, hPm⟩ := hMax k F hF S hS0 m hm
    have hne : P ≠ (HPlace.push s)^[i] P := fun h => hfix P hP0 h.symm
    obtain ⟨y, hyR, hy', hy⟩ := hSep k F hF S V0 hV0 P _ hP0 (by rw [hSi]; exact hP0) hne
    let yA : A := ⟨y, hyR⟩
    let z : A := ⟨τ^[i] y - y, sub_mem (hRi i y hyR) hyR⟩
    have hz : z ∈ Ideal.span gens := Ideal.subset_span ⟨yA, rfl⟩
    have hzP : P.1.valuation (τ^[i] y - y) < 1 := hPm z (hIm hz)
    have hτP : P.1.valuation (τ^[i] y) < 1 := hTi i P y hy'
    apply hy
    have e : y = τ^[i] y - (τ^[i] y - y) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hτP hzP)
  have h1 : (1 : A) ∈ Ideal.span gens := by rw [htop]; exact Submodule.mem_top
  obtain ⟨n, f, g, hsum⟩ := (Submodule.mem_span_set' (R := A) (M := A)).1 h1
  refine ⟨n, fun j => (f j : F), fun j => (((g j).2.choose : A) : F),
    fun j => ⟨(f j).2, ((g j).2.choose).2⟩, ?_⟩
  have hs : (((∑ x, f x • (g x : A)) : A) : F) = 1 := by rw [hsum]; rfl
  rw [← hs, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, Subring.coe_mul, (g j).2.choose_spec]

end G
end PadicSections
