import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mem_range_of_isIntegral_of_residue {L F : Type} [Field L] [Field F] [Algebra L F] (V : ValuationSubring F)
    (res : V →+* L) (hres : ∀ a : L, ∃ h : algebraMap L F a ∈ V, res ⟨_, h⟩ = a) (x : F)
    (hx : IsIntegral L x) : x ∈ Set.range (algebraMap L F) := by
  set p := minpoly L x with hp
  have hc : (((p.map (algebraMap L F)).coeffs : Set F)) ⊆ V.toSubring := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    rw [Polynomial.coeff_map]
    exact (hres _).1
  set q := (p.map (algebraMap L F)).toSubring V.toSubring hc with hq
  have hqm : q.map V.toSubring.subtype = p.map (algebraMap L F) := Polynomial.map_toSubring _ _ _
  have hmon : q.Monic := (Polynomial.monic_toSubring _ _ _).2 ((minpoly.monic hx).map _)
  have hxV : x ∈ V := by
    have hI : IsIntegral V x := by
      refine ⟨q, hmon, ?_⟩
      have : (q.map V.toSubring.subtype).eval x = 0 := by
        rw [hqm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
      rw [Polynomial.eval_map] at this
      exact this
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hI
    rw [← hy]; exact y.2
  set r := res ⟨x, hxV⟩
  have hqr : q.map res = p := by
    ext n
    rw [Polynomial.coeff_map]
    have h1 : (q.coeff n : F) = algebraMap L F (p.coeff n) := by
      have := congrArg (fun f => f.coeff n) hqm
      simpa [Polynomial.coeff_map] using this
    obtain ⟨h, hh⟩ := hres (p.coeff n)
    rw [← hh]; congr 1; exact Subtype.ext h1
  have hq0 : q.eval ⟨x, hxV⟩ = 0 := by
    apply Subtype.ext
    have h2 : V.toSubring.subtype (q.eval ⟨x, hxV⟩) =
        (q.map V.toSubring.subtype).eval (V.toSubring.subtype ⟨x, hxV⟩) :=
      (Polynomial.eval_map_apply _ _).symm
    rw [hqm, Polynomial.eval_map, ← Polynomial.aeval_def] at h2
    have h3 : Polynomial.aeval x p = 0 := minpoly.aeval L x
    rw [ZeroMemClass.coe_zero]
    exact h2.trans h3
  have hroot : p.IsRoot r := by
    rw [Polynomial.IsRoot, ← hqr, Polynomial.eval_map, Polynomial.eval₂_at_apply, hq0, map_zero]
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hx) hroot
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one L x hdeg
  exact ⟨c, hc⟩

end G
end PadicSections
