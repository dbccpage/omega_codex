import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Polynomial

variable {k k1 M : Type} [Field k] [Field k1] [Field M]

def isTranscendentalVia (ι : k →+* M) (z : M) : Prop := ∀ p : k[X], p.eval₂ ι z = 0 → p = 0

theorem isTranscendentalVia_of [IsAlgClosed k] (ι : k →+* M) (z t : M)
    (ht : t ∈ Subfield.closure (Set.range ι ∪ {z})) (hnt : t ∉ Set.range ι) : isTranscendentalVia ι z := by
  intro p hp
  by_contra hp0
  let _ : Algebra k M := ι.toAlgebra
  have hI : IsIntegral k z := (show IsAlgebraic k z from ⟨p, hp0, hp⟩).isIntegral
  have hd : (minpoly k z).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hI)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k z hd
  have hle : Subfield.closure (Set.range ι ∪ {z}) ≤ ι.fieldRange := by
    rw [Subfield.closure_le]
    rintro y (⟨c', rfl⟩ | hy)
    · exact ⟨c', rfl⟩
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨c, hc⟩
  obtain ⟨c'', hc''⟩ := hle ht
  exact hnt ⟨c'', hc''⟩

def twistedPolyEvalHom (ι : k →+* M) (th : k1 ≃+* k) (z : M) : k1[X] →+* M :=
  Polynomial.eval₂RingHom (ι.comp th.toRingHom) z

theorem twistedPolyEvalHom_inj (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) :
    Function.Injective (twistedPolyEvalHom ι th z) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : (p.map th.toRingHom).eval₂ ι z = 0 := by
    rw [Polynomial.eval₂_map]; exact hp
  have h2 := hz _ h1
  exact (Polynomial.map_eq_zero_iff th.injective).1 h2

def twistedRatFuncEvalHom (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) : RatFunc k1 →+* M :=
  RatFunc.liftRingHom (twistedPolyEvalHom ι th z)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (twistedPolyEvalHom_inj ι th z hz))

theorem twistedRatFuncEvalHom_alg (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) (p : k1[X]) :
    twistedRatFuncEvalHom ι th z hz (algebraMap k1[X] (RatFunc k1) p) = twistedPolyEvalHom ι th z p := by
  have h := RatFunc.liftRingHom_apply_div (twistedPolyEvalHom ι th z)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (twistedPolyEvalHom_inj ι th z hz)) p 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

theorem twistedRatFuncEvalHom_X (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) :
    twistedRatFuncEvalHom ι th z hz RatFunc.X = z := by
  rw [← RatFunc.algebraMap_X, twistedRatFuncEvalHom_alg]
  simp [twistedPolyEvalHom]

theorem twistedRatFuncEvalHom_C (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) (c : k1) :
    twistedRatFuncEvalHom ι th z hz (algebraMap k1 (RatFunc k1) c) = ι (th c) := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, twistedRatFuncEvalHom_alg]
  simp [twistedPolyEvalHom]

theorem twistedPolyEvalHom_mem (ι : k →+* M) (th : k1 ≃+* k) (z : M) (p : k1[X]) :
    twistedPolyEvalHom ι th z p ∈ Subfield.closure (Set.range ι ∪ {z}) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [twistedPolyEvalHom, coe_eval₂RingHom, eval₂_C]
    exact Subfield.subset_closure (Or.inl ⟨th a, rfl⟩)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow]
    refine mul_mem ?_ (pow_mem ?_ _)
    · simp only [twistedPolyEvalHom, coe_eval₂RingHom, eval₂_C]
      exact Subfield.subset_closure (Or.inl ⟨th a, rfl⟩)
    · simp only [twistedPolyEvalHom, coe_eval₂RingHom, eval₂_X]
      exact Subfield.subset_closure (Or.inr rfl)

theorem twistedRatFuncEvalHom_range (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) :
    (twistedRatFuncEvalHom ι th z hz).fieldRange = Subfield.closure (Set.range ι ∪ {z}) := by
  apply le_antisymm
  · rintro y ⟨f, rfl⟩
    rw [twistedRatFuncEvalHom, RatFunc.liftRingHom_apply]
    exact div_mem (twistedPolyEvalHom_mem ι th z _) (twistedPolyEvalHom_mem ι th z _)
  · rw [Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · refine ⟨algebraMap k1 (RatFunc k1) (th.symm c), ?_⟩
      rw [twistedRatFuncEvalHom_C, RingEquiv.apply_symm_apply]
    · rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact ⟨RatFunc.X, twistedRatFuncEvalHom_X ι th z hz⟩

def ratFuncEquivGeneratedSubfield (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) (s : Subfield M)
    (hs : s = Subfield.closure (Set.range ι ∪ {z})) : RatFunc k1 ≃+* s :=
  (twistedRatFuncEvalHom ι th z hz).rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr ((twistedRatFuncEvalHom_range ι th z hz).trans hs.symm))

theorem ratFuncEquivGeneratedSubfield_apply (ι : k →+* M) (th : k1 ≃+* k) (z : M) (hz : isTranscendentalVia ι z) (s : Subfield M)
    (hs : s = Subfield.closure (Set.range ι ∪ {z})) (f : RatFunc k1) :
    (ratFuncEquivGeneratedSubfield ι th z hz s hs f : M) = twistedRatFuncEvalHom ι th z hz f := rfl

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
