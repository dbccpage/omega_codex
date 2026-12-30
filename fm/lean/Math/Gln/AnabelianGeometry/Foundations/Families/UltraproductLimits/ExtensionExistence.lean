import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

namespace PadicSections
namespace G
namespace ExtensionExistence

open Polynomial

private theorem sub_algebraMap_mul_ne_one_of_transcendental {k L : Type} [Field k] [Field L] [Algebra k L] {x : L}
    (hx : Transcendental k x) (c : k) (z : L) (hz : z ∈ Algebra.adjoin k {x}) :
    (x - algebraMap k L c) * z ≠ 1 := by
  intro h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have h0 : aeval x ((X - C c) * p) = aeval x (1 : k[X]) := by
    simp only [map_mul, map_sub, aeval_X, aeval_C, map_one]
    exact h
  have := (transcendental_iff_injective.mp hx) h0
  exact not_isUnit_X_sub_C c (isUnit_iff_exists_inv.mpr ⟨p, this⟩)

private theorem exists_valuationSubring_sub_const_lt_one {k L : Type} [Field k] [Field L] [Algebra k L] {x : L}
    (hx : Transcendental k x) (c : k) :
    ∃ V : ValuationSubring L, (∀ d : k, algebraMap k L d ∈ V) ∧
      V.valuation (x - algebraMap k L c) < 1 := by
  let A : Subring L := (Algebra.adjoin k {x}).toSubring
  have hxA : x - algebraMap k L c ∈ A :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ c)
  let I : Ideal A := Ideal.span {⟨_, hxA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨⟨z, hz⟩, e⟩ := isUnit_iff_exists_inv.mp h
    exact sub_algebraMap_mul_ne_one_of_transcendental hx c z hz congr(($e).1)
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, fun d => hAV (Subalgebra.algebraMap_mem (Algebra.adjoin k {x}) d), ?_⟩
  have : x - algebraMap k L c ∈ V.nonunits :=
    hIV ⟨⟨_, hxA⟩, Ideal.subset_span rfl, rfl⟩
  exact (ValuationSubring.mem_nonunits_iff _).mp this

end ExtensionExistence
end G
end PadicSections

namespace PadicSections
namespace G
namespace ExtensionExistence

private theorem infinite_places_of_transcendental {k L : Type} [Field k] [Field L] [Algebra k L] [Infinite k]
    {x : L} (hx : Transcendental k x) : Infinite (B.HPlace k L) := by
  choose V hV hlt using exists_valuationSubring_sub_const_lt_one hx
  have hne : ∀ c, x - algebraMap k L c ≠ 0 := fun c h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap c)
  have hmem : ∀ c, x - algebraMap k L c ∈ (V c).nonunits := fun c =>
    (ValuationSubring.mem_nonunits_iff _).mpr (hlt c)
  have htop : ∀ c, V c ≠ ⊤ := by
    intro c h
    have := hmem c
    rw [ValuationSubring.mem_nonunits_iff_or, h] at this
    rcases this with h0 | h1
    · exact hne c h0
    · exact h1 (ValuationSubring.mem_top _)
  let f : k → B.HPlace k L := fun c => ⟨V c, hV c, htop c⟩
  refine Infinite.of_injective f ?_
  intro c d hcd
  have e : V c = V d := congrArg Subtype.val hcd
  by_contra hcd'
  have h1 := hmem c
  have h2 := hmem d
  rw [e] at h1
  have hs := (V d).nonunits.sub_mem h1 h2
  have he : (x - algebraMap k L c) - (x - algebraMap k L d) = algebraMap k L (d - c) := by
    rw [map_sub]; ring
  rw [he, ValuationSubring.mem_nonunits_iff_or] at hs
  rcases hs with h0 | h1
  · exact hcd' (by
      have := (map_eq_zero_iff _ (algebraMap k L).injective).mp h0
      exact (sub_eq_zero.mp this).symm)
  · exact h1 (by rw [← map_inv₀]; exact hV d _)

end ExtensionExistence
end G
end PadicSections

namespace PadicSections
namespace G
namespace ExtensionExistence

open FrattiniFrame GeneralFamilyTypeFiniteness

theorem extEx_holds : LimitIsomorphismProperties.ExtensionExists := by
  intro F hF o
  have hac : IsAlgClosed F.k := hF.1.1
  have : Infinite F.k := inferInstance
  obtain ⟨t, ht, -⟩ := (hF.1.2.2.2.2.2 o.i).1.2.1
  have := infinite_places_of_transcendental ht
  have hfin : (Set.range o.P ∪ Set.range (F.S o.i)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨y, hy⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hy
  refine ⟨⟨o.i, o.s + 1, Fin.snoc o.P y, Fin.snoc_injective_of_injective o.inj hy.1, ?_⟩,
    rfl, rfl, fun a => ?_⟩
  · intro a c
    induction a using Fin.lastCases with
    | cast a => simpa only [Fin.snoc_castSucc] using o.off a c
    | last =>
      simp only [Fin.snoc_last]
      exact fun h => hy.2 ⟨c, h.symm⟩
  · simp [Fin.snoc_castSucc]

end ExtensionExistence
end G
end PadicSections
