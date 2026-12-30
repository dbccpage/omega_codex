import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PrimitiveElements

noncomputable section

namespace PadicSections
namespace G

variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F] {O : ValuationSubring Om}
    [Algebra (IsLocalRing.ResidueField O) L]

theorem exists_eq_sum_algebraMap_mul_basis
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (r : F) (hr : r ∈ Algebra.adjoin Om (Set.range (algebraMap L F))) :
    ∃ c : Module.Basis.ofVectorSpaceIndex k L →₀ Om, r = ∑ i ∈ c.support,
      algebraMap Om F (c i) * algebraMap L F (Module.Basis.ofVectorSpace k L i) := by
  classical
  set bb := Module.Basis.ofVectorSpace k L
  let V := Submodule.span Om (Set.range (fun i => algebraMap L F (bb i)))
  have hLV : ∀ a : L, algebraMap L F a ∈ V := by
    intro a
    have e := bb.linearCombination_repr a
    rw [Finsupp.linearCombination_apply] at e
    rw [← e, map_finsuppSum]
    refine Submodule.finsuppSum_mem _ _ _ _ (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, ← hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrV : r ∈ V := by
    have h1 : r ∈ Subalgebra.toSubmodule (Algebra.adjoin Om (Set.range (algebraMap L F))) := hr
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_le.2 ?_ h1
    intro x hx
    have hcl : Submonoid.closure (Set.range (algebraMap L F)) ≤
        MonoidHom.mrange ((algebraMap L F : L →+* F) : L →* F) :=
      Submonoid.closure_le.2 (fun y ⟨a, ha⟩ => ⟨a, ha⟩)
    obtain ⟨a, rfl⟩ := hcl hx
    exact hLV a
  obtain ⟨c, hc'⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hrV
  refine ⟨c, ?_⟩
  rw [← hc', Finsupp.sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Algebra.smul_def]

theorem isConstantTimesUnitQuotient_of_reduce
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤)
    {M : Subring F} {red : M →+* L} (hO : ConstantsReduceByResidue O M red)
    (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ M, red ⟨_, h⟩ = a) :
    IsConstantTimesUnitQuotient M red Om := by
  classical
  have dec : ∀ r ∈ Algebra.adjoin Om (Set.range (algebraMap L F)), r ≠ 0 →
      ∃ (c : Om) (m : M), red m ≠ 0 ∧ c ≠ 0 ∧ r = algebraMap Om F c * m := by
    intro r hr hr0
    obtain ⟨c, rfl⟩ := exists_eq_sum_algebraMap_mul_basis hc r hr
    have hne : ∃ i ∈ c.support, c i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      apply hr0
      exact Finset.sum_eq_zero (fun i hi => by rw [h i hi, map_zero, zero_mul])
    obtain ⟨j, -, hj0, -, m, hm, he⟩ := combination_eq_const_mul_primitive hsurj hres hO hL _
      (Module.Basis.ofVectorSpace k L).linearIndependent c.support c hne
    exact ⟨c j, m, hm, hj0, he⟩
  intro f hf
  have hfm : f ∈ IntermediateField.adjoin Om (Set.range (algebraMap L F)) := by
    rw [htop]; exact IntermediateField.mem_top
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hfm
  have ht0 : t ≠ 0 := fun h => hf (by rw [h, div_zero])
  have hr0 : r ≠ 0 := fun h => hf (by rw [h, zero_div])
  obtain ⟨c, m, hm, hc0, rfl⟩ := dec r hr hr0
  obtain ⟨d, n, hn, hd0, rfl⟩ := dec t ht ht0
  refine ⟨c / d, m, n, hm, hn, ?_⟩
  have hdF : algebraMap Om F d ≠ 0 := (map_ne_zero _).2 hd0
  have hnF : (n : F) ≠ 0 := fun h0 => hn (by rw [show n = 0 from Subtype.ext h0, map_zero])
  rw [map_div₀]
  field_simp

end G
end PadicSections
