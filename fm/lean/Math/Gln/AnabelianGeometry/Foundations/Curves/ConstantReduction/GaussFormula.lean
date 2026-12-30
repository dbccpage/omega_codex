import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Span

noncomputable section

namespace PadicSections
namespace G

variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F] {O : ValuationSubring Om}
    [Algebra (IsLocalRing.ResidueField O) L]

theorem gaussResidueHom_algebraMap {M : Subring F} {red : M →+* L} (hO : ConstantsReduceByResidue O M red)
    (hP : IsConstantTimesUnitQuotient M red Om) (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ M, red ⟨_, h⟩ = a)
    (a : L) : ∃ h : algebraMap L F a ∈ GaussValuationSubringOfReduction hO hP, GaussResidueHom hO hP ⟨_, h⟩ = a := by
  obtain ⟨h1, h2⟩ := hL a
  refine ⟨⟨⟨_, h1⟩, 1, by simp, by simp⟩, ?_⟩
  rw [gaussResidueHom_eq hO hP _ (x := ⟨_, h1⟩) (n := 1) (by simp) (by simp), h2]; simp

theorem sum_mem_gaussValuationSubring_iff
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    {M : Subring F} {red : M →+* L} (hO : ConstantsReduceByResidue O M red)
    (hP : IsConstantTimesUnitQuotient M red Om) (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ M, red ⟨_, h⟩ = a)
    {ι : Type} (b : ι → L) (hb : LinearIndependent k b) (s : Finset ι) (c : ι → Om) :
    (∑ i ∈ s, algebraMap Om F (c i) * algebraMap L F (b i)) ∈ GaussValuationSubringOfReduction hO hP ↔
      ∀ i ∈ s, c i ∈ O := by
  constructor
  · intro h
    by_cases hne : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨j, -, hj0, hq, m, hm, he⟩ := combination_eq_const_mul_primitive hsurj hres hO hL b hb s c hne
      rw [he] at h
      have hjO := mem_of_algebraMap_mul_mem_gaussValuationSubring hO hP hm h
      intro i hi
      have : c i = c i / c j * c j := (div_mul_cancel₀ _ hj0).symm
      rw [this]; exact O.mul_mem _ _ (hq i hi) hjO
    · simp only [not_exists, not_and, not_not] at hne
      intro i hi; rw [hne i hi]; exact O.zero_mem
  · intro h
    refine Subring.sum_mem _ (fun i hi => Subring.mul_mem _ ?_ (gaussResidueHom_algebraMap hO hP hL _).1)
    exact (algebraMap_mem_gaussValuationSubring_iff hO hP _).2 (h i hi)

end G
end PadicSections
