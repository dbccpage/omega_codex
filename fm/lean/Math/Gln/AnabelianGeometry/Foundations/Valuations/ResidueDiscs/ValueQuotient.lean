import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.DiscMembership

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

theorem value_on_sub_eq_div {Om F : Type} [Field Om] [Field F] [Algebra Om F] {eta P : HPlace Om F}
    (hne : eta ≠ P) {f : F} {z a b : Om}
    (hz : IsValueOnDivisor f (Finsupp.single eta 1 - Finsupp.single P 1) z)
    (ha : eta.1.valuation (f - algebraMap Om F a) < 1)
    (hb : P.1.valuation (f - algebraMap Om F b) < 1) : z = a / b := by
  classical
  obtain ⟨cc, hc, rfl⟩ := hz
  have hD : Finsupp.single eta (1 : ℤ) - Finsupp.single P 1 =
      Finsupp.single eta 1 + Finsupp.single P (-1) := by
    rw [sub_eq_add_neg, Finsupp.single_neg]
  have hme : eta ∈ (Finsupp.single eta (1 : ℤ) - Finsupp.single P 1).support := by
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne]; norm_num
  have hmP : P ∈ (Finsupp.single eta (1 : ℤ) - Finsupp.single P 1).support := by
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne.symm]; norm_num
  have h1 : cc eta = a := value_at_place_unique₂ eta (hc eta hme).1 ha
  have h2 : cc P = b := value_at_place_unique₂ P (hc P hmP).1 hb
  have hb0 : b ≠ 0 := h2 ▸ (hc P hmP).2
  rw [hD, Finsupp.prod_add_index, Finsupp.prod_single_index, Finsupp.prod_single_index, h1, h2]
  · simp [div_eq_mul_inv]
  · simp
  · simp
  · intro x _; simp
  · intro x hx m1 m2
    have hx0 : cc x ≠ 0 := by
      rcases Finset.mem_union.1 hx with h | h
      · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h
        subst h; exact (hc _ hme).2
      · rw [Finsupp.support_single_ne_zero _ (by norm_num), Finset.mem_singleton] at h
        subst h; exact (hc _ hmP).2
    exact zpow_add₀ hx0 m1 m2

end FrobeniusTraceConstantExtension
end G
end PadicSections
