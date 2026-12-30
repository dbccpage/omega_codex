import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem zpow_le_zpow_of_le_one_of_ne_zero₂ {G : Type} [LinearOrderedCommGroupWithZero G] {x : G} (hx0 : x ≠ 0)
    (hx : x ≤ 1) {m m' : ℤ} (h : m ≤ m') : x ^ m' ≤ x ^ m := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m' = m + j := ⟨(m' - m).toNat, by omega⟩
  rw [hj, zpow_add₀ hx0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one₀ zero_le' hx)

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem riemannRochSpace_mono₇ {E E' : HDiv k F} (h : E ≤ E') : LSp E ≤ LSp E' := by
  intro f hf
  rw [mem_riemannRochSpace_iff_inL₃] at hf ⊢
  intro V t ht
  refine (hf V t ht).trans (zpow_le_zpow_of_le_one_of_ne_zero₂ (PadicSections.B.Voc_unif_ne_zero V ht) ht.1.le ?_)
  have := h V
  omega

theorem riemannRoch_all_function_fields : PadicSections.V.RiemannRochAlgClosed.{0} := fun k F _ _ _ _ hF g hg => by
  obtain ⟨K, -, -, -, -, h⟩ := PadicSections.V.riemannRoch_form_divisor k F hF g hg
  exact ⟨K, h⟩

theorem deg_single_one_eq_one₂ (hF : IsFunField k F) (Q : HPlace k F) :
    HDiv.deg (Finsupp.single Q (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), PadicSections.V.CPDeg1_main k F hF Q]
  simp

theorem deg_sub_single_one (hF : IsFunField k F) (E : HDiv k F) (Q : HPlace k F) :
    HDiv.deg (E - Finsupp.single Q 1) = HDiv.deg E - 1 := by
  have := (degHom k F).map_sub E (Finsupp.single Q 1)
  change HDiv.deg (E - Finsupp.single Q 1) = HDiv.deg E - HDiv.deg (Finsupp.single Q 1) at this
  rw [this, deg_single_one_eq_one₂ hF]

theorem exists_genus_riemannRoch_large_degree₂ (hF : IsFunField k F) : ∃ g : ℕ, (∀ E : HDiv k F, FiniteDimensional k (LSp E)) ∧
    ∀ E : HDiv k F, 2 * (g : ℤ) - 1 ≤ HDiv.deg E →
      (Module.finrank k (LSp E) : ℤ) = HDiv.deg E + 1 - g := by
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base k F hF
  exact ⟨g, fun E => (hg.1 E).1, fun E hE =>
    PadicSections.K.finrank_LSp_of_large_degree PadicSections.V.CBaseT_base riemannRoch_all_function_fields hF hg E hE⟩

theorem exists_mem_riemannRochSpace_notMem_sub_single₂ (hF : IsFunField k F) (E : HDiv k F) (Q : HPlace k F) {g : ℕ}
    (hfin : ∀ E : HDiv k F, FiniteDimensional k (LSp E))
    (hrr : ∀ E : HDiv k F, 2 * (g : ℤ) - 1 ≤ HDiv.deg E →
      (Module.finrank k (LSp E) : ℤ) = HDiv.deg E + 1 - g)
    (hE : 2 * (g : ℤ) ≤ HDiv.deg E) :
    ∃ h ∈ LSp E, h ∉ LSp (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have hle : LSp E ≤ LSp (E - Finsupp.single Q 1) := fun h hh => hc h hh
  have := hfin (E - Finsupp.single Q 1)
  have h1 := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
  have h2 := hrr E (by omega)
  have h3 := hrr (E - Finsupp.single Q 1) (by rw [deg_sub_single_one hF]; omega)
  rw [deg_sub_single_one hF] at h3
  omega

theorem valuation_gt_of_notMem_riemannRochSpace_sub_single {E : HDiv k F} {Q : HPlace k F} {h : F} (h1 : h ∈ LSp E)
    (h2 : h ∉ LSp (E - Finsupp.single Q 1)) :
    ∃ t : F, IsUnif Q t ∧ Q.1.valuation t ^ (-(E Q - 1)) < Q.1.valuation h := by
  classical
  rw [mem_riemannRochSpace_iff_inL₃] at h1 h2
  simp only [InL, not_forall, not_le] at h2
  obtain ⟨V, t, ht, hv⟩ := h2
  by_cases hVQ : V = Q
  · subst hVQ
    refine ⟨t, ht, ?_⟩
    simpa [Finsupp.sub_apply] using hv
  · exfalso
    have e : (E - Finsupp.single Q (1 : ℤ) : HDiv k F) V = E V := by
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hVQ), sub_zero]
    rw [e] at hv
    exact absurd (h1 V t ht) (not_le.2 hv)

end G
end PadicSections

end
