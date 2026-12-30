import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochMonotone
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Genus
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem riemannRochSpace_mapDomain_eq_span_of_large_deg (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (e : HPlace k1 F1 → HPlace KK F)
    (he : ∀ x, UltralimitFunctionField.Over x (e x)) {g : ℤ} (hg : IsGenus k1 F1 g) (hgF : IsGenus KK F g)
    (D : HDiv k1 F1) (hD : 2 * g - 1 ≤ D.deg) :
    LSp (D.mapDomain e) = Submodule.span KK (algebraMap F1 F '' (LSp D : Set F1)) := by
  have hM' := hM
  obtain ⟨hk1, hKK, hF1, hF, -, -⟩ := hM'
  have := hk1
  have := hKK
  obtain ⟨-, -, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k1 F1 hF1
  obtain ⟨-, -, -, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base KK F hF
  have hdeg := deg_mapDomain_of_deg_eq_one e hdeg1 hdegF D
  have := (hg.1 D).1
  have := (hgF.1 (D.mapDomain e)).1
  obtain ⟨hfin, hrk⟩ := finrank_span_image_riemannRochSpace hM D
  symm
  apply Submodule.eq_of_le_of_finrank_eq (span_image_le_riemannRochSpace_mapDomain hM e he D)
  have r1 := finrank_LSp_eq_deg_add_one_sub_genus hF1 hg D hD
  have r2 := finrank_LSp_eq_deg_add_one_sub_genus hF hgF (D.mapDomain e) (by rw [hdeg]; exact hD)
  rw [hdeg] at r2
  rw [hrk]
  exact_mod_cast r1.trans r2.symm


theorem riemannRochSpace_mapDomain_le_span (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (e : HPlace k1 F1 → HPlace KK F)
    (he : ∀ x, UltralimitFunctionField.Over x (e x)) (D : HDiv k1 F1) :
    LSp (D.mapDomain e) ≤ Submodule.span KK (algebraMap F1 F '' (LSp D : Set F1)) := by
  classical
  have hM' := hM
  obtain ⟨hk1, hKK, hF1, hF, hgen, -⟩ := hM'
  have := hk1
  have := hKK
  obtain ⟨⟨g0, hg0⟩, -, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k1 F1 hF1
  have hgF := (isGenus_iff_of_isModel hM _).1 hg0
  obtain ⟨x0⟩ : Nonempty (HPlace k1 F1) := @Infinite.nonempty _ hinf
  let N : ℕ := (2 * (g0 : ℤ) - 1 - D.deg).toNat
  let D' : HDiv k1 F1 := D + Finsupp.single x0 (N : ℤ)
  have hD'deg : 2 * (g0 : ℤ) - 1 ≤ D'.deg := by
    have h1 : D'.deg = D.deg + N * (x0.deg : ℤ) := by
      simp only [D', HDiv.deg]
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp)]
    rw [h1, hdeg1 x0]
    have := Int.self_le_toNat (2 * (g0 : ℤ) - 1 - D.deg)
    push_cast
    linarith
  have hLarge := riemannRochSpace_mapDomain_eq_span_of_large_deg hM e he hg0 hgF D' hD'deg
  intro f hf
  have hf1 : InL (D.mapDomain e) f := (PadicSections.V.CPMove_mem _ _).1 hf
  have hf2 : f ∈ LSp (D'.mapDomain e) := by
    refine (PadicSections.V.CPMove_mem _ _).2 (inL_mono₄ (fun V => ?_) hf1)
    simp only [D', Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply]
    have : (0 : ℤ) ≤ (Finsupp.single (e x0) (N : ℤ)) V := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    linarith
  rw [hLarge] at hf2
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.1 hf2
  choose hh hhmem hheq using fun i => (gg i).2
  let B := Module.Basis.ofVectorSpace k1 KK
  let s := Finset.univ.biUnion (fun i => (B.repr (c i)).support)
  let G : Module.Basis.ofVectorSpaceIndex k1 KK → F1 := fun j => ∑ i, B.repr (c i) j • hh i
  have hc : ∀ i, c i = ∑ j ∈ s, B.repr (c i) j • B j := by
    intro i
    conv_lhs => rw [← B.linearCombination_repr (c i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
    intro j _ hj
    rw [Finsupp.notMem_support_iff.1 hj, zero_smul]
  have hfeq : f = ∑ j ∈ s, algebraMap KK F (B j) * algebraMap F1 F (G j) := by
    rw [← hsum]
    simp only [G, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hheq i]
    conv_lhs => rw [hc i]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    ring
  have hGD : ∀ j ∈ s, InL D (G j) := by
    intro j hj y τ hτ
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s (fun j => y.1.valuation (G j)) ⟨j, hj⟩
    by_cases hGb : G b = 0
    · have hGj : G j = 0 := by
        have h1 := hmax j hj
        rw [hGb, map_zero] at h1
        exact (Valuation.zero_iff _).1 (le_antisymm h1 zero_le')
      rw [hGj, map_zero]
      exact zero_le'
    · have hval := valuation_sum_constant_basis_eq_max hF1 y (e y) (he y) (fun j => B j) B.linearIndependent s G hb hGb hmax
      rw [← hfeq] at hval
      have hτF := isUnif_algebraMap hF1 hgen y (e y) (he y) hτ
      have h1 := hf1 (e y) _ hτF
      rw [Finsupp.mapDomain_apply_of_injective (injective_of_over he), hval] at h1
      have hτ0 := ne_zero_of_isUnif₁₁ hτ
      have h2 : (e y).1.valuation (algebraMap F1 F τ) ^ (-(D y)) =
          (e y).1.valuation (algebraMap F1 F (τ ^ (-(D y)))) := by
        rw [map_zpow₀, map_zpow₀]
      rw [h2] at h1
      have h3 := (valuation_algebraMap_le_iff₂ y (e y) (he y) _ (zpow_ne_zero _ hτ0)).1 h1
      rw [map_zpow₀] at h3
      exact (hmax j hj).trans h3
  rw [hfeq]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨G j, (PadicSections.V.CPMove_mem _ _).2 (hGD j hj), rfl⟩)

end G
end PadicSections
