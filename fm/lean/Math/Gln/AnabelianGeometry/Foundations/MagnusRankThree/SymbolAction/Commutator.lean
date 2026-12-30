import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.Products
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.Statements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationProperties

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceWordRingMaps PadicSections.MagnusFiltration.SurfaceMagnusMaps

theorem rankThreeSymbolCommutator_of_normalForms (hN : RankThreeNormalForms) (hA : AdaptedNormalWords) : RankThreeSymbolCommutator := by
  intro p _ hp g hg F _ _ x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg m m' hm hm' f hf f' hf'
  have hw : 1 ≤ w := by omega
  have hN' := hN p hp g hg r w κ hκ
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (m + m' + r)
  have hs := hsg m hm f hf
  have hs' := hsg m' hm' f' hf'
  have hc : f * f' * f⁻¹ * f'⁻¹ ∈ SurfaceMagnusStep p g w x (m + m') :=
    SurfaceStepProperties.comm_step p hw x hF m m' (by
      rw [← commutatorElement_def]; exact Subgroup.commutator_mem_commutator hf hf')
  have ht := hsg (m + m') (by omega) _ hc
  have hX := sub_one_sub_symbol_mem_weightIdeal p hw (by omega) κ x hF r m (m + m' + r) (by omega) φ hφ f _ hs
  have hY := sub_one_sub_symbol_mem_weightIdeal p hw (by omega) κ x hF r m' (m + m' + r) (by omega) φ hφ f' _ hs'
  have hT := sub_one_sub_symbol_mem_weightIdeal p hw (by omega) κ x hF r (m + m') (m + m' + r) le_rfl φ hφ _ _ ht
  have hXm := mem_J p hw x hF (by omega : m ≤ m + m' + r) φ hφ f hf
  have hYm := mem_J p hw x hF (by omega : m' ≤ m + m' + r) φ hφ f' hf'
  have hZ := img p x hF (m + m' + r) φ hφ (f⁻¹ * f'⁻¹)
  have hBs := mk_adapted_mem_weightIdeal_of_mem_filtration p (m + m' + r) g w (m + m' + r) κ hs.2.1
  have hBs' := mk_adapted_mem_weightIdeal_of_mem_filtration p (m + m' + r) g w (m + m' + r) κ hs'.2.1
  have hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal (by omega) l) →
      SymplecticQuotientMap p r g (by omega) κ (wordCombToFreeAlgebra s) = 0 → s = 0 := hN'.1
  have hN1 := mk_wordNormalFormHom_sub_mem_weightIdeal p g (by omega) κ w (m + m' + r) (m + m' + r) r hg hκ hwr le_rfl
    (by omega) hU (wordConcatProduct_mem_wordWeightFiltration p w hs.2.1 hs'.2.1)
  have hN2 := mk_wordNormalFormHom_sub_mem_weightIdeal p g (by omega) κ w (m + m' + r) (m + m' + r) r hg hκ hwr le_rfl
    (by omega) hU (wordConcatProduct_mem_wordWeightFiltration p w hs'.2.1 hs.2.1)
  rw [wordCombToFreeAlgebra_wordConcatProduct, map_mul, map_mul] at hN1 hN2
  have hm1 : s3mulN p r g (by omega) κ (sg m f) (sg m' f') =
      wordNormalFormHom p r g (by omega) κ (WordConcatProduct (sg m f) (sg m' f')) := hN'.2.2.2.2.1 _ _
  have hm2 : s3mulN p r g (by omega) κ (sg m' f') (sg m f) =
      wordNormalFormHom p r g (by omega) κ (WordConcatProduct (sg m' f') (sg m f)) := hN'.2.2.2.2.1 _ _
  rw [hm1, hm2]
  refine mem_wordWeightFiltration_of_mk_adapted_eq_zero hA p hp g hg κ hκ w hw (m + m' + r) _ ?_ ?_
  · intro l hl
    rcases Finset.mem_union.mp (Finsupp.support_sub hl) with h | h
    · exact support_normal_of_mem_rankThreeSymbolSubgroup (by omega) ht.1 l h
    · rcases Finset.mem_union.mp (Finsupp.support_sub h) with h' | h'
      · exact (hN'.2.1 _).1 l h'
      · exact (hN'.2.1 _).1 l h'
  · rw [mk_symbolEmbedding_sub, mk_symbolEmbedding_sub]
    refine eq_zero le_rfl ?_
    have hcv : ((φ (f * f' * f⁻¹ * f'⁻¹) : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r)) - 1 =
        (((φ f : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r)) * (φ f' : (SurfaceWordRing p g w (m + m' + r))ˣ) -
          ((φ f' : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r)) * (φ f : (SurfaceWordRing p g w (m + m' + r))ˣ)) *
        ((φ (f⁻¹ * f'⁻¹) : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r)) := by
      simp only [map_mul, map_inv, Units.val_mul]
      rw [sub_mul]
      have h1 : ((φ f' : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r)) * (φ f : (SurfaceWordRing p g w (m + m' + r))ˣ) *
          (((φ f)⁻¹ : (SurfaceWordRing p g w (m + m' + r))ˣ) * ((φ f')⁻¹ : (SurfaceWordRing p g w (m + m' + r))ˣ)) = 1 := by
        simp [mul_assoc]
      rw [h1]; simp [mul_assoc]
    set P := ((φ (f * f' * f⁻¹ * f'⁻¹) : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r))
    set Z := ((φ (f⁻¹ * f'⁻¹) : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r))
    set U := ((φ f : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r))
    set V := ((φ f' : (SurfaceWordRing p g w (m + m' + r))ˣ) : SurfaceWordRing p g w (m + m' + r))
    set Bt := SurfaceWordRing.mk p g w (m + m' + r) (s3back p (m + m' + r) g κ (wordCombToFreeAlgebra (sg (m + m') (f * f' * f⁻¹ * f'⁻¹))))
    set Bs := SurfaceWordRing.mk p g w (m + m' + r) (s3back p (m + m' + r) g κ (wordCombToFreeAlgebra (sg m f)))
    set Bs' := SurfaceWordRing.mk p g w (m + m' + r) (s3back p (m + m' + r) g κ (wordCombToFreeAlgebra (sg m' f')))
    set N1 := SurfaceWordRing.mk p g w (m + m' + r) (s3back p (m + m' + r) g κ
      (wordCombToFreeAlgebra (wordNormalFormHom p r g (by omega) κ (WordConcatProduct (sg m f) (sg m' f')))))
    set N2 := SurfaceWordRing.mk p g w (m + m' + r) (s3back p (m + m' + r) g κ
      (wordCombToFreeAlgebra (wordNormalFormHom p r g (by omega) κ (WordConcatProduct (sg m' f') (sg m f)))))
    have key : Bt - (N1 - N2) = ((U - 1) * (V - 1) - (V - 1) * (U - 1)) * (Z - 1) +
        ((U - 1 - Bs) * (V - 1) + Bs * (V - 1 - Bs')) - ((V - 1 - Bs') * (U - 1) + Bs' * (U - 1 - Bs)) -
        (P - 1 - Bt) - (N1 - Bs * Bs') + (N2 - Bs' * Bs) + (P - 1 - (U * V - V * U) * Z) := by
      noncomm_ring
    have h0 : P - 1 - (U * V - V * U) * Z = 0 := by rw [hcv, sub_self]
    rw [key, h0, add_zero]
    refine add_mem (sub_mem (sub_mem (sub_mem (add_mem ?_ ?_) ?_) hT) ?_) (anti (by omega) hN2)
    · exact anti (by omega) (mul_mem (sub_mem (mul_mem hXm hYm) (anti (by omega) (mul_mem hYm hXm))) hZ)
    · exact add_mem (anti (by omega) (mul_mem hX hYm)) (anti (by omega) (mul_mem hBs hY))
    · exact add_mem (anti (by omega) (mul_mem hY hXm)) (anti (by omega) (mul_mem hBs' hX))
    · exact hN1

end MagnusRankThree
end PadicSections
