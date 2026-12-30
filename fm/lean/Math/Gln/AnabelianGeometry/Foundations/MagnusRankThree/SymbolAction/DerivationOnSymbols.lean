import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.LeibnizBracket
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.LettersRaiseFiltration
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.Commutator
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.LetterStatement

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceWordRingMaps PadicSections.MagnusFiltration.SurfaceMagnusMaps

theorem derivationBracketAction_of_letterStep (hT : InducedEndLetterStep) (hN : RankThreeNormalForms) (hA : AdaptedNormalWords) (hS : SurfaceStepFiltration) :
    DerivationBracketAction := by
  intro p _ hp g hg F _ _ x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφc v j u M hrv hvwj
    hgφ m hm f hf
  have hw : 1 ≤ w := by omega
  have h2 := rankThreeGeneratorRaising_of_steps hS p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφc v
    (fun a => (hgφ a).1)
  refine ⟨h2 m hm f hf, ?_⟩
  have hN' := hN p hp g hg r w κ hκ
  have := hF.prop.grp
  obtain ⟨φL, hφL⟩ := exists_good p hw x hF (m + v + r)
  obtain ⟨hA1, hA2⟩ := hT p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφc v j u M
    hrv hvwj hgφ (m + v + r) (by omega) φL hφL
  have hs := hsg m hm f hf
  have hh := hsg (m + v) (by omega) _ (h2 m hm f hf)
  have hX := sub_one_sub_symbol_mem_weightIdeal p hw (by omega) κ x hF r m (m + v + r) (by omega) φL hφL f _ hs
  have hH := sub_one_sub_symbol_mem_weightIdeal p hw (by omega) κ x hF r (m + v) (m + v + r) le_rfl φL hφL _ _ hh
  have hXm := mem_J p hw x hF (by omega : m ≤ m + v + r) φL hφL f hf
  have hZ := img p x hF (m + v + r) φL hφL f⁻¹
  have hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal (by omega) l) →
      SymplecticQuotientMap p r g (by omega) κ (wordCombToFreeAlgebra s) = 0 → s = 0 := hN'.1
  have hLm := leib_mem p w M hs.2.1
  have hF6 := mk_wordNormalFormHom_sub_mem_weightIdeal p g (by omega) κ w (m + v + r) (m + v + r) r hg hκ hwr le_rfl (by omega)
    hU hLm
  have hF5 := map_wordEval_sub_leibnizSumHom_sub_commutator_mem (fun a => SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (FreeAlgebra.ι ℤ a)))
    (fun a => ∑ b, M b a • SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (FreeAlgebra.ι ℤ b)))
    (∑ k, u k • SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (FreeAlgebra.ι ℤ (rankThreeLetter g hg k))))
    (CharacteristicSteps.theta p hw x hF (m + v + r) φL hφL φ) v j r
    (fun a => backι_mem p (m + v + r) g w (m + v + r) κ a) hA1 hA2 hrv hs.2.1
  rw [leib_v _ _ M (fun a => rfl),
    ← v_ad (fun a => SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (FreeAlgebra.ι ℤ a)))
      (rankThreeLetter g hg) u] at hF5
  simp only [← mk_back_emb_eq_wordEval] at hF5
  have hP : ((φL (f⁻¹ * φ f) : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r)) =
      ((φL f⁻¹ : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r)) *
        CharacteristicSteps.theta p hw x hF (m + v + r) φL hφL φ ((φL f : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r)) := by
    rw [CharacteristicSteps.theta_comp p hw x hF _ φL hφL φ hφc f, map_mul, Units.val_mul]
  have hYU : ((φL f⁻¹ : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r)) *
      ((φL f : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r)) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hF4 := hA1 _ _ hX
  rw [map_sub] at hF4
  have hF7 := mul_mem hZ (hA1 _ _ hXm)
  have hder : (normalFormDerivation p r g (by omega) κ M) (sg m f) = (wordNormalFormHom p r g (by omega) κ) ((s3leib M) (sg m f)) := rfl
  rw [hder]
  refine mem_wordWeightFiltration_of_mk_adapted_eq_zero hA p hp g hg κ hκ w hw (m + v + r) _ ?_ ?_
  · intro l hl
    rcases Finset.mem_union.mp (Finsupp.support_sub hl) with h | h
    · exact support_normal_of_mem_rankThreeSymbolSubgroup (by omega) hh.1 l h
    · rcases Finset.mem_union.mp (Finsupp.support_add h) with h' | h'
      · exact (hN'.2.1 _).1 l (Finsupp.support_smul h')
      · exact normal_of_mem_support_wordBracket_rankThreeLetter hg u (support_normal_of_mem_rankThreeSymbolSubgroup (by omega) hs.1) l (Finsupp.support_smul h')
  · rw [mk_symbolEmbedding_sub, wordCombToFreeAlgebra_add, wordCombToFreeAlgebra_smul, wordCombToFreeAlgebra_smul, map_add, map_add,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    refine eq_zero le_rfl ?_
    set Θ := CharacteristicSteps.theta p hw x hF (m + v + r) φL hφL φ
    set P := ((φL (f⁻¹ * φ f) : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r))
    set Y := ((φL f⁻¹ : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r))
    set U := ((φL f : (SurfaceWordRing p g w (m + v + r))ˣ) : SurfaceWordRing p g w (m + v + r))
    set Bt := SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (wordCombToFreeAlgebra (sg (m + v) (f⁻¹ * φ f))))
    set Bs := SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (wordCombToFreeAlgebra (sg m f)))
    set Lv := SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (wordCombToFreeAlgebra ((s3leib M) (sg m f))))
    set N := SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ
      (wordCombToFreeAlgebra ((wordNormalFormHom p r g (by omega) κ) ((s3leib M) (sg m f)))))
    set Av := SurfaceWordRing.mk p g w (m + v + r) (s3back p (m + v + r) g κ (wordCombToFreeAlgebra (wordBracket (rankThreeLetter g hg) u (sg m f))))
    have hC1 : P - Y * (Θ (U - 1) + 1) = 0 := by rw [hP, map_sub, map_one, sub_add_cancel, sub_self]
    have hC2 : Y * U - 1 = 0 := by rw [hYU, sub_self]
    have key : Bt - ((p : ℤ) ^ v • N + (p : ℤ) ^ j • Av) = -(P - 1 - Bt) +
        (Y - 1) * (Θ (U - 1) - (U - 1)) + ((Θ (U - 1) - Θ Bs) - (U - 1 - Bs)) +
        (Θ Bs - Bs - ((p : ℤ) ^ v • Lv + (p : ℤ) ^ j • Av)) - (p : ℤ) ^ v • (N - Lv) +
        (P - Y * (Θ (U - 1) + 1)) + (Y * U - 1) := by
      simp only [smul_sub, smul_add, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul]
      abel
    rw [key, hC1, hC2, add_zero, add_zero]
    refine sub_mem (add_mem (add_mem (add_mem (neg_mem hH) (anti (by omega) hF7))
      (anti (by omega) hF4)) hF5) (anti (by omega) (smul_mem_weightIdeal_add (dvd_refl _) hF6))

end MagnusRankThree
end PadicSections
