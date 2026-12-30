import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.WeightRaising
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.LeibnizBracket
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Main

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceWordRingMaps PadicSections.MagnusFiltration.SurfaceMagnusMaps

theorem s3actT : InducedEndLetterStep := by
  intro p _ hp g hg F _ _ x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφ v j u M hrv hvj
    hd L hL φL hφL
  have hw1 : 1 ≤ w := by omega
  have hv : ∀ a, (gen a)⁻¹ * φ (gen a) ∈ SurfaceMagnusStep p g w x (w + v) := fun a => (hd a).1
  have hR := inducedEndRaising_raise p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφ
    v hv L (by omega) φL hφL
  refine ⟨hR, fun a => ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β : SL g → SurfaceWordRing p g w L,
      ∀ b, β b = SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ b)) := ⟨_, fun _ => rfl⟩
  have hβf : (fun b => SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ b))) = β :=
    funext fun b => (hβ b).symm
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = CharacteristicSteps.theta p (by omega : 1 ≤ w) x hF L φL hφL φ := ⟨_, rfl⟩
  simp only [← hβ, ← hθ]
  rw [← hθ] at hR
  obtain ⟨hd1, hd2⟩ := hd a
  have hη := img p x hF L φL hφL (gen a)
  have hD1 := map_sub_one_mem_weightIdeal_of_mem_step p hw1 x hF (show w + v ≤ L by omega) φL hφL hd1
  have hS := sub_one_sub_symbol_mem_weightIdeal p hw1 (by omega : 1 ≤ g) κ x hF r (w + v) L hL φL hφL _ _
    (hsg (w + v) (by omega) _ hd1)
  have hT := mk_adapted_mem_weightIdeal_of_mem_filtration p L g w L κ hd2
  rw [mk_symbolEmbedding_sub] at hT
  have hBT : SurfaceWordRing.mk p g w L (s3back p L g κ (wordCombToFreeAlgebra ((p : ℤ) ^ v • normalFormDerivation p r g (by omega) κ M
      (Finsupp.single [a] 1) + (p : ℤ) ^ j • wordBracket (rankThreeLetter g hg) u (Finsupp.single [a] 1)))) =
      (p : ℤ) ^ v • ∑ b, M b a • β b +
        (p : ℤ) ^ j • ((∑ k, u k • β (rankThreeLetter g hg k)) * β a - β a * ∑ k, u k • β (rankThreeLetter g hg k)) := by
    rw [mk_back_emb_eq_wordEval, hβf, wordEval_add, wordEval_zsmul, wordEval_zsmul, v_ad,
      (rankThreeNormalForms_holds p hp g hg r w κ hκ).2.2.2.2.2.2.1 M a, wordEval_finset_sum]
    simp [wordEval_single]
  rw [hBT] at hT
  have hfa := mem_step_weight p (w := w) hw1 x hF (gen a)
  have s1 := sub_one_sub_symbol_mem_weightIdeal p hw1 (by omega : 1 ≤ g) κ x hF r w L (by omega) φL hφL _ _
    (hsg w le_rfl _ hfa)
  have s2 := mk_adapted_mem_weightIdeal_of_mem_filtration p L g w L κ
    (inducedEndRaising_gen p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg a)
  rw [mk_symbolEmbedding_sub] at s2
  have e0 : SurfaceWordRing.mk p g w L (s3back p L g κ (wordCombToFreeAlgebra (Finsupp.single [a] 1))) = β a := by
    rw [mk_back_emb_eq_wordEval, hβf, wordEval_single]; simp
  rw [e0] at s2
  have hηβ : ((φL (gen a) : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) - 1 - β a ∈ J p g w L (w + r) := by
    convert add_mem s1 s2 using 1; abel
  have hR' := hR (w + r) _ hηβ
  have hθη : θ (((φL (gen a) : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) - 1) =
      ((φL (gen a) : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) *
        ((φL ((gen a)⁻¹ * φ (gen a)) : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) - 1 := by
    rw [hθ, map_sub, map_one, CharacteristicSteps.theta_comp p hw1 x hF L φL hφL φ hφ, ← Units.val_mul,
      ← map_mul, mul_inv_cancel_left]
  have hm := anti (show w + v + r ≤ w + (w + v) by omega) (mul_mem hη hD1)
  have key := sub_mem (add_mem (add_mem hS hT) hm) (anti (le_of_eq (by omega)) hR')
  rw [map_sub θ (((φL (gen a) : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) - 1) (β a), hθη] at key
  convert key using 1
  noncomm_ring

end MagnusRankThree
end PadicSections
