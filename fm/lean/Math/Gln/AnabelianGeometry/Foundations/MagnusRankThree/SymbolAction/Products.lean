import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.RewritingInduction
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.SymbolSubgroup

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceWordRingMaps PadicSections.MagnusFiltration.SurfaceMagnusMaps

theorem support_normal_of_mem_rankThreeSymbolSubgroup {g : ℕ} (hg : 1 ≤ g) {s : IntWordComb (SL g)} (hs : s ∈ rankThreeSymbolSubgroup g hg) :
    ∀ l ∈ s.support, SNormal hg l := by
  intro l hl
  by_contra h
  exact (Finsupp.mem_support_iff.mp hl) (((mem_rankThreeSymbolSubgroup_iff hg s).1 hs).1.1 l h)

theorem sub_one_sub_symbol_mem_weightIdeal (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) {F : Type} [Group F] [TopologicalSpace F]
    (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (r m L : ℕ) (hL : m + r ≤ L)
    (φ : F →* (SurfaceWordRing p g w L)ˣ) (hφ : Good p g w x L φ) (f : F) (s : IntWordComb (SL g))
    (hs : IsSymbolModDigits p g w r hg κ x m f s) :
    ((φ f : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) - 1 - SurfaceWordRing.mk p g w L (s3back p L g κ (wordCombToFreeAlgebra s)) ∈
      J p g w L (m + r) := by
  have := hF.prop.grp
  have hd := down_good p hw hL x φ hφ
  have h1 := hs.2.2 (down p g hw hL φ) hd.1 hd.2
  rw [down_val] at h1
  have key : proj p g hw hL (((φ f : (SurfaceWordRing p g w L)ˣ) : SurfaceWordRing p g w L) - 1 -
      SurfaceWordRing.mk p g w L (s3back p L g κ (wordCombToFreeAlgebra s))) = proj p g hw hL 0 := by
    rw [map_sub, map_sub, h1, map_one, proj_mk, map_zero, add_sub_cancel_left]
    exact eq_zero (by omega) (B_sub p g w (m + r) (le_refl _) hL κ hs.2.1)
  have := proj_ker p g hw hL _ _ key
  rwa [sub_zero] at this

noncomputable def WordConcatProduct {X : Type} (s s' : IntWordComb X) : IntWordComb X :=
  Finsupp.sum s fun l c => Finsupp.sum s' fun l' c' => Finsupp.single (l ++ l') (c * c')

theorem wordCombToFreeAlgebra_wordConcatProduct {X : Type} (s s' : IntWordComb X) :
    wordCombToFreeAlgebra (WordConcatProduct s s') = wordCombToFreeAlgebra s * wordCombToFreeAlgebra s' := by
  rw [wordCombToFreeAlgebra_eq_linearCombination, wordCombToFreeAlgebra_eq_linearCombination, wordCombToFreeAlgebra_eq_linearCombination, WordConcatProduct, map_finsuppSum]
  simp_rw [map_finsuppSum, Finsupp.linearCombination_single]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  simp_rw [Finsupp.mul_sum, smul_mul_smul_comm, ← freeAlgebraWord_append]

theorem wordConcatProduct_mem_wordWeightFiltration (p : ℕ) {X : Type} (w : ℕ) {m m' : ℕ} {s s' : IntWordComb X}
    (hs : s ∈ WordWeightFiltration p (fun _ => w) m) (hs' : s' ∈ WordWeightFiltration p (fun _ => w) m') :
    WordConcatProduct s s' ∈ WordWeightFiltration p (fun _ => w) (m + m') := by
  classical
  unfold WordConcatProduct Finsupp.sum
  refine AddSubgroup.sum_mem _ fun l _ => AddSubgroup.sum_mem _ fun l' _ => ?_
  intro v
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h
    have h1 := hs l
    have h2 := hs' l'
    rw [listWeight_const] at h1 h2 ⊢
    rw [List.length_append]
    refine dvd_trans (pow_dvd_pow _ ?_) (pow_add (p : ℤ) _ _ ▸ mul_dvd_mul h1 h2)
    rw [Nat.add_mul]
    generalize l.length * w = A; generalize l'.length * w = B; omega
  · exact dvd_zero _

theorem mem_wordWeightFiltration_of_mk_adapted_eq_zero (hA : AdaptedNormalWords) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w : ℕ) (hw : 1 ≤ w) (L : ℕ) (D : IntWordComb (SL g)) (hD : ∀ l ∈ D.support, SNormal (by omega) l)
    (h0 : SurfaceWordRing.mk p g w L (s3back p L g κ (wordCombToFreeAlgebra D)) = 0) : D ∈ WordWeightFiltration p (fun _ => w) L :=
  ((hA p hp g hg κ hκ w L L hw le_rfl).2 D hD).1 h0

theorem mk_symbolEmbedding_sub (p N g w n : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (s s' : IntWordComb (SL g)) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra (s - s'))) =
      SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) - SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s')) := by
  rw [wordCombToFreeAlgebra_sub, map_sub, map_sub]

end MagnusRankThree
end PadicSections
