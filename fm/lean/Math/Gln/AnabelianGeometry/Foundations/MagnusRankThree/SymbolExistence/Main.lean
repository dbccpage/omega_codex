import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.Statements
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.NormalWordOfMultiset
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.SymbolSubgroup

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem wordCombEmbedding_sub {X : Type} (a b : IntWordComb X) : wordCombToFreeAlgebra (a - b) = wordCombToFreeAlgebra a - wordCombToFreeAlgebra b := by
  unfold wordCombToFreeAlgebra
  rw [Finsupp.sum_sub_index (fun _ c1 c2 => sub_smul c1 c2 _)]

theorem rankThreeSymbolExists_of_dvd_of_coeff : StepAbelianizationDvd → StepSymbolCoeff → AdaptedNormalWords → RankThreeSymbolExists := by
  intro hDiv hCoef hAd p _ hp5 g hg F _ _ x hF ab hab hadd hx κ hκ w r hwr m hwm f hf
  have hw : 1 ≤ w := by omega
  have hg1 : 1 ≤ g := by omega
  have hN : m ≤ m + r := Nat.le_add_right m r
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := SurfaceMagnusMaps.exists_good p hw x hF (m + r)
  obtain ⟨s₀, hs₀n, hs₀⟩ := (hAd p hp5 g hg κ hκ w (m + r) (m + r) hw le_rfl).1
    (((φ f : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) - 1)
  have hs₀m : s₀ ∈ WordWeightFiltration p (fun _ : SL g => w) m := by
    refine ((hAd p hp5 g hg κ hκ w m (m + r) hw hN).2 s₀ hs₀n).1 ?_
    have hd : SurfaceMagnusMaps.down p g hw hN φ f = 1 := by
      have h1 := SurfaceMagnusMaps.step_eq p x hF m _ (SurfaceMagnusMaps.down_good p hw hN x φ hφ)
      rw [h1] at hf
      exact MonoidHom.mem_ker.mp hf
    rw [← SurfaceWordRingMaps.proj_mk p g hw hN, hs₀, map_sub, map_one, ← SurfaceMagnusMaps.down_val p g hw hN φ f, hd,
      Units.val_one, sub_self]
  have hdiv := hDiv p hp5 g F x hF ab hab hadd hx w m hw hwm f hf
  have hco := hCoef p hp5 g F x hF ab hab hadd hx κ w r m hwr hwm φ hφ f hdiv s₀ hs₀
  obtain ⟨h, hh⟩ : ∃ h : Multiset (SL g) →₀ ℤ, h =
      (Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g))) s₀).filter
        (fun μ => Multiset.card μ ≠ 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : IntWordComb (SL g), t = Finsupp.mapDomain (NormalWordMaps.nu hg1) h := ⟨_, rfl⟩
  have ht_apply : ∀ l, t l = if NormalWordMaps.nu hg1 (l : Multiset (SL g)) = l then h l else 0 :=
    fun l => by rw [ht]; exact NormalWordMaps.nu_apply hg1 h l
  have hct : Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g))) t = h := by
    rw [ht]; exact NormalWordMaps.coe_nu_map hg1 h
  have htn : ∀ l ∈ t.support, SNormal (by omega : 1 ≤ g) l := by
    intro l hl
    rw [Finsupp.mem_support_iff, ht_apply] at hl
    split_ifs at hl with he
    · rw [← he]; exact NormalWordMaps.nu_normal hg1 _
    · exact absurd rfl hl
  have htF : t ∈ WordWeightFiltration p (fun _ : SL g => w) (m + r) := by
    show ∀ l, (p : ℤ) ^ (m + r - listWeight (fun _ : SL g => w) l) ∣ t l
    intro l
    rw [ht_apply, NormalWordMaps.wt_const]
    split_ifs with he
    · rw [hh, Finsupp.filter_apply]
      split_ifs with hc
      · have := hco (l : Multiset (SL g)) hc
        rwa [Multiset.coe_card] at this
      · exact dvd_zero _
    · exact dvd_zero _
  have htz : SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra t)) = 0 :=
    ((hAd p hp5 g hg κ hκ w (m + r) (m + r) hw le_rfl).2 t htn).2 htF
  have hs₀z : ∀ l, ¬ SNormal (by omega : 1 ≤ g) l → s₀ l = 0 := fun l hl => by
    by_contra hne; exact hl (hs₀n l (Finsupp.mem_support_iff.2 hne))
  have htz' : ∀ l, ¬ SNormal (by omega : 1 ≤ g) l → t l = 0 := fun l hl => by
    by_contra hne; exact hl (htn l (Finsupp.mem_support_iff.2 hne))
  refine ⟨s₀ - t, ?_, ?_, ?_⟩
  · rw [mem_rankThreeSymbolSubgroup_iff]
    refine ⟨⟨fun l hl => ?_, ?_⟩, fun d hd => ?_⟩
    · rw [Finsupp.sub_apply, hs₀z l hl, htz' l hl, sub_zero]
    · rw [Finsupp.sub_apply, ← NormalWordMaps.fib_zero s₀, ← NormalWordMaps.fib_zero t, hct, hh,
        Finsupp.filter_apply, if_pos (by simp), sub_self]
    · ext μ
      rw [NormalWordMaps.fib_filter, Finsupp.zero_apply]
      split_ifs with hc
      · rw [Finsupp.mapDomain_sub, Finsupp.sub_apply, hct, hh, Finsupp.filter_apply,
          if_pos (by omega), sub_self]
      · rfl
  · have htm : t ∈ WordWeightFiltration p (fun _ : SL g => w) m := fun l =>
      (pow_dvd_pow _ (Nat.sub_le_sub_right hN _)).trans (htF l)
    exact sub_mem hs₀m htm
  · intro φ' h1 h2
    have e := SurfaceMagnusMaps.unique p x hF (m + r) φ' φ ⟨h1, h2⟩ hφ
    rw [e, wordCombEmbedding_sub, map_sub, map_sub, hs₀, htz]
    abel

end MagnusRankThree
end PadicSections
