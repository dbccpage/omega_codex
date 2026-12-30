import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.Statements
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.WordEvaluation
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.DigitSymbolsAdditive
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.Main
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AutomorphismPowers.LetterSubstitution
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AutomorphismPowers.GeneratorWeight

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceMagnusMaps

theorem add_sub_mul_le_add_two_sub (w n r : ℕ) (hwr : r + 1 ≤ w) (L : ℕ) (hL : ¬ L ≤ 1) :
    w + n + r - L * w ≤ n + 2 - L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have h1 : k ≤ k * w := Nat.le_mul_of_pos_right k (by omega)
  have h2 : (k + 2) * w = k * w + 2 * w := by ring
  omega

theorem s3actS4 : RaisingAutPowers := by
  intro p _ hp g hg F _ _ x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφ hstep n a
  have hw : 1 ≤ w := by omega
  have hg1 : 1 ≤ g := by omega
  have hpr : p.Prime := Fact.out
  obtain ⟨ρ, hρ⟩ := exists_good p hw x hF (w + n + r)
  have hm := pow_prime_pow_move_sub_one_mem p hw x hF (w + n + r) ρ hρ φ hφ hstep (gen a) n
  generalize (gen a)⁻¹ * (φ ^ p ^ n) (gen a) = h at hm ⊢
  have hA : h ∈ SurfaceMagnusStep p g w x (w + n) :=
    mem_step_of_sub_one_mem p hw x hF (w + n + r) ρ hρ (w + n) (by omega) h (anti (by omega) hm.1)
  refine ⟨hA, ?_⟩
  obtain ⟨hsP, -, hsρ⟩ := hsg (w + n) (by omega) h hA
  have hE := hsρ ρ hρ.1 hρ.2
  generalize sg (w + n) h = s at hsP hE ⊢
  obtain ⟨P, hP, hPe⟩ := hm.2
  have hQ := unitWeightIdeal_toAdaptedLetters p g (w + n + r) κ hP
  obtain ⟨t, ht, htd⟩ := exists_wordComb_of_unitWeightIdeal p _ hQ
  have hEt : SurfaceWordRing.mk p g w (w + n + r) (s3back p (w + n + r) g κ (wordCombToFreeAlgebra t)) =
      SurfaceWordRing.mk p g w (w + n + r) (s3back p (w + n + r) g κ (wordCombToFreeAlgebra s)) := by
    rw [ht, back_sig p g w (w + n + r) (w + n + r) le_rfl κ P, hPe, hE, add_sub_cancel_left]
  have ht2 : t - t.filter (fun l => l.length ≤ 1) ∈ WordWeightFiltration p (fun _ : SL g => w) (w + n + r) := by
    intro l
    rw [Finsupp.sub_apply, Finsupp.filter_apply]
    split_ifs with hl
    · rw [sub_self]; exact dvd_zero _
    · rw [sub_zero]
      refine dvd_trans (pow_dvd_pow _ ?_) (htd l)
      have hw' : listWeight (fun _ : SL g => w) l = l.length * w := by
        simp [listWeight, List.map_const', List.sum_replicate]
      rw [hw']
      exact add_sub_mul_le_add_two_sub w n r hwr _ hl
  have hE2 := eq_zero le_rfl (mk_adapted_mem_weightIdeal_of_mem_filtration p (w + n + r) g w (w + n + r) κ ht2)
  rw [wordCombToFreeAlgebra_sub, map_sub, map_sub, hEt, sub_eq_zero] at hE2
  have hdiff : SurfaceWordRing.mk p g w (w + n + r) (s3back p (w + n + r) g κ
      (wordCombToFreeAlgebra (s - t.filter (fun l => l.length ≤ 1)))) = 0 := by
    rw [wordCombToFreeAlgebra_sub, map_sub, map_sub, ← hE2, sub_self]
  have hnorm : ∀ l ∈ (s - t.filter (fun l => l.length ≤ 1)).support, SNormal hg1 l := by
    intro l hl
    by_cases hlen : l.length ≤ 1
    · match l, hlen with
      | [], _ => trivial
      | [_], _ => trivial
    · refine normal_of_mem_rankThreeSymbolSubgroup hg1 hsP l (Finsupp.mem_support_iff.mpr fun h0 => ?_)
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.filter_apply, if_neg hlen, h0,
        sub_zero] at hl
      exact hl rfl
  have hfil := ((adaptedNormalWords_holds p hp g hg κ hκ w (w + n + r) (w + n + r) hw le_rfl).2 _ hnorm).1 hdiff
  have hs0 : s [] = 0 := ((mem_rankThreeSymbolSubgroup_iff hg1 s).mp hsP).1.2
  intro l
  rw [Finsupp.sub_apply, wordLengthPart, Finsupp.filter_apply]
  split_ifs with h1
  · rw [sub_self]; exact dvd_zero _
  · rw [sub_zero]
    by_cases hlen : l.length ≤ 1
    · have : l = [] := by
        match l, hlen, h1 with
        | [], _, _ => rfl
        | [_], _, h1 => exact absurd rfl h1
      rw [this, hs0]; exact dvd_zero _
    · have := hfil l
      rwa [Finsupp.sub_apply, Finsupp.filter_apply, if_neg hlen, sub_zero] at this

end MagnusRankThree
end PadicSections
