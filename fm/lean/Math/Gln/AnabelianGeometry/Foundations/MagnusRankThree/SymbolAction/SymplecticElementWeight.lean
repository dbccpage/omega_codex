import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.WordEvaluation
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.Surjectivity

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.LetterRaisingWeights

theorem mk_freeAlgebraWord_mem_weightIdeal (p g w n : ℕ) (e : List (SL g)) :
    SurfaceWordRing.mk p g w n (freeAlgebraWord e) ∈ J p g w n (w * e.length) := by
  have h := list_mem (fun i => SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) (fun i => X_mem p g w n i) e
  rw [freeAlgebraWord, map_list_prod, List.map_map]; exact h

theorem mk_mem_weightIdeal_of_filt (p g w n : ℕ) {L : ℕ} {c : FreeAlgebra ℤ (SL g)} (hc : WordCoefficientFiltration.Filt L c) :
    SurfaceWordRing.mk p g w n c ∈ J p g w n (w * L) := by
  rw [WordCoefficientFiltration.decomp c, map_sum]
  refine AddSubgroup.sum_mem _ fun m _ => ?_
  rw [map_zsmul]
  by_cases hm : m.toList.length < L
  · rw [hc _ hm, zero_smul]; exact zero_mem _
  · exact AddSubgroup.zsmul_mem _ (anti (Nat.mul_le_mul_left w (by omega))
      (mk_freeAlgebraWord_mem_weightIdeal p g w n m.toList)) _

theorem mk_adaptedSymplecticElement_mem_J (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 3 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
    (w n N r : ℕ) (hw : r + 1 ≤ w) (hnN : n ≤ N) (hrN : r ≤ N) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (adaptedSymplecticElement p r g (by omega) κ)) ∈ J p g w n (2 * w + r) := by
  obtain ⟨ρ, hρ, h0⟩ := exists_filt_three_mk_adaptedSymplecticElement_add p g hg κ hκ w n N (by omega) hnN
  rw [map_add, map_add] at h0
  have h0' := eq_neg_of_add_eq_zero_left h0
  have e1 : adaptedSymplecticElement p r g (by omega) κ = adaptedSymplecticElement p N g (by omega) κ +
      (adaptedSymplecticElement p r g (by omega) κ - adaptedSymplecticElement p N g (by omega) κ) := by abel
  rw [e1, map_add, map_add, h0']
  refine add_mem (neg_mem ?_) ?_
  · have := mk_mem_weightIdeal_of_filt p g w n (filt_map_of_filt_iota _ (filt_one_fromAdaptedLetters_iota p g κ N) 3 ρ hρ)
    exact anti (by omega) this
  · have e2 : adaptedSymplecticElement p r g (by omega) κ - adaptedSymplecticElement p N g (by omega) κ =
        ∑ a : SL g, ∑ b : SL g, ((if a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩ then 0 else
          padicIntRepresentative p r (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
            κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b))) -
          (if a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩ then 0 else
          padicIntRepresentative p N (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
            κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b)))) •
          (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) := by
      unfold adaptedSymplecticElement
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sub_smul]
    rw [e2]
    simp only [map_sum]
    refine AddSubgroup.sum_mem _ fun a _ => AddSubgroup.sum_mem _ fun b _ => ?_
    rw [map_zsmul, map_zsmul, map_mul, map_mul]
    have hd : (p : ℤ) ^ r ∣ ((if a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩ then 0 else
          padicIntRepresentative p r (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
            κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b))) -
          (if a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩ then 0 else
          padicIntRepresentative p N (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
            κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b)))) := by
      split_ifs
      · simp
      · exact rep_dvd p le_rfl hrN _
    have := smul_mem_weightIdeal_add hd (mul_mem (backι_mem p N g w n κ a)
      (backι_mem p N g w n κ b))
    exact anti (by omega) this

end MagnusRankThree
end PadicSections
