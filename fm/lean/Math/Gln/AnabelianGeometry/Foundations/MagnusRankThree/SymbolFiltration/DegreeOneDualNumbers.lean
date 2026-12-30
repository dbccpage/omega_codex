import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.Abelianisation

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration MagnusFiltration.SurfaceMagnusMaps TrivSqZeroExt

theorem sum_padicIntRepresentative_smul_toZModPow (p : ℕ) [Fact p.Prime] {g K N : ℕ} (hKN : K ≤ N)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a j : SL g) :
    ∑ i, padicIntRepresentative p N (κ.symm (Pi.single j 1) i) • PadicInt.toZModPow K (κ (Pi.single i 1) a) =
      if j = a then 1 else 0 := by
  simp only [zsmul_eq_mul, cast_padicIntRepresentative_of_le p hKN, ← map_mul, ← map_sum]
  rw [← linearEquiv_apply_eq_sum_single, LinearEquiv.apply_symm_apply, Pi.single_apply]
  by_cases h : j = a
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, map_zero]

theorem lift_inr_fromAdaptedLetters_iota (p : ℕ) [Fact p.Prime] {g K N : ℕ}
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (σ : SL g → ZMod (p ^ K)) (j : SL g) :
    FreeAlgebra.lift ℤ (fun j => (inr (σ j) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K))))
      (s3back p N g κ (FreeAlgebra.ι ℤ j)) =
      inr (∑ i, padicIntRepresentative p N (κ.symm (Pi.single j 1) i) • σ i) := by
  rw [s3back, FreeAlgebra.lift_ι_apply, map_sum, inr_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, FreeAlgebra.lift_ι_apply, inr_smul]

theorem snd_lift_inr_fromAdaptedLetters_word (p : ℕ) [Fact p.Prime] {g K N : ℕ} (hKN : K ≤ N)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a : SL g) (l : List (SL g)) :
    (FreeAlgebra.lift ℤ (fun j => (inr (PadicInt.toZModPow K (κ (Pi.single j 1) a)) :
      TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K))))
      (s3back p N g κ (freeAlgebraWord l))).snd = if l = [a] then 1 else 0 := by
  rcases l with _ | ⟨b, l⟩
  · simp [freeAlgebraWord]
  · unfold freeAlgebraWord
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    have hm : ∀ j ∈ b :: l, ((⇑(FreeAlgebra.lift ℤ (fun j => (inr (PadicInt.toZModPow K
        (κ (Pi.single j 1) a)) : TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K))))) ∘
        ⇑(s3back p N g κ)) ∘ FreeAlgebra.ι ℤ) j =
        (fun j => (inr (∑ i, padicIntRepresentative p N (κ.symm (Pi.single j 1) i) •
          PadicInt.toZModPow K (κ (Pi.single i 1) a)) :
          TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K)))) j := by
      intro j _
      simp only [Function.comp_apply]
      exact lift_inr_fromAdaptedLetters_iota p κ _ j
    rw [List.map_congr_left hm, prod_map_inr_cons, snd_inr]
    split_ifs with h1 h2 h2
    · subst h1; rw [sum_padicIntRepresentative_smul_toZModPow p hKN]; simp at h2; rw [if_pos h2]
    · subst h1; simp at h2; rw [sum_padicIntRepresentative_smul_toZModPow p hKN, if_neg h2]
    · simp at h2
      exact absurd h2.2 h1
    · rfl

theorem snd_lift_inr_fromAdaptedLetters_wordComb (p : ℕ) [Fact p.Prime] {g K N : ℕ} (hKN : K ≤ N)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a : SL g) (s : IntWordComb (SL g)) :
    (FreeAlgebra.lift ℤ (fun j => (inr (PadicInt.toZModPow K (κ (Pi.single j 1) a)) :
      TrivSqZeroExt (ZMod (p ^ K)) (ZMod (p ^ K))))
      (s3back p N g κ (wordCombToFreeAlgebra s))).snd = ((s [a] : ℤ) : ZMod (p ^ K)) := by
  induction s using Finsupp.induction_linear with
  | zero => simp [wordCombToFreeAlgebra]
  | add s t hs ht =>
    rw [wordCombToFreeAlgebra_add, map_add, map_add, snd_add, hs, ht, Finsupp.add_apply, Int.cast_add]
  | single l c =>
    rw [wordCombToFreeAlgebra_single, map_zsmul, map_zsmul, snd_smul, snd_lift_inr_fromAdaptedLetters_word p hKN, Finsupp.single_apply]
    split_ifs <;> simp

end MagnusRankThree
end PadicSections
