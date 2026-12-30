import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.SymplecticElement

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

theorem filt_map_of_filt_iota {X Y : Type} (ψ : FreeAlgebra ℤ X →ₐ[ℤ] FreeAlgebra ℤ Y)
    (hψ : ∀ a, WordCoefficientFiltration.Filt 1 (ψ (FreeAlgebra.ι ℤ a))) (L : ℕ) (c : FreeAlgebra ℤ X)
    (hc : WordCoefficientFiltration.Filt L c) : WordCoefficientFiltration.Filt L (ψ c) := by
  rw [WordCoefficientFiltration.decomp c, map_sum]
  refine filt_finset_sum _ _ fun m hm => ?_
  rw [map_zsmul]
  refine filt_zsmul _ (WordCoefficientFiltration.Filt_mono (filt_word ψ hψ m.toList) ?_)
  by_contra h'; exact WordCoefficientFiltration.mem_supp hm (hc _ (by omega))

theorem adaptedSymplecticElement_filt_two (p N g : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) : WordCoefficientFiltration.Filt 2 (adaptedSymplecticElement p N g hg κ) := by
  have hm : ∀ a b : SL g, WordCoefficientFiltration.Filt 2 (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) := fun a b =>
    WordCoefficientFiltration.Filt_mul (WordCoefficientFiltration.Filt_iota a) (WordCoefficientFiltration.Filt_iota b)
  refine WordCoefficientFiltration.Filt_add (WordCoefficientFiltration.Filt_sub (hm _ _) (hm _ _)) ?_
  exact filt_finset_sum _ _ fun a _ => filt_finset_sum _ _ fun b _ =>
    filt_zsmul _ (hm a b)

section
variable (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 3 ≤ g)
  (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (hκ : S2Adapted p g (by omega) κ)
  (w n N : ℕ) (hw : 1 ≤ w) (hnN : n ≤ N)

theorem sig_filt : ∀ a : SL g, WordCoefficientFiltration.Filt 1 (ToAdaptedLetters p g N κ (FreeAlgebra.ι ℤ a)) := by
  intro a
  rw [sig_iota]
  exact filt_finset_sum _ _ fun i _ => filt_zsmul _ (WordCoefficientFiltration.Filt_iota i)

theorem filt_one_fromAdaptedLetters_iota : ∀ a : SL g, WordCoefficientFiltration.Filt 1 (s3back p N g κ (FreeAlgebra.ι ℤ a)) := by
  intro a
  rw [back_iota]
  exact filt_finset_sum _ _ fun i _ => filt_zsmul _ (WordCoefficientFiltration.Filt_iota i)

theorem mk_fromAdaptedLetters_eq_zero_of_filt (L : ℕ) (c : FreeAlgebra ℤ (SL g)) (hc : WordCoefficientFiltration.Filt L c) (h : n ≤ w * L) :
    SurfaceWordRing.mk p g w n (s3back p N g κ c) = 0 := by
  have := mk_pow_smul_eq_zero_of_filt p g w n 0 L _
    (filt_map_of_filt_iota _ (filt_one_fromAdaptedLetters_iota p g κ N) L c hc) (by omega)
  rwa [pow_zero, one_smul] at this

include hκ hw hnN in
theorem exists_filt_three_mk_adaptedSymplecticElement_add : ∃ ρ : FreeAlgebra ℤ (SL g), WordCoefficientFiltration.Filt 3 ρ ∧
    SurfaceWordRing.mk p g w n (s3back p N g κ (adaptedSymplecticElement p N g (by omega) κ + ρ)) = 0 := by
  by_cases hn : 3 ≤ n
  · refine ⟨ToAdaptedLetters p g N κ (truncatedSurfaceRelator g n - 1 - standardSymplecticElement ℤ g),
      filt_map_of_filt_iota _ (sig_filt p g κ N) 3 _ (filt_three_relator_sub_symplecticElement g n hn), ?_⟩
    have h1 : SurfaceWordRing.mk p g w n (truncatedSurfaceRelator g n) = 1 := by
      have : RingQuot.mkRingHom (SurfaceTruncRel p g w n) (truncatedSurfaceRelator g n) = RingQuot.mkRingHom (SurfaceTruncRel p g w n) 1 :=
        RingQuot.mkRingHom_rel (show SurfaceTruncRel p g w n _ 1 from Or.inr ⟨rfl, rfl⟩)
      rw [map_one] at this; exact this
    rw [map_add, map_add, mk_adaptedSymplecticElement_eq_standard p g (by omega) κ hκ w n N hnN,
      back_sig p g w n N hnN, map_sub, map_sub, h1, map_one]
    abel
  · refine ⟨0, filt_zero_element 3, ?_⟩
    rw [add_zero]
    exact mk_fromAdaptedLetters_eq_zero_of_filt p g κ w n N 2 _ (adaptedSymplecticElement_filt_two p N g _ κ) (by omega)

noncomputable def FromAdaptedLettersHom : FreeAlgebra ℤ (SL g) →+* SurfaceWordRing p g w n :=
  (SurfaceWordRing.mk p g w n).comp (s3back p N g κ).toRingHom

theorem fromAdaptedLettersHom_apply (x : FreeAlgebra ℤ (SL g)) :
    FromAdaptedLettersHom p g κ w n N x = SurfaceWordRing.mk p g w n (s3back p N g κ x) := rfl

include hκ hw hnN in
theorem isLongNormalImage_adapted_word (e : List (SL g)) :
    IsLongNormalImage (g := g) (by omega) (FromAdaptedLettersHom p g κ w n N) e.length
      (FromAdaptedLettersHom p g κ w n N (freeAlgebraWord e)) := by
  obtain ⟨ρ, hρ, hφ⟩ := exists_filt_three_mk_adaptedSymplecticElement_add p g hg κ hκ w n N hw hnN
  exact isLongNormalImage_freeAlgebraWord (g := g) (by omega) (FromAdaptedLettersHom p g κ w n N)
    (fun a b => if a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩ then 0 else
      padicIntRepresentative p N (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
        κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b)))
    (fun a b h => if_pos h) ρ hρ hφ n
    (fun e he => mk_fromAdaptedLetters_eq_zero_of_filt p g κ w n N e.length _ (WordCoefficientFiltration.Filt_freeAlgebraWord e le_rfl)
      (le_trans he (Nat.le_mul_of_pos_left _ (by omega)))) e

include hκ hw hnN in
theorem exists_normal_mk_fromAdaptedLetters_eq (q : SurfaceWordRing p g w n) : ∃ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal (by omega) l) ∧
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) = q := by
  obtain ⟨x, rfl⟩ := RingQuot.mkRingHom_surjective (SurfaceTruncRel p g w n) q
  have hg0 : IsLongNormalImage (g := g) (by omega) (FromAdaptedLettersHom p g κ w n N) 0
      (FromAdaptedLettersHom p g κ w n N (ToAdaptedLetters p g N κ x)) := by
    rw [WordCoefficientFiltration.decomp (ToAdaptedLetters p g N κ x), map_sum]
    refine isLongNormalImage_sum _ _ _ _ fun m _ => ?_
    rw [map_zsmul]
    exact isLongNormalImage_smul _ _ _ (isLongNormalImage_mono _ _ (Nat.zero_le _)
      (isLongNormalImage_adapted_word p g hg κ hκ w n N hw hnN m.toList))
  obtain ⟨s, hs1, _, hs3⟩ := hg0
  exact ⟨s, hs1, hs3.trans (back_sig p g w n N hnN κ x)⟩

end

end MagnusRankThree
end PadicSections
