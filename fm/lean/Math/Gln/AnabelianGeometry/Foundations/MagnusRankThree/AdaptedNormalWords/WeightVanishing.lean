import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.Rewriting

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable {X Y : Type}

theorem filt_finset_sum {L : ℕ} {ι : Type} (t : Finset ι) (f : ι → FreeAlgebra ℤ X)
    (h : ∀ i ∈ t, WordCoefficientFiltration.Filt L (f i)) : WordCoefficientFiltration.Filt L (∑ i ∈ t, f i) := fun e he => by
  rw [WordCoefficientFiltration.wordCoeff_sum₃]; exact Finset.sum_eq_zero fun i hi => h i hi e he

theorem filt_zsmul {L : ℕ} (r : ℤ) {c : FreeAlgebra ℤ X} (h : WordCoefficientFiltration.Filt L c) :
    WordCoefficientFiltration.Filt L (r • c) := fun e he => by rw [WordCoefficientFiltration.wordCoeff_smul₄, h e he, mul_zero]

theorem filt_word (ψ : FreeAlgebra ℤ X →ₐ[ℤ] FreeAlgebra ℤ Y)
    (hψ : ∀ a, WordCoefficientFiltration.Filt 1 (ψ (FreeAlgebra.ι ℤ a))) :
    ∀ l : List X, WordCoefficientFiltration.Filt l.length (ψ (freeAlgebraWord l))
  | [] => WordCoefficientFiltration.Filt_zero_level _
  | a :: l => by
    rw [WordCoefficientFiltration.freeAlgebraWord_cons₂, map_mul, List.length_cons, Nat.add_comm]
    exact WordCoefficientFiltration.Filt_mul (hψ a) (filt_word ψ hψ l)
end

theorem back_iota (p N g : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a : SL g) :
    s3back p N g κ (FreeAlgebra.ι ℤ a) =
      ∑ i, padicIntRepresentative p N (κ.symm (Pi.single a 1) i) • FreeAlgebra.ι ℤ i := by
  simp [s3back]

theorem back_filt (p N g : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (l : List (SL g)) :
    WordCoefficientFiltration.Filt l.length (s3back p N g κ (freeAlgebraWord l)) := by
  refine filt_word _ (fun a => ?_) l
  rw [back_iota]
  exact filt_finset_sum _ _ fun i _ => filt_zsmul _ (WordCoefficientFiltration.Filt_iota i)

section
variable (p g w n : ℕ)

theorem mk_pow_mul_freeAlgebraWord_eq_zero (k : ℕ) (e : List (SL g)) (h : n ≤ k + w * e.length) :
    SurfaceWordRing.mk p g w n ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) = 0 := by
  have : RingQuot.mkRingHom (SurfaceTruncRel p g w n) ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) =
      RingQuot.mkRingHom (SurfaceTruncRel p g w n) 0 :=
    RingQuot.mkRingHom_rel (show SurfaceTruncRel p g w n _ 0 from Or.inl ⟨rfl, k, e, h, rfl⟩)
  rw [map_zero] at this
  exact this

theorem mk_pow_smul_freeAlgebraWord_eq_zero (k : ℕ) (e : List (SL g)) (h : n ≤ k + w * e.length) :
    SurfaceWordRing.mk p g w n (((p : ℤ) ^ k) • freeAlgebraWord e) = 0 := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]; exact mk_pow_mul_freeAlgebraWord_eq_zero p g w n k e h

theorem kill_word (e : List (SL g)) (h : n ≤ w * e.length) :
    SurfaceWordRing.mk p g w n (freeAlgebraWord e) = 0 := by
  have := mk_pow_mul_freeAlgebraWord_eq_zero p g w n 0 e (by omega)
  rwa [pow_zero, one_mul] at this

theorem kill_p : SurfaceWordRing.mk p g w n ((p : FreeAlgebra ℤ (SL g)) ^ n) = 0 := by
  have := mk_pow_mul_freeAlgebraWord_eq_zero p g w n n [] (by omega)
  rwa [WordCoefficientFiltration.freeAlgebraWord_nil, mul_one] at this

theorem surfaceRing_mk_prime_pow_smul_eq_zero (N : ℕ) (hN : n ≤ N) (x : FreeAlgebra ℤ (SL g)) :
    SurfaceWordRing.mk p g w n (((p : ℤ) ^ N) • x) = 0 := by
  rw [zsmul_eq_mul, map_mul, Int.cast_pow, Int.cast_natCast,
    show N = n + (N - n) by omega, pow_add, map_mul, kill_p, zero_mul, zero_mul]

theorem mk_pow_smul_eq_zero_of_filt (j L : ℕ) (c : FreeAlgebra ℤ (SL g)) (hc : WordCoefficientFiltration.Filt L c)
    (h : n ≤ j + w * L) : SurfaceWordRing.mk p g w n (((p : ℤ) ^ j) • c) = 0 := by
  rw [WordCoefficientFiltration.decomp c, Finset.smul_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hL : L ≤ m.toList.length := by
    by_contra h'; exact WordCoefficientFiltration.mem_supp hm (hc _ (by omega))
  rw [smul_comm, map_zsmul,
    mk_pow_smul_freeAlgebraWord_eq_zero p g w n j _ (le_trans h (by have := Nat.mul_le_mul_left w hL; omega)), smul_zero]

theorem mk_adapted_eq_zero_of_mem_wordWeightFiltration (N : ℕ) [Fact p.Prime] (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (s : IntWordComb (SL g)) (hs : s ∈ WordWeightFiltration p (fun _ : SL g => w) n) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) = 0 := by
  rw [wordCombToFreeAlgebra, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  obtain ⟨t, ht⟩ := hs l
  have hw : listWeight (fun _ : SL g => w) l = w * l.length := by simp [listWeight, mul_comm]
  rw [map_zsmul, ht, mul_comm, ← smul_smul, map_zsmul, hw,
    mk_pow_smul_eq_zero_of_filt p g w n _ _ _ (back_filt p N g κ l) (by omega), smul_zero]

end

end MagnusRankThree
end PadicSections
