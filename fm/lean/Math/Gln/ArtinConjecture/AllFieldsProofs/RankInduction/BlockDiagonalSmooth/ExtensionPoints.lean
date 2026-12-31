import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.Blocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Matrix Finset

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n b : ℕ}

section
variable {R : Type} [CommRing R] [IsLocalRing R] (t : Fin n → R) {y : Mat n R}

theorem res_map (hy : ∀ i k, (y - 1) i k ∈ maximalIdeal R) : y.map (Ideal.Quotient.mk (maximalIdeal R)) = 1 := by
  ext i k
  have := Ideal.Quotient.eq.2 (by simpa using hy i k : y i k - (1 : Mat n R) i k ∈ maximalIdeal R)
  rcases eq_or_ne i k with rfl | h
  · simpa using this
  · simpa [one_apply_ne h] using this

theorem res_minor (hy : ∀ i k, (y - 1) i k ∈ maximalIdeal R) (j : Fin n) : minor t j y - 1 ∈ maximalIdeal R := by
  rw [← Ideal.Quotient.eq, map_one, map_minor, res_map hy, minor_one]
theorem res_det (hy : ∀ i k, (y - 1) i k ∈ maximalIdeal R) : (toMat t y).det - 1 ∈ maximalIdeal R := by
  rw [← Ideal.Quotient.eq, map_one, RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, res_map hy, toMat_one, det_one]
theorem unit_res {x : R} (hx : x - 1 ∈ maximalIdeal R) : IsUnit x := by
  by_contra c
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem (show x ∈ maximalIdeal R from c) hx))
theorem res_dprod {d : Fin (n + 1) → R} (hd : ∀ i, d i - 1 ∈ maximalIdeal R) (j : Fin n) : dprod j d - 1 ∈ maximalIdeal R := by
  rw [← Ideal.Quotient.eq, map_one, dprod, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [← map_one (Ideal.Quotient.mk (maximalIdeal R)), Ideal.Quotient.eq]; exact hd _
end

theorem map_dprod {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (d : Fin (n + 1) → R) (j : Fin n) :
    f (dprod j d) = dprod j (f ∘ d) := by simp [dprod]

theorem sh_val (h : b + 2 * D.b ≤ n) (i : Fin (2 * D.b + 1)) : (sh b i : Fin (n + 1)).1 = b + i := by
  simp [sh, Fin.ofNat, Nat.mod_eq_of_lt (show b + i.1 < n + 1 by omega)]
theorem sh_inj (h : b + 2 * D.b ≤ n) : Function.Injective (sh b : Fin (2 * D.b + 1) → Fin (n + 1)) := fun i k e => by
  have := congrArg Fin.val e; rw [sh_val h, sh_val h] at this; exact Fin.ext (by omega)
theorem isInsideBlock_shift (h : b + 2 * D.b ≤ n) (v : DistinguishedWildPrimes D) (i : Fin (2 * D.b + 1)) : IsInsideBlock D b v.1 (sh b i : Fin (n + 1)).1 := by
  rw [sh_val h]; exact ⟨v.2, by omega, by omega⟩
theorem exists_sh (h : b + 2 * D.b ≤ n) {v : WildPrime D.K} {i : Fin (n + 1)} (hi : IsInsideBlock D b v i) :
    ∃ i' : Fin (2 * D.b + 1), sh b i' = i :=
  ⟨⟨i.1 - b, by have := hi.2.2; omega⟩, Fin.ext (by rw [sh_val h]; have := hi.2.1; simp; omega)⟩

structure Shape {R A : Type} [CommRing R] [CommRing A] (b : ℕ) (Zt : Set ℕ) (P : Loc D.K n R) (cA : A →+* R) (Bk : Blk D A) : Prop where
  w : P.w = cA Bk.w
  δ : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin (2 * D.b + 1)), P.δ v.1 g (sh b i) = cA (Bk.δ v g i)
  c : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k : Fin (2 * D.b + 1)),
    W P.t (up v.1.1) (sh b i) (sh b k) * (P.c v.1 g).y (sh b i) (sh b k) = cA (Bk.c v g i k)
  isZeroOffBlockDiag₂ : ∀ (v : WildPrime D.K) (g : Dec v.1), IsZeroOffBlockDiag b v (P.c v g).y
  chr : ∀ (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)), ¬ IsInsideBlock D b v i → (P.c v g).y i i = P.δ v g i
  tors : ∀ (v : WildPrime D.K) (g : Dec v.1) (j : Fin n), ↑g ∈ Tors v.1 → ¬ InE D b v j → (P.c v g).e j = 0
  zero : ∀ j : Fin n, j.1 ∈ Zt → P.t j = 0

structure Sys {R U Dm : Type} [CommRing R] [CommRing U] [CommRing Dm] (φ : U →+* Dm) (ρ : R →+* U) : Prop where
  surj : Function.Surjective ρ
  inj : ∀ w, φ (ρ w) ≠ 0 → ∀ e, ρ e = 0 → w * e = 0 → e = 0
  one : ∀ e, ρ e = 1 → ∀ m : ℕ, m ≠ 0 → e ^ m = 1 → e = 1

theorem Sys.cancel {R U Dm : Type} [CommRing R] [CommRing U] [CommRing Dm] {φ : U →+* Dm} {ρ : R →+* U} (h : Sys φ ρ) {w : R}
    (hw : φ (ρ w) ≠ 0) {e e' : R} (h1 : ρ e = ρ e') (h2 : w * e = w * e') : e = e' :=
  sub_eq_zero.1 (h.inj w hw _ (by rw [map_sub, h1, sub_self]) (by rw [mul_sub, h2, sub_self]))

def Dvs {R R' U Dm : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing Dm] (φ : U →+* Dm) (ρ : R →+* U) (ρ' : R' →+* U)
    (σ : R →+* R') (c : Dm) : Prop :=
  ∀ w a y, ρ w * y = ρ a → φ (ρ w) ∣ c → ∃ Y, ρ' Y = y ∧ σ w * Y = σ a

theorem eq_diagonal_of_isDiagonalLocalPoint {R : Type} [CommRing R] {F : Fld D.E} {Zt : Set ℕ} {P : Loc F n R} (hD : IsDiagonalLocalPoint Zt P) (v : WildPrime F) (g : Dec v.1) :
    (P.c v g).y = diagonal (P.δ v g) := by
  ext i k; rcases eq_or_ne i k with rfl | h
  · simpa using hD.chr v g i
  · rw [hD.off v g i k h, diagonal_apply_ne _ h]

theorem central_part_mul_of_diagonal {R : Type} [CommRing R] {F : Fld D.E} {Zt : Set ℕ} {P : Loc F n R} (hP : IsLoc P) (hD : IsDiagonalLocalPoint Zt P)
    (v : WildPrime F) (g h : Dec v.1) (j : Fin n) :
    (P.c v (g * h)).e j = dprod j (P.δ v g) * (P.c v h).e j + (P.c v g).e j * dprod j (P.δ v h) - P.t j * (P.c v g).e j * (P.c v h).e j := by
  rw [(hP.comp v).mul g h]
  simp only [groupLaw₂, eq_diagonal_of_isDiagonalLocalPoint hD, minor_diag]
  rw [defect_zero _ fun i m a c => diagonal_apply_ne _ (by intro e; subst e; omega), zero_add]

end ArtinAllFieldsProofs.BlockDiagonalPoints
