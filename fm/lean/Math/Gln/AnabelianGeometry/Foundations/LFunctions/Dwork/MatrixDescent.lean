import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Triangularization
noncomputable section
open Classical Matrix Finset
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
private theorem dvd_mul_sub_mul_entries {R α : Type} [CommRing R] [Fintype α] {a : R} {X X' Y Y' : Matrix α α R}
    (h : ∀ i j, a ∣ X i j - X' i j) (h' : ∀ i j, a ∣ Y i j - Y' i j) : ∀ i j, a ∣ (X * Y) i j - (X' * Y') i j := fun i j => by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  have := dvd_add ((h i k).mul_right (Y k j)) ((h' k j).mul_left (X' i k))
  convert this using 1; ring
theorem pow_dvd_of_map_pow_dvd_map {R O : Type} [CommRing R] [CommRing O] [IsDomain O] (ι : R →+* O) (π : R) (h0 : ι π ≠ 0)
    (hd : ∀ x, ι π ∣ ι x → π ∣ x) (k : ℕ) : ∀ x, ι π ^ k ∣ ι x → π ^ k ∣ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    obtain ⟨y, rfl⟩ := hd x ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hx)
    rw [pow_succ', map_mul, mul_dvd_mul_iff_left h0] at hx
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih y hx)
theorem exists_descended_matrix_approximation {R O : Type} [CommRing R] [CommRing O] [IsDomain O] (ι : R →+* O) (π : R) [IsAdicComplete (Ideal.span {π}) R]
    (h0 : ι π ≠ 0) (hd : ∀ x, ι π ∣ ι x → π ∣ x) (si : R ≃+* R) (so : O ≃+* O) (hso : so (ι π) = ι π) (hc : ∀ x, so (ι x) = ι (si x))
    (h c B : ℕ) (Φ P₁ P₂ : Matrix (Fin h) (Fin h) R) (P P' U : Matrix (Fin h) (Fin h) O) (sl : Fin h → ℕ) (hs : ∀ u, sl u ≤ B)
    (hP : P * P' = ι π ^ c • 1) (hE : P' * Φ.map ι * P.map so = ι π ^ c • (Matrix.diagonal (fun i => ι π ^ sl i) * U))
    (a1 : ∀ i j, ι π ^ (c + (c + B + 1)) ∣ ι (P₁ i j) - P i j) (a2 : ∀ i j, ι π ^ (c + (c + B + 1)) ∣ ι (P₂ i j) - P' i j) :
    ∃ Q W : Matrix (Fin h) (Fin h) R, P₁ * Q = π ^ c • 1 ∧ (∀ u w, (Q * Φ * P₁.map si) u w = π ^ (c + sl u) * W u w) ∧
      ∀ u w, ι π ∣ ι (W u w) - U u w := by
  have hz : ∀ i j, ∃ z, (P₁ * P₂ - π ^ c • (1 : Matrix (Fin h) (Fin h) R)) i j = π ^ (c + (c + B + 1)) * z := fun i j => by
    refine pow_dvd_of_map_pow_dvd_map ι π h0 hd _ _ ?_
    have := dvd_mul_sub_mul_entries (X := P₁.map ι) (Y := P₂.map ι) a1 a2 i j
    rw [← Matrix.map_mul, hP] at this
    convert this using 1
    by_cases e : i = j <;> simp [e]
  choose Z hZ using hz
  have hZ' : P₁ * P₂ = π ^ c • (1 + π ^ (c + B + 1) • Matrix.of Z) := by
    rw [smul_add, ← sub_eq_iff_eq_add', smul_smul, ← pow_add]
    ext i j; exact hZ i j
  have hV : IsUnit (1 + π ^ (c + B + 1) • Matrix.of Z) := isUnit_matrix_of_congr_of_isAdicComplete π isUnit_one fun i j => by
    simpa using (dvd_pow_self π (Nat.succ_ne_zero (c + B))).mul_right (Z i j)
  obtain ⟨V, hV, -⟩ := isUnit_iff_exists.1 hV
  have hV1 : ∀ i j, ι π ^ (c + B + 1) ∣ V.map ι i j - (1 : Matrix (Fin h) (Fin h) O) i j := fun i j => by
    rw [← Matrix.map_one ι ι.map_zero ι.map_one, Matrix.map_apply, Matrix.map_apply, ← map_sub, ← map_pow, ← hV]
    refine map_dvd ι ?_
    rw [add_mul, one_mul, Matrix.smul_mul]; simp
  have hw : ι π ^ (c + B + 1) ∣ ι π ^ (c + (c + B + 1)) := pow_dvd_pow _ (by omega)
  have b1 := dvd_mul_sub_mul_entries (X := P₂.map ι) (fun i j => hw.trans (a2 i j)) hV1
  rw [mul_one] at b1
  have b2 := dvd_mul_sub_mul_entries (Y := (P₁.map si).map ι) (Y' := P.map so) (dvd_mul_sub_mul_entries (Y := Φ.map ι) (Y' := Φ.map ι) b1 (by simp)) (fun i j => by
    have := pow_dvd_map_of_fixed hso (hw.trans (a1 i j))
    rwa [map_sub, hc] at this)
  rw [hE, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul] at b2
  have b3 : ∀ u w, ι π ^ (c + sl u) * ι π ∣ ι ((P₂ * V * Φ * P₁.map si) u w) - ι π ^ (c + sl u) * U u w := fun u w => by
    have := (pow_dvd_pow (ι π) (show c + sl u + 1 ≤ c + B + 1 by have := hs u; omega)).trans (b2 u w)
    rwa [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, ← mul_assoc, ← pow_add, pow_succ] at this
  have b4 : ∀ u w, ∃ y, (P₂ * V * Φ * P₁.map si) u w = π ^ (c + sl u) * y := fun u w =>
    pow_dvd_of_map_pow_dvd_map ι π h0 hd _ _ (by simpa using dvd_add ((Dvd.intro _ rfl).trans (b3 u w)) (Dvd.intro (U u w) rfl))
  choose W hW using b4
  refine ⟨P₂ * V, Matrix.of W, by rw [← mul_assoc, hZ', Matrix.smul_mul, hV], hW, fun u w => ?_⟩
  have := b3 u w
  rwa [hW, map_mul, map_pow, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero _ h0)] at this
end PadicSections.G.FunctionFieldLanglands.DworkTheory
