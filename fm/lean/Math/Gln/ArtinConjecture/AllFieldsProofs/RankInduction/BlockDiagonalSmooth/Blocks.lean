import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.DiagonalLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Matrix Finset ArtinAllFieldsProofs.DecompositionCharFormalGroup ArtinAllFieldsProofs.LocalBlockTriangular

section
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R)

theorem defect_zero {j : Fin n} {y y' : Mat n R} (h : ∀ i m : Fin (n + 1), j.1 < i.1 → m.1 ≤ j.1 → y i m = 0) :
    defect t j y y' = 0 := by
  have : cross t j y y' = 0 := by
    ext i k
    simp only [cross, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun m _ => by rw [h i m i.2 (Nat.le_of_not_lt m.2), mul_zero, zero_mul]
  rw [defect, this, detDifferenceQuotient]
  have e : (Matrix.of fun i k => Polynomial.C ((Gal.blk t j y * Gal.blk t j y') i k) + Polynomial.X * Polynomial.C ((0 : Matrix _ _ R) i k)) =
      (Gal.blk t j y * Gal.blk t j y').map Polynomial.C := by ext i k : 1; simp
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Polynomial.divX_C, Polynomial.eval_zero]

def dprod (j : Fin n) (d : Fin (n + 1) → R) : R := ∏ i : {i : Fin (n + 1) // j.1 < i.1}, d i

theorem minor_diag (j : Fin n) (d : Fin (n + 1) → R) : minor t j (diagonal d) = dprod j d := by
  rw [minor, dprod, show Gal.blk t j (diagonal d) = diagonal fun i : {i : Fin (n + 1) // j.1 < i.1} => d i by
    ext i k; simp only [Gal.blk, Matrix.of_apply, toMat_apply]
    rcases eq_or_ne i k with rfl | h
    · simp
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Subtype.coe_injective.ne h), mul_zero], det_diagonal]

theorem toMat_diag (d : Fin (n + 1) → R) : toMat t (diagonal d) = diagonal d := by
  ext i k; rcases eq_or_ne i k with rfl | h <;> simp [toMat_apply, *]

theorem omul_diagonal_diagonal (d d' : Fin (n + 1) → R) : triangularAlgebraMul t (diagonal d) (diagonal d') = diagonal fun i => d i * d' i := by
  ext i k
  rw [orderMul_apply, Finset.sum_eq_single i (fun m _ hm => by simp [diagonal_apply_ne _ hm.symm]) (by simp)]
  rcases eq_or_ne i k with rfl | h <;> simp [*]

def W (u : Bool) (i k : Fin (n + 1)) : R := if u then wt t i k else wt t k i
def tm (u : Bool) (y : Mat n R) : Mat n R := if u then toMat t y else (toMat t yᵀ)ᵀ

theorem triangleWeightedMatrix_apply (u : Bool) (y : Mat n R) (i k) : tm t u y i k = W t u i k * y i k := by cases u <;> simp [tm, W, toMat_apply]
theorem tm_omul_eq_mul (u : Bool) (y y' : Mat n R) : tm t u (triangularAlgebraMul t y y') = tm t u y * tm t u y' := by
  cases u <;> simp [tm, toMat_orderMul, orderMul_transpose]

theorem map_W {R' : Type} [CommRing R'] (f : R →+* R') (u : Bool) (i k : Fin (n + 1)) : f (W t u i k) = W (f ∘ t) u i k := by
  cases u <;> simp [W, map_wt]
end

section
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

def IsInsideBlock (D : Setting p) (b : ℕ) (v : WildPrime D.K) (i : ℕ) : Prop := v ∈ DistinguishedWildPrimes D ∧ b ≤ i ∧ i ≤ b + 2 * D.b
def InE (D : Setting p) (b : ℕ) (v : WildPrime D.K) (j : ℕ) : Prop := v ∈ DistinguishedWildPrimes D ∧ b ≤ j ∧ j < b + 2 * D.b
def IsZeroOffBlockDiag {R : Type} [CommRing R] (b : ℕ) (v : WildPrime D.K) (y : Mat n R) : Prop :=
  ∀ i k : Fin (n + 1), i ≠ k → ¬ (IsInsideBlock D b v i ∧ IsInsideBlock D b v k) → y i k = 0

theorem across_iff {b : ℕ} {v : WildPrime D.K} {i k : Fin (n + 1)} :
    Across (Zer D b v) i k ↔ i ≠ k ∧ ¬ (IsInsideBlock D b v i ∧ IsInsideBlock D b v k) := by
  by_cases hv : v ∈ DistinguishedWildPrimes D
  · simp only [Across, ArtinAllFieldsProofs.LocalBlockTriangular.Zer, if_pos hv, Set.mem_setOf_eq, IsInsideBlock, hv, true_and, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj, h⟩; replace hj : j < b ∨ b + 2 * D.b ≤ j := hj; rw [iff_iff_implies_and_implies] at h; omega
    · intro h
      by_cases hik : i.1 < k.1
      · by_cases hb : i.1 < b
        · exact ⟨i.1, (show i.1 < b ∨ b + 2 * D.b ≤ i.1 by omega), by constructor <;> omega⟩
        · exact ⟨k.1 - 1, (show k.1 - 1 < b ∨ b + 2 * D.b ≤ k.1 - 1 by omega), by constructor <;> omega⟩
      · by_cases hb : k.1 < b
        · exact ⟨k.1, (show k.1 < b ∨ b + 2 * D.b ≤ k.1 by omega), by constructor <;> omega⟩
        · exact ⟨i.1 - 1, (show i.1 - 1 < b ∨ b + 2 * D.b ≤ i.1 - 1 by omega), by constructor <;> omega⟩
  · simp [ArtinAllFieldsProofs.LocalBlockTriangular.Zer, hv, IsInsideBlock, across_univ, Fin.ext_iff]

theorem wt_none_iff {b : ℕ} {v : WildPrime D.K} {i : ℕ} : (RankInduction₂.blk D b).wt v i = none ↔ ¬ IsInsideBlock D b v i := by
  have hN : D.N = 2 * D.b + 1 := rfl
  simp only [RankInduction₂.blk, hN, IsInsideBlock]
  split_ifs with h
  · simp; exact ⟨h.1, by omega⟩
  · simp; intro hv hb; by_contra c; exact h ⟨hv, hb, by omega⟩

theorem edge_iff {b : ℕ} {v : WildPrime D.K} {j : ℕ} :
    ((RankInduction₂.blk D b).wt v j = none ∨ (RankInduction₂.blk D b).wt v (j + 1) = none) ↔ ¬ InE D b v j := by
  rw [wt_none_iff, wt_none_iff, ← not_and_or]
  refine not_congr ⟨fun h => ⟨h.1.1, h.1.2.1, by have := h.2.2.2; omega⟩, fun h => ⟨⟨h.1, h.2.1, by have := h.2.2; omega⟩, h.1, by have := h.2.1; omega, h.2.2⟩⟩

variable {R : Type} [CommRing R] (t : Fin n → R) {b : ℕ} {v : WildPrime D.K}

theorem IsZeroOffBlockDiag.zero_off_block_diag_mul_closed {y y' : Mat n R} (h : IsZeroOffBlockDiag b v y) (h' : IsZeroOffBlockDiag b v y') : IsZeroOffBlockDiag b v (triangularAlgebraMul t y y') := fun i k ne o => by
  rw [orderMul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases a : i ≠ m ∧ ¬ (IsInsideBlock D b v i ∧ IsInsideBlock D b v m)
  · rw [h _ _ a.1 a.2]; simp
  by_cases c : m ≠ k ∧ ¬ (IsInsideBlock D b v m ∧ IsInsideBlock D b v k)
  · rw [h' _ _ c.1 c.2]; simp
  push_neg at a c
  exfalso
  by_cases e : i = m
  · subst e; exact o (c ne)
  by_cases e' : m = k
  · subst e'; exact o (a ne)
  exact o ⟨(a e).1, (c e').2⟩

theorem IsZeroOffBlockDiag.defect {y y' : Mat n R} (h : IsZeroOffBlockDiag b v y) {j : Fin n} (hj : ¬ InE D b v j) : Gal.defect t j y y' = 0 :=
  defect_zero t fun i m hi hm => h i m (by intro e; subst e; omega) fun o => hj ⟨o.1.1, by have := o.2.2.1; omega, by have := o.1.2.2; omega⟩
end

section
variable {R : Type} [CommRing R] [IsCNL R] {T : Type} [TopologicalSpace T]

theorem ct_inv {f : T → R} (hf : IsContinuousModMaximalIdealPow f) (hu : ∀ g, IsUnit (f g)) : IsContinuousModMaximalIdealPow fun g => Ring.inverse (f g) :=
  IsContinuousModMaximalIdealPow.of_nat (x := fun _ : Unit => f) (fun _ => hf) fun I g g' h => by
    have a := congrArg (Ideal.Quotient.mk I) (Ring.mul_inverse_cancel (f g) (hu g))
    have b := congrArg (Ideal.Quotient.mk I) (Ring.mul_inverse_cancel (f g') (hu g'))
    rw [map_mul, map_one, h ()] at a
    rw [map_mul, map_one] at b
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact a) b

theorem continuous_fintype_prod {ι : Type} [Fintype ι] {f : ι → T → R} (hf : ∀ i, IsContinuousModMaximalIdealPow (f i)) : IsContinuousModMaximalIdealPow fun g => ∏ i, f i g :=
  IsContinuousModMaximalIdealPow.of_nat hf fun I g g' h => by simp [map_prod, h]

theorem continuous_minor_of_entries {n : ℕ} (t : Fin n → R) (j : Fin n) {y : T → Mat n R} (hy : ∀ i k, IsContinuousModMaximalIdealPow fun g => y g i k) :
    IsContinuousModMaximalIdealPow fun g => minor t j (y g) :=
  IsContinuousModMaximalIdealPow.of_nat (x := fun ik : Fin (n + 1) × Fin (n + 1) => fun g => y g ik.1 ik.2) (fun ik => hy _ _) fun I g g' h => by
    rw [map_minor, map_minor]; congr 1; ext i k; exact h (i, k)

theorem continuous_det_toMat {n : ℕ} (t : Fin n → R) {y : T → Mat n R} (hy : ∀ i k, IsContinuousModMaximalIdealPow fun g => y g i k) :
    IsContinuousModMaximalIdealPow fun g => (toMat t (y g)).det :=
  IsContinuousModMaximalIdealPow.of_nat (x := fun ik : Fin (n + 1) × Fin (n + 1) => fun g => y g ik.1 ik.2) (fun ik => hy _ _) fun I g g' h => by
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_toMat, map_toMat]
    congr 2; ext i k; exact h (i, k)

theorem isCont_coord_val_iff {n : ℕ} {x : T → El n R} : (∀ a, IsCont R fun g => ElementCoordinate.val (x g) a) ↔
    (∀ i k, IsContinuousModMaximalIdealPow fun g => (x g).y i k) ∧ ∀ j, IsContinuousModMaximalIdealPow fun g => (x g).e j := by
  refine ⟨fun h => ⟨fun i k => ?_, fun j => isCont_iff_continuous.1 (h (.e j))⟩, fun h a => isCont_iff_continuous.2 ?_⟩
  · simpa [ElementCoordinate.val] using (isCont_iff_continuous.1 (h (.y i k))).add (IsContinuousModMaximalIdealPow.const ((1 : Mat n R) i k))
  · cases a with
    | y i k => simpa [ElementCoordinate.val] using (h.1 i k).sub (IsContinuousModMaximalIdealPow.const ((1 : Mat n R) i k))
    | e j => exact h.2 j
end

theorem one_tors {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (v : F.Prime) : ((1 : Dec v) : F.G) ∈ Tors v :=
  ⟨(1 : Dec v).2, by
    show IsOfFinOrder (cl v.D Set.univ ((1 : v.D) : 𝔾 p))
    rw [cl_coe, map_one]; exact IsOfFinOrder.one⟩

theorem diag_isLoc {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R] [IsCNL R]
    (t : Fin n → R) (δ : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → R) (e : ∀ v : WildPrime F, Dec v.1 → Fin n → R)
    (chr : ∀ (v : WildPrime F) (i : Fin (n + 1)), IsChar fun g : Dec v.1 => δ v g i) (one : ∀ (v : WildPrime F) (j : Fin n), e v 1 j = 0)
    (law : ∀ (v : WildPrime F) (g h : Dec v.1) (j : Fin n), e v (g * h) j = dprod j (δ v g) * e v h j + e v g j * dprod j (δ v h) - t j * e v g j * e v h j)
    (cont : ∀ (v : WildPrime F) (j : Fin n), IsContinuousModMaximalIdealPow fun g : Dec v.1 => e v g j) (tors : ∀ (v : WildPrime F) (g : Dec v.1) (j : Fin n), ↑g ∈ Tors v.1 → t j * e v g j = 0) (w : R) :
    IsLoc ({ w := w, δ := δ, t := t, c := fun v g => ⟨diagonal (δ v g), e v g⟩ } : Loc F n R) where
  chr := chr
  comp v := by
    refine ⟨?_, fun g h => ?_, isCont_coord_val_iff.2 ⟨fun i k => ?_, cont v⟩⟩
    · have d1 : δ v 1 = 1 := funext fun i => (chr v i).tors 1 (one_tors _)
      exact El.ext (by simp [d1]) (funext fun j => by simp [one v j])
    · refine El.ext ?_ (funext fun j => ?_)
      · simp only [groupLaw₂, omul_diagonal_diagonal]; congr 1; funext i; exact (chr v i).mul g h
      · simp only [groupLaw₂, minor_diag]
        rw [defect_zero t fun i m a c => diagonal_apply_ne _ (by intro e; subst e; omega), zero_add]
        exact law v g h j
    · rcases eq_or_ne i k with rfl | h
      · simpa using isCont_iff_continuous.1 (chr v i).cont
      · simpa [diagonal_apply_ne _ h] using IsContinuousModMaximalIdealPow.const (0 : R)
  tors v g hg := by
    have d1 : δ v g = 1 := funext fun i => (chr v i).tors g hg
    refine ⟨by simp [toMat_diag, d1], fun j => ?_⟩
    simp [El.a, minor_diag, d1, dprod, tors v g j hg]

end ArtinAllFieldsProofs.BlockDiagonalPoints
