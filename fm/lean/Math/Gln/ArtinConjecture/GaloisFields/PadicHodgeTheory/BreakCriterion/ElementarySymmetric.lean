import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Mathlib.Combinatorics.Colex
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.B3break

variable {F : Type} [Field F]

def key {n i : ℕ} (s : PeriodModule.Sub n i) : ℕ := ∑ a ∈ s.1, 2 ^ (a : ℕ)

theorem key_inj {n i : ℕ} : Function.Injective (key (n := n) (i := i)) := by
  intro s u h
  have h' : (∑ a ∈ s.1.map Fin.valEmbedding, 2 ^ a) = ∑ a ∈ u.1.map Fin.valEmbedding, 2 ^ a := by
    simpa [key, Finset.sum_map] using h
  exact Subtype.ext (Finset.map_injective _ (Finset.geomSum_injective (n := 2) le_rfl h'))

theorem key_eq {n i : ℕ} (t : PeriodModule.Sub n i) :
    key t = ∑ k : Fin i, 2 ^ ((t.1.orderEmbOfFin t.2 k : Fin n) : ℕ) := by
  unfold key
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ t.1 t.2]
  rw [Finset.sum_image (fun x _ y _ hxy => (t.1.orderEmbOfFin t.2).injective hxy)]

theorem minor_zero {n i : ℕ} (T : Matrix (Fin n) (Fin n) F) (hT : T.BlockTriangular id) (s u : PeriodModule.Sub n i)
    (k : Fin i) (hk : u.1.orderEmbOfFin u.2 k < s.1.orderEmbOfFin s.2 k) : PeriodModule.cmp i T s u = 0 := by
  classical
  unfold PeriodModule.cmp
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨j, hj, hσ⟩ : ∃ j, j ≤ k ∧ k ≤ σ j := by
    by_contra h
    simp only [not_exists, not_and, not_le] at h
    have := Finset.card_le_card_of_injOn σ (s := Finset.Iic k) (t := Finset.Iio k)
      (fun j hj => Finset.mem_Iio.2 (h j (Finset.mem_Iic.1 hj))) σ.injective.injOn
    simp at this
  refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  simp only [Matrix.submatrix_apply]
  apply hT
  exact lt_of_le_of_lt ((u.1.orderEmbOfFin u.2).monotone hj)
    (lt_of_lt_of_le hk ((s.1.orderEmbOfFin s.2).monotone hσ))

theorem cmp_ne_key {n i : ℕ} (T : Matrix (Fin n) (Fin n) F) (hT : T.BlockTriangular id) (s u : PeriodModule.Sub n i)
    (h : PeriodModule.cmp i T s u ≠ 0) : key s ≤ key u := by
  rw [key_eq, key_eq]
  refine Finset.sum_le_sum fun k _ => Nat.pow_le_pow_right (by norm_num) ?_
  by_contra hk
  exact h (minor_zero T hT s u k (lt_of_not_ge hk))

theorem cmp_diag {n i : ℕ} (T : Matrix (Fin n) (Fin n) F) (hT : T.BlockTriangular id) (s : PeriodModule.Sub n i) :
    PeriodModule.cmp i T s s = ∏ a ∈ s.1, T a a := by
  unfold PeriodModule.cmp
  rw [Matrix.det_of_isUpperTriangular]
  · conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s.1 s.2]
    rw [Finset.prod_image (fun x _ y _ hxy => (s.1.orderEmbOfFin s.2).injective hxy)]
    rfl
  · intro a b hab
    exact hT ((s.1.orderEmbOfFin s.2).strictMono hab)

theorem roots_tri {n i : ℕ} (C : Matrix (PeriodModule.Sub n i) (PeriodModule.Sub n i) F)
    (h : ∀ s u, key u < key s → C s u = 0) :
    C.charpoly.roots = (Finset.univ : Finset (PeriodModule.Sub n i)).val.map fun s => C s s := by
  let lo : LinearOrder (PeriodModule.Sub n i) := LinearOrder.lift' key key_inj
  have e := @Matrix.charpoly_of_isUpperTriangular _ _ _ _ _ lo C (fun s u hsu => h s u hsu)
  rw [e, Finset.prod_eq_multiset_prod,
    show ((Finset.univ : Finset (PeriodModule.Sub n i)).val.map fun s => X - Polynomial.C (C s s)) =
      ((Finset.univ : Finset (PeriodModule.Sub n i)).val.map fun s => C s s).map (fun a => X - Polynomial.C a) by
      rw [Multiset.map_map]; rfl,
    roots_multiset_prod_X_sub_C]

theorem roots_cmp [IsAlgClosed F] {n : ℕ} (i : ℕ) (c : F) (A : Matrix (Fin n) (Fin n) F) :
    ∃ d : Fin n → F, A.charpoly.roots = (Finset.univ : Finset (Fin n)).val.map d ∧
      (c • PeriodModule.cmp i A).charpoly.roots =
        (Finset.univ : Finset (PeriodModule.Sub n i)).val.map fun s => c * ∏ a ∈ s.1, d a := by
  obtain ⟨Y, hY⟩ := PolarisedDeformation.ha2.tri n A
  set T := (Y : Matrix (Fin n) (Fin n) F) * A * (↑Y⁻¹ : Matrix (Fin n) (Fin n) F) with hTdef
  refine ⟨fun a => T a a, ?_, ?_⟩
  · have e1 : A.charpoly = T.charpoly := by rw [hTdef, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    rw [e1, Matrix.charpoly_of_isUpperTriangular T hY, Finset.prod_eq_multiset_prod,
      show ((Finset.univ : Finset (Fin n)).val.map fun a => X - Polynomial.C (T a a)) =
        ((Finset.univ : Finset (Fin n)).val.map fun a => T a a).map (fun a => X - Polynomial.C a) by
        rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
  · have h1 : PeriodModule.cmp i (Y : Matrix (Fin n) (Fin n) F) * PeriodModule.cmp i (↑Y⁻¹ : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← PeriodModule.compound_laws.mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, PeriodModule.compound_laws.one]
    have h2 : PeriodModule.cmp i (↑Y⁻¹ : Matrix (Fin n) (Fin n) F) * PeriodModule.cmp i (Y : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← PeriodModule.compound_laws.mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, PeriodModule.compound_laws.one]
    let Z : (Matrix (PeriodModule.Sub n i) (PeriodModule.Sub n i) F)ˣ := ⟨_, _, h1, h2⟩
    have e2 : c • PeriodModule.cmp i T = (Z : Matrix _ _ F) * (c • PeriodModule.cmp i A) * (↑Z⁻¹ : Matrix _ _ F) := by
      simp only [hTdef, PeriodModule.compound_laws.mul, Matrix.mul_smul, Matrix.smul_mul, Z, Units.inv_mk]
    have e3 : (c • PeriodModule.cmp i A).charpoly = (c • PeriodModule.cmp i T).charpoly := by
      rw [e2, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    rw [e3, roots_tri]
    · refine Multiset.map_congr rfl fun s _ => ?_
      rw [Matrix.smul_apply, cmp_diag T hY, smul_eq_mul]
    · intro s u hsu
      rw [Matrix.smul_apply, smul_eq_mul]
      by_contra hne
      exact absurd (cmp_ne_key T hY s u (right_ne_zero_of_mul hne)) (not_le.2 hsu)

theorem charpoly_smul_submatrix {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (c : F) (M : Matrix ι ι F) :
    (c • M.submatrix e.symm e.symm).charpoly = (c • M).charpoly := by
  rw [show c • M.submatrix e.symm e.symm = Matrix.reindex e e (c • M) by
    ext x y; simp [Matrix.reindex_apply]]
  exact Matrix.charpoly_reindex e (c • M)

theorem esymm_sub {n : ℕ} (i : ℕ) (d : Fin n → F) :
    (((Finset.univ : Finset (Fin n)).val.map d).map (·⁻¹)).esymm i =
      ((Finset.univ : Finset (PeriodModule.Sub n i)).val.map fun s => (∏ a ∈ s.1, d a)⁻¹).sum := by
  rw [Multiset.map_map, Finset.esymm_map_val,
    Finset.sum_subtype (Finset.powersetCard i Finset.univ) (p := fun t : Finset (Fin n) => t.card = i)
      (fun t => Finset.mem_powersetCard_univ)]
  rw [← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, Finset.prod_inv_distrib]

end ArtinGaloisProofs.B3break
