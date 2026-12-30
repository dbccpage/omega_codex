import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ElementaryDivisors.SmithForm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix PowerSeries
namespace ArtinAllFieldsProofs.MinorOrders
open PowerSeries

variable {K : Type} [Field K]

theorem pow_dvd_det_of_cols {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) (r : ℕ) (hr : r ≤ n)
    (h : ∀ i (j : Fin n), (j : ℕ) < r → X ∣ A i j) : X ^ r ∣ A.det := by
  classical
  have hb : ∀ i (j : Fin n), ∃ b : K⟦X⟧, A i j = (if (j : ℕ) < r then X else 1) * b := by
    intro i j
    by_cases hj : (j : ℕ) < r
    · obtain ⟨b, hb⟩ := h i j hj
      exact ⟨b, by rw [if_pos hj, hb]⟩
    · exact ⟨A i j, by rw [if_neg hj, one_mul]⟩
  choose B hB using hb
  have hA : A = (Matrix.of B) * Matrix.diagonal fun j : Fin n => if (j : ℕ) < r then (X : K⟦X⟧) else 1 := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.of_apply, hB i j, mul_comm]
  have hprod : (∏ j : Fin n, if (j : ℕ) < r then (X : K⟦X⟧) else 1) = X ^ r := by
    rw [Fin.prod_univ_eq_prod_range (fun j => if j < r then (X : K⟦X⟧) else 1) n, Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const]
    congr 1
    have : (Finset.range n).filter (fun j => j < r) = Finset.range r := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  rw [hA, Matrix.det_mul, Matrix.det_diagonal, hprod]
  exact dvd_mul_left _ _

theorem pow_dvd_det_of_ker {n r : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) (v : Fin r → Fin n → K)
    (hv : LinearIndependent K v) (hk : ∀ l, (A.map constantCoeff) *ᵥ v l = 0) : X ^ r ∣ A.det := by
  classical
  have hrn : r ≤ n := by simpa using hv.fintype_card_le_finrank
  obtain ⟨B, hB, hBv⟩ := exists_isUnit_det_of_linearIndependent (Fin.castLEEmb hrn) v hv
  set Bc : Matrix (Fin n) (Fin n) K⟦X⟧ := B.map C with hBc
  have hBcu : IsUnit Bc.det := by
    have : C B.det = Bc.det := by rw [RingHom.map_det]; rfl
    rw [← this]; exact hB.map C
  have hcols : X ^ r ∣ (A * Bc).det := by
    refine pow_dvd_det_of_cols _ r hrn fun i j hj => X_dvd_iff.2 ?_
    obtain ⟨l, rfl⟩ : ∃ l : Fin r, Fin.castLEEmb hrn l = j := ⟨⟨j, hj⟩, Fin.ext rfl⟩
    have e : constantCoeff ((A * Bc) i (Fin.castLEEmb hrn l)) = ((A.map constantCoeff) *ᵥ v l) i := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, hBc, constantCoeff_C, hBv]
    rw [e, hk]; rfl
  rw [Matrix.det_mul] at hcols
  obtain ⟨u, hu⟩ := hBcu
  rw [← hu] at hcols
  exact (Units.dvd_mul_right).1 hcols

theorem pow_dvd_det_of_vec {n q : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) (c : Fin n → K⟦X⟧) (a : Fin n)
    (hc : ¬ X ∣ c a) (h : ∀ i, X ^ q ∣ (A *ᵥ c) i) : X ^ q ∣ A.det := by
  have e : A.det • c = A.adjugate *ᵥ (A *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : X ^ q ∣ A.det * c a := by
    have := congrFun e a
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  have hu : IsUnit (c a) := by
    rw [isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.2 fun e => hc (X_dvd_iff.2 e)
  exact (hu.dvd_mul_right).1 h1

theorem conds_of_minor {h n : ℕ} (hn : n ≤ 1) (M : Matrix (Fin (2 * h)) (Fin h) K⟦X⟧)
    (hm : ∃ I : Fin h → Fin (2 * h), ¬ X ^ (n + 1) ∣ (M.submatrix I id).det) :
    Module.finrank K (LinearMap.ker (M.map constantCoeff).mulVecLin) ≤ n ∧
      ∀ c : Fin h → K⟦X⟧, (∀ i, X ^ 2 ∣ (M *ᵥ c) i) → ∀ a, X ∣ c a := by
  classical
  obtain ⟨I, hI⟩ := hm
  have sub : ∀ c, (M.submatrix I id) *ᵥ c = fun i => (M *ᵥ c) (I i) := fun c => by
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  have sub0 : ∀ c, ((M.submatrix I id).map constantCoeff) *ᵥ c = fun i => ((M.map constantCoeff) *ᵥ c) (I i) := fun c => by
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  refine ⟨?_, fun c hc a => ?_⟩
  · by_contra hlt
    have hlt' : n + 1 ≤ Module.finrank K (LinearMap.ker (M.map constantCoeff).mulVecLin) := by omega
    set W := LinearMap.ker (M.map constantCoeff).mulVecLin
    let bW := Module.finBasis K W
    let v : Fin (n + 1) → Fin h → K := fun l => (bW (Fin.castLE hlt' l) : Fin h → K)
    have hv : LinearIndependent K v := by
      have h1 := bW.linearIndependent.comp _ (Fin.castLE_injective hlt')
      exact h1.map' W.subtype (Submodule.ker_subtype W)
    have hk : ∀ l, ((M.submatrix I id).map constantCoeff) *ᵥ v l = 0 := by
      intro l
      rw [sub0]
      have := (bW (Fin.castLE hlt' l)).2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      simp only [v, this, Pi.zero_apply]; rfl
    exact hI (pow_dvd_det_of_ker _ v hv hk)
  · by_contra ha
    have := pow_dvd_det_of_vec (M.submatrix I id) c a ha fun i => by rw [sub]; exact hc (I i)
    exact hI ((pow_dvd_pow X (by omega)).trans this)

theorem pow_dvd_det_of_ker' {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (A : Matrix ι ι K⟦X⟧) (v : Fin r → ι → K)
    (hv : LinearIndependent K v) (hk : ∀ l, (A.map constantCoeff) *ᵥ v l = 0) : X ^ r ∣ A.det := by
  classical
  let e := Fintype.equivFin ι
  have h := pow_dvd_det_of_ker (A.submatrix e.symm e.symm) (fun l => v l ∘ e.symm)
    (hv.map' (LinearEquiv.funCongrLeft K K e.symm).toLinearMap (LinearEquiv.ker _)) fun l => by
      rw [← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv]
      have : (v l ∘ e.symm) ∘ e.symm.symm = v l := by funext x; simp
      rw [this, hk]; rfl
  rwa [Matrix.det_submatrix_equiv_self] at h

theorem pow_dvd_det_of_vec' {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (A : Matrix ι ι K⟦X⟧) (c : ι → K⟦X⟧) (a : ι)
    (hc : ¬ X ∣ c a) (h : ∀ i, X ^ q ∣ (A *ᵥ c) i) : X ^ q ∣ A.det := by
  have e : A.det • c = A.adjugate *ᵥ (A *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : X ^ q ∣ A.det * c a := by
    have := congrFun e a
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  have hu : IsUnit (c a) := by
    rw [isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.2 fun e => hc (X_dvd_iff.2 e)
  exact (hu.dvd_mul_right).1 h1

end ArtinAllFieldsProofs.MinorOrders
