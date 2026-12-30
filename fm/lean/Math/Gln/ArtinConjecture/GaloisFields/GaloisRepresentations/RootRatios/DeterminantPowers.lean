import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.r15_1a

theorem root_of_prod {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] {a : ι → K} {b : κ → K}
    (h : ∏ i, (1 - C (a i) * X) = ∏ j, (1 - C (b j) * X)) (j : κ) (hb : b j ≠ 0) : ∃ i, a i = b j := by
  have h1 := congrArg (eval (b j)⁻¹) h
  simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X] at h1
  have h2 : ∏ j', (1 - b j' * (b j)⁻¹) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [mul_inv_cancel₀ hb, sub_self])
  rw [h2, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  refine ⟨i, ?_⟩
  have := sub_eq_zero.1 hi
  field_simp at this
  exact this.symm

theorem prod_pow_of_prod {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] [DecidableEq κ] {a : ι → K} {b : κ → K}
    (h : ∏ i, (1 - C (a i) * X) = ∏ j, (1 - C (b j) * X)) (hinj : Function.Injective b) (hb : ∀ j, b j ≠ 0)
    (hc : Fintype.card ι = Fintype.card κ) (f : ℕ) :
    ∏ i, (1 - C (a i ^ f) * X) = ∏ j, (1 - C (b j ^ f) * X) := by
  choose s hs using fun j => root_of_prod h j (hb j)
  have hsi : Function.Injective s := fun j j' e => hinj (by rw [← hs, ← hs, e])
  have hsb : Function.Bijective s := (Fintype.bijective_iff_injective_and_card s).2 ⟨hsi, hc.symm⟩
  rw [← Equiv.prod_comp (Equiv.ofBijective s hsb)]
  exact Finset.prod_congr rfl fun j _ => by simp [hs]

theorem fixed_root {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (σ : R →+* R) (a : ι → R)
    (h : ∏ i, (1 - C (σ (a i)) * X) = ∏ i, (1 - C (a i) * X)) (l : ι) (hl : IsUnit (a l))
    (hu : ∀ i, i ≠ l → IsUnit (a l - σ (a i))) : σ (a l) = a l := by
  obtain ⟨u, hu0⟩ := hl
  have h1 := congrArg (eval (↑u⁻¹ : R)) h
  simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X] at h1
  have h2 : ∏ i, (1 - a i * ↑u⁻¹) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ l) (by rw [← hu0, Units.mul_inv, sub_self])
  rw [h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at h1
  have h3 : IsUnit (∏ i ∈ Finset.univ.erase l, (1 - σ (a i) * ↑u⁻¹)) := by
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun i hi => ?_
    have e : 1 - σ (a i) * ↑u⁻¹ = (a l - σ (a i)) * ↑u⁻¹ := by
      rw [sub_mul, ← hu0, Units.mul_inv]
    rw [e]
    exact (hu i (Finset.ne_of_mem_erase hi)).mul u⁻¹.isUnit
  have h4 := (h3.mul_left_eq_zero).1 h1
  have h5 : σ (a l) * ↑u⁻¹ = 1 := (sub_eq_zero.1 h4).symm
  rw [← hu0] at h5 ⊢
  calc σ ↑u = σ ↑u * ↑u⁻¹ * ↑u := by rw [mul_assoc, Units.inv_mul, mul_one]
    _ = ↑u := by rw [h5, one_mul]


theorem charpolyRev_diag {K ι : Type} [CommRing K] [Fintype ι] [DecidableEq ι] (b : ι → K) :
    (Matrix.diagonal b).charpolyRev = ∏ i, (1 - C (b i) * X) := by
  have e : (1 : Matrix ι ι K[X]) - (X : K[X]) • (Matrix.diagonal b).map C = Matrix.diagonal fun i => 1 - C (b i) * X := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Matrix.charpolyRev, e, Matrix.det_diagonal]

theorem newton_prod {K ι : Type} [CommRing K] [Fintype ι] [DecidableEq ι] (b : ι → K) (k : ℕ) :
    (∏ i, (1 - C (b i) * X)).coeff (k + 1) * (k + 1) =
      -∑ i ∈ Finset.range (k + 1), (∏ i, (1 - C (b i) * X)).coeff (k - i) * ∑ j, b j ^ (i + 1) := by
  have := ArtinSoluble.Newton.newton (Matrix.diagonal b) k
  rw [charpolyRev_diag] at this
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

theorem coeff0_prod {K ι : Type} [CommRing K] [Fintype ι] (b : ι → K) : (∏ i, (1 - C (b i) * X)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_eq_one fun i _ => by simp

theorem newtonT {K : Type} [CommRing K] (c T S : ℕ → K) (h0 : c 0 = 1)
    (hT : ∀ k, c (k + 1) * (k + 1) = -∑ i ∈ Finset.range (k + 1), c (k - i) * T (i + 1))
    (hS : ∀ k, c (k + 1) * (k + 1) = -∑ i ∈ Finset.range (k + 1), c (k - i) * S (i + 1)) :
    ∀ k, T (k + 1) = S (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := (hT k).symm.trans (hS k)
    rw [neg_inj, Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, h0, one_mul, one_mul] at h
    have hs : ∑ i ∈ Finset.range k, c (k - i) * T (i + 1) = ∑ i ∈ Finset.range k, c (k - i) * S (i + 1) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]
    rw [hs] at h
    exact add_left_cancel h

theorem newtonC {K : Type} [Field K] [CharZero K] (c c' T : ℕ → K) (h0 : c 0 = 1) (h0' : c' 0 = 1)
    (hc : ∀ k, c (k + 1) * (k + 1) = -∑ i ∈ Finset.range (k + 1), c (k - i) * T (i + 1))
    (hc' : ∀ k, c' (k + 1) * (k + 1) = -∑ i ∈ Finset.range (k + 1), c' (k - i) * T (i + 1)) :
    ∀ k, c k = c' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [h0, h0']
    · have hs : ∑ i ∈ Finset.range (k + 1), c (k - i) * T (i + 1) = ∑ i ∈ Finset.range (k + 1), c' (k - i) * T (i + 1) :=
        Finset.sum_congr rfl fun i hi => by rw [ih (k - i) (by omega)]
      have h := (hc k).trans ((congrArg Neg.neg hs).trans (hc' k).symm)
      have hne : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact mul_right_cancel₀ hne h

theorem det_pow {G n A L ι : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] [Field L] [CharZero L]
    [Fintype ι] [DecidableEq ι] (ρ : ArtinSoluble.Det G n A) (φ : A →+* L) (g : G) (b : ι → L)
    (h : (ρ.poly g).map φ = ∏ i, (1 - C (b i) * X)) (f : ℕ) (hf : 0 < f) :
    (ρ.poly (g ^ f)).map φ = ∏ i, (1 - C (b i ^ f) * X) := by
  set ρL := ρ.map φ
  have hp : ∀ x, ρL.poly x = (ρ.poly x).map φ := fun x => rfl
  have htr : ∀ k, ρL.trace (g ^ (k + 1)) = ∑ j, b j ^ (k + 1) := by
    refine newtonT (fun k => (∏ i, (1 - C (b i) * X)).coeff k) (fun j => ρL.trace (g ^ j)) (fun j => ∑ i, b i ^ j) (coeff0_prod b) (fun k => ?_) (newton_prod b)
    have := ρL.newton g k
    rw [hp, h] at this
    exact this
  rw [← hp]
  ext k
  refine newtonC (fun k => (ρL.poly (g ^ f)).coeff k) (fun k => (∏ i, (1 - C (b i ^ f) * X)).coeff k)
    (fun j => ∑ i, (b i ^ f) ^ j) (ρL.coeff_zero _) (coeff0_prod _) (fun k => ?_) (newton_prod _) k
  have := ρL.newton (g ^ f) k
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← pow_mul]
  obtain ⟨m, hm⟩ : ∃ m, f * (i + 1) = m + 1 := ⟨f * (i + 1) - 1, by
    have : 0 < f * (i + 1) := Nat.mul_pos hf (Nat.succ_pos i)
    omega⟩
  rw [hm, htr m]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, hm]

end ArtinGaloisProofs.r15_1a
