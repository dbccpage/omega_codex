import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open Finset
noncomputable section
namespace ArtinGaloisProofs.SatakePowerSumExpansion

section rep
variable {X A : Type} (V : X → A → ℂ) (wt : X → ℕ) (P : A → Prop)

def Rep (F : A → ℂ) (D : ℕ) (B : ℝ) : Prop := 0 ≤ B ∧ ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List X),
  ∑ j, ‖c j‖ ≤ B ∧ (∀ j, ((l j).map wt).sum ≤ D) ∧ ∀ a, P a → ∑ j, c j * ((l j).map fun x => V x a).prod = F a

variable {V wt P}

theorem rep_congr {F G : A → ℂ} {D : ℕ} {B : ℝ} (h : Rep V wt P F D B) (e : ∀ a, P a → G a = F a) :
    Rep V wt P G D B := by
  obtain ⟨hB, J, c, l, h1, h2, h3⟩ := h
  exact ⟨hB, J, c, l, h1, h2, fun a ha => (h3 a ha).trans (e a ha).symm⟩

theorem rep_mono {F : A → ℂ} {D D' : ℕ} {B B' : ℝ} (h : Rep V wt P F D B) (hD : D ≤ D') (hB : B ≤ B') :
    Rep V wt P F D' B' := by
  obtain ⟨h0, J, c, l, h1, h2, h3⟩ := h
  exact ⟨h0.trans hB, J, c, l, h1.trans hB, fun j => (h2 j).trans hD, h3⟩

theorem rep_const (z : ℂ) : Rep V wt P (fun _ => z) 0 ‖z‖ :=
  ⟨norm_nonneg _, 1, fun _ => z, fun _ => [], by simp, fun _ => by simp, fun a _ => by simp⟩

theorem rep_zero (D : ℕ) : Rep V wt P (fun _ => 0) D 0 :=
  ⟨le_rfl, 0, Fin.elim0, Fin.elim0, by simp, fun j => j.elim0, fun a _ => by simp⟩

theorem rep_atom (x : X) : Rep V wt P (V x) (wt x) 1 :=
  ⟨zero_le_one, 1, fun _ => 1, fun _ => [x], by simp, fun _ => by simp, fun a _ => by simp⟩

theorem rep_smul (z : ℂ) {F : A → ℂ} {D : ℕ} {B : ℝ} (h : Rep V wt P F D B) :
    Rep V wt P (fun a => z * F a) D (‖z‖ * B) := by
  obtain ⟨h0, J, c, l, h1, h2, h3⟩ := h
  refine ⟨mul_nonneg (norm_nonneg _) h0, J, fun j => z * c j, l, ?_, h2, fun a ha => ?_⟩
  · simp only [norm_mul, ← mul_sum]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  · show _ = z * F a
    rw [← h3 a ha, mul_sum]; simp only [mul_assoc]

theorem rep_add {F G : A → ℂ} {D : ℕ} {B B' : ℝ} (h : Rep V wt P F D B) (h' : Rep V wt P G D B') :
    Rep V wt P (fun a => F a + G a) D (B + B') := by
  obtain ⟨h0, J, c, l, h1, h2, h3⟩ := h
  obtain ⟨h0', J', c', l', h1', h2', h3'⟩ := h'
  refine ⟨add_nonneg h0 h0', J + J', Fin.append c c', Fin.append l l', ?_, fun j => ?_, fun a ha => ?_⟩
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; exact add_le_add h1 h1'
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left] using h2 i
    · simpa only [Fin.append_right] using h2' i
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; rw [h3 a ha, h3' a ha]

theorem rep_mul {F G : A → ℂ} {D D' : ℕ} {B B' : ℝ} (h : Rep V wt P F D B) (h' : Rep V wt P G D' B') :
    Rep V wt P (fun a => F a * G a) (D + D') (B * B') := by
  obtain ⟨h0, J, c, l, h1, h2, h3⟩ := h
  obtain ⟨h0', J', c', l', h1', h2', h3'⟩ := h'
  let e : Fin J × Fin J' ≃ Fin (J * J') := finProdFinEquiv
  refine ⟨mul_nonneg h0 h0', J * J', fun k => c (e.symm k).1 * c' (e.symm k).2,
    fun k => l (e.symm k).1 ++ l' (e.symm k).2, ?_, fun k => ?_, fun a ha => ?_⟩
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, norm_mul]
    rw [Fintype.sum_prod_type]
    refine (le_of_eq ?_).trans (mul_le_mul h1 h1' (sum_nonneg fun _ _ => norm_nonneg _) h0)
    rw [sum_mul_sum]
  · simp only [List.map_append, List.sum_append]; exact add_le_add (h2 _) (h2' _)
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, List.map_append, List.prod_append]
    rw [Fintype.sum_prod_type, ← h3 a ha, ← h3' a ha, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem rep_sum {ι : Type} (s : Finset ι) (F : ι → A → ℂ) (D : ℕ) (B : ι → ℝ)
    (h : ∀ i ∈ s, Rep V wt P (F i) D (B i)) : Rep V wt P (fun a => ∑ i ∈ s, F i a) D (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_zero (V := V) (wt := wt) (P := P) D
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact rep_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem rep_prod {ι : Type} (s : Finset ι) (F : ι → A → ℂ) (D : ι → ℕ) (B : ι → ℝ)
    (h : ∀ i ∈ s, Rep V wt P (F i) (D i) (B i)) :
    Rep V wt P (fun a => ∏ i ∈ s, F i a) (∑ i ∈ s, D i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_const (V := V) (wt := wt) (P := P) 1
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact rep_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem rep_pow {F : A → ℂ} {D : ℕ} {B : ℝ} (h : Rep V wt P F D B) (e : ℕ) :
    Rep V wt P (fun a => F a ^ e) (D * e) (B ^ e) := by
  induction e with
  | zero => simpa using rep_const (V := V) (wt := wt) (P := P) 1
  | succ e ih => simpa only [pow_succ, Nat.mul_succ] using rep_mul ih h

end rep
section newton
variable {X A : Type} {V : X → A → ℂ} {wt : X → ℕ} {P : A → Prop} {N : ℕ}

theorem psum_eval (s : Fin N → ℂ) (k : ℕ) (hk : 0 < k) : ∑ i, s i ^ k = (-1) ^ (k + 1) * k * (univ.val.map s).esymm k -
    ∑ x ∈ antidiagonal k with x.1 ∈ Set.Ioo 0 k, (-1) ^ x.1 * (univ.val.map s).esymm x.1 * ∑ i, s i ^ x.2 := by
  have := congrArg (MvPolynomial.aeval (R := ℂ) s) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℂ k hk)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at this
  exact this

theorem geo_bd (k : ℕ) : (k : ℝ) + ∑ x ∈ antidiagonal k with x.1 ∈ Set.Ioo 0 k, (3 : ℝ) ^ x.2 ≤ 3 ^ k := by
  set S := {x ∈ antidiagonal k | x.1 ∈ Set.Ioo 0 k}
  have inj : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → x = y := fun x hx y hy e => by
    have a1 := mem_antidiagonal.1 (mem_filter.1 hx).1
    have a2 := mem_antidiagonal.1 (mem_filter.1 hy).1
    exact Prod.ext (by omega) e
  have h1 : ∑ x ∈ S, (3 : ℝ) ^ x.2 ≤ ∑ j ∈ range k, (3 : ℝ) ^ j := by
    rw [show (∑ x ∈ S, (3 : ℝ) ^ x.2) = ∑ j ∈ S.image Prod.snd, (3 : ℝ) ^ j from (sum_image inj).symm]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have := mem_antidiagonal.1 hx1
    have := (Set.mem_Ioo.1 hx2).1
    exact mem_range.2 (by omega)
  have h2 : ∑ j ∈ range k, (3 : ℝ) ^ j = (3 ^ k - 1) / 2 := by
    rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]; norm_num
  have h3 : ∀ m : ℕ, (m : ℝ) * 2 ≤ 3 ^ m + 1 := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ]; push_cast; nlinarith
  have := h3 k
  rw [h2] at h1; linarith

variable (t : A → Fin N → ℂ)

theorem newton_rep (hE : ∀ r, Rep V wt P (fun a => (univ.val.map (t a)).esymm r) r 1) :
    ∀ k, 0 < k → Rep V wt P (fun a => ∑ i, t a i ^ k) k (3 ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have T1 := rep_smul ((-1) ^ (k + 1) * (k : ℂ)) (hE k)
  have T2 : Rep V wt P (fun a => ∑ x ∈ antidiagonal k with x.1 ∈ Set.Ioo 0 k,
      (-1) ^ x.1 * (univ.val.map (t a)).esymm x.1 * ∑ i, t a i ^ x.2) k
      (∑ x ∈ antidiagonal k with x.1 ∈ Set.Ioo 0 k, (3 : ℝ) ^ x.2) := by
    refine rep_sum _ _ k _ fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have hs := mem_antidiagonal.1 hx1
    have hi := Set.mem_Ioo.1 hx2
    have h1 := rep_smul ((-1) ^ x.1) (rep_mul (hE x.1) (ih x.2 (by omega) (by omega)))
    exact rep_congr (rep_mono h1 (le_of_eq hs) (by simp)) fun a _ => by ring
  have T := rep_add T1 (rep_smul (-1) T2)
  refine rep_congr (rep_mono T le_rfl ?_) fun a _ => by rw [psum_eval (t a) k hk]; ring
  have := geo_bd k
  simpa [norm_mul, norm_pow] using this

theorem three_pow_add_one_le_four_pow (m : ℕ) (hm : 1 ≤ m) : (3 : ℝ) ^ m + 1 ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    have : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    nlinarith

theorem factor_rep (hE : ∀ r, Rep V wt P (fun a => (univ.val.map (t a)).esymm r) r 1) (m : ℕ) (hm : 0 < m)
    (δ : ℂ) (hδ : ‖δ‖ ≤ 1) :
    Rep V wt P (fun a => (∑ i, t a i ^ m - δ) / (Real.sqrt m : ℂ)) m (4 ^ m) := by
  have T := rep_smul ((Real.sqrt m : ℂ))⁻¹ (rep_add (newton_rep t hE m hm)
    (rep_mono (rep_smul (-1) (rep_const (V := V) (wt := wt) (P := P) δ)) (Nat.zero_le m) le_rfl))
  refine rep_congr (rep_mono T le_rfl ?_) fun a _ => by rw [div_eq_inv_mul]; ring
  have s1 : (1 : ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  have s2 : ‖((Real.sqrt m : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ s1
  have s3 : (3 : ℝ) ^ m + ‖(-1 : ℂ)‖ * ‖δ‖ ≤ 4 ^ m := by
    rw [norm_neg, norm_one, one_mul]; linarith [three_pow_add_one_le_four_pow m hm]
  calc _ ≤ 1 * ((3 : ℝ) ^ m + ‖(-1 : ℂ)‖ * ‖δ‖) :=
        mul_le_mul s2 le_rfl (by positivity) zero_le_one
    _ ≤ 4 ^ m := by rw [one_mul]; exact s3

end newton
section mono
variable {X A : Type} {V : X → A → ℂ} {wt : X → ℕ} {P : A → Prop} {N : ℕ}

theorem mono_rep (t : Bool → A → Fin N → ℂ)
    (hE : ∀ b r, Rep V wt P (fun a => (univ.val.map (t b a)).esymm r) r 1) (δ : Bool × ℕ+ → ℂ)
    (hδ : ∀ p, ‖δ p‖ ≤ 1) (ν : (Bool × ℕ+) →₀ ℕ) :
    Rep V wt P (fun a => ν.prod fun p e => ((∑ i, t p.1 a i ^ (p.2 : ℕ) - δ p) / (Real.sqrt (p.2 : ℕ) : ℂ)) ^ e)
      (∑ p ∈ ν.support, (p.2 : ℕ) * ν p) (4 ^ (∑ p ∈ ν.support, (p.2 : ℕ) * ν p)) := by
  have T := rep_prod ν.support
    (fun p a => ((∑ i, t p.1 a i ^ (p.2 : ℕ) - δ p) / (Real.sqrt (p.2 : ℕ) : ℂ)) ^ (ν p))
    (fun p => (p.2 : ℕ) * ν p) (fun p => ((4 : ℝ) ^ (p.2 : ℕ)) ^ (ν p))
    fun p _ => rep_pow (factor_rep (t p.1) (hE p.1) p.2 p.2.pos (δ p) (hδ p)) (ν p)
  rw [← prod_pow_eq_pow_sum]
  refine rep_congr (rep_mono T le_rfl (le_of_eq ?_)) fun a _ => rfl
  exact prod_congr rfl fun p _ => (pow_mul _ _ _).symm

end mono
end ArtinGaloisProofs.SatakePowerSumExpansion
