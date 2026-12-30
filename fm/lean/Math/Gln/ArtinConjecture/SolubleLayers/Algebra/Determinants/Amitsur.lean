import Mathlib

namespace ArtinSoluble.Amitsur

open Polynomial Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {B B' : Type} [CommRing B] [CommRing B']

theorem eval₂_charpolyRev (M : Matrix n n B) (f : B →+* B') (x : B') :
    M.charpolyRev.eval₂ f x = (1 - x • M.map f).det := by
  rw [charpolyRev, ← coe_eval₂RingHom, RingHom.map_det, map_sub, map_one]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, coe_eval₂RingHom, eval₂_mul,
    eval₂_X, eval₂_C]

theorem eval_charpolyRev (M : Matrix n n B) (x : B) : M.charpolyRev.eval x = (1 - x • M).det := by
  simpa using eval₂_charpolyRev M (RingHom.id B) x

theorem charpolyRev_map (M : Matrix n n B) (f : B →+* B') :
    (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [Polynomial.map, eval₂_charpolyRev, charpolyRev]
  rfl

theorem charpolyRev_smul (M : Matrix n n B) (a : B) :
    (a • M).charpolyRev = M.charpolyRev.comp (C a * X) := by
  rw [Polynomial.comp, eval₂_charpolyRev, charpolyRev]
  congr 2
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, map_apply, smul_eq_mul, C_mul]
  ring

theorem charpolyRev_mul_comm {m : Type} [Fintype m] [DecidableEq m] (M : Matrix n m B) (N : Matrix m n B) :
    (M * N).charpolyRev = (N * M).charpolyRev := by
  simp only [charpolyRev, Matrix.map_mul]
  rw [← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]

noncomputable def polys (R : Subring B) : Subring B[X] := liftsRing R.subtype

theorem mem_polys {R : Subring B} {f : B[X]} : f ∈ polys R ↔ ∀ k, f.coeff k ∈ R := by
  rw [polys, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  simp

theorem comp_mem {R : Subring B} {f g : B[X]} (hf : f ∈ polys R) (hg : g ∈ polys R) : f.comp g ∈ polys R := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  exact ⟨f.comp g, Polynomial.map_comp _ _ _⟩

theorem X_mem (R : Subring B) : X ∈ polys R := ⟨X, by simp⟩

variable {Y : Type} [Ring Y] (ρ : Y →+* Matrix n n B) (R : Subring B)

private noncomputable def E : Y[X] →+* Matrix n n B[X] :=
  (matPolyEquiv.symm : (Matrix n n B)[X] ≃ₐ[B] _).toRingHom.comp (mapRingHom ρ)

private theorem E_X_pow_mul (k : ℕ) (v : Y[X]) : E ρ (X ^ k * v) = (X ^ k : B[X]) • E ρ v := by
  have : E ρ X = (X : B[X]) • 1 := by simp [E, smul_one_eq_diagonal]
  rw [map_mul, map_pow, this, _root_.smul_pow, one_pow, smul_one_mul]

private theorem det_E (k : ℕ) (y : Y) : (E ρ (1 + X ^ k * C y)).det = (ρ y).charpolyRev.comp (-X ^ k) := by
  rw [Polynomial.comp, eval₂_charpolyRev, map_add, E_X_pow_mul]
  simp [E]

private theorem mul_aux (k : ℕ) (v w : Y[X]) :
    (1 + X ^ k * v) * (1 + X ^ k * w) = 1 + X ^ k * (w + v * (1 + X ^ k * w)) := by noncomm_ring

theorem charpolyRev_mem (h : ∀ y : Y, y ∈ AddSubmonoid.closure {z | ∀ k, (ρ z).charpolyRev.coeff k ∈ R})
    (y : Y) (k : ℕ) : (ρ y).charpolyRev.coeff k ∈ R := by
  have h1 (k : ℕ) (z : Y) : ∃ v : Y[X], v.coeff 0 = z ∧ (E ρ (1 + X ^ (k + 1) * v)).det ∈ polys R := by
    induction h z using AddSubmonoid.closure_induction with
    | mem z hz =>
      refine ⟨C z, by simp, ?_⟩
      rw [det_E]
      exact comp_mem (mem_polys.2 hz) (neg_mem (pow_mem (X_mem R) _))
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨v, rfl, hv⟩ := ha
      obtain ⟨w, rfl, hw⟩ := hb
      refine ⟨w + v * (1 + X ^ (k + 1) * w), by simp [add_comm], ?_⟩
      rw [← mul_aux, map_mul, det_mul]
      exact mul_mem hv hw
  have h2 (k : ℕ) : ∃ u v : Y[X], (E ρ u).det ∈ polys R ∧ (1 + X ^ 1 * C (-y)) * u = 1 + X ^ (k + 1) * v := by
    induction k with
    | zero => exact ⟨1, C (-y), by simp⟩
    | succ k ih =>
      obtain ⟨u, v, hu, e⟩ := ih
      obtain ⟨w, hw0, hw⟩ := h1 k (-v.coeff 0)
      obtain ⟨v', hv'⟩ : X ∣ w + v * (1 + X ^ (k + 1) * w) := X_dvd_iff.2 (by simp [hw0])
      refine ⟨u * (1 + X ^ (k + 1) * w), v', by rw [map_mul, det_mul]; exact mul_mem hu hw, ?_⟩
      rw [← mul_assoc, e, mul_aux, hv', pow_succ X (k + 1), mul_assoc]
  induction k using Nat.strong_induction_on with | _ k ih =>
  obtain ⟨u, v, hu, e⟩ := h2 k
  have e := congrArg (fun f => (E ρ f).det) e
  rw [map_mul, det_mul, det_E, map_add, map_one, E_X_pow_mul, det_one_add_smul, map_neg, ← neg_one_smul B,
    charpolyRev_smul, comp_assoc] at e
  have hd : X ^ (k + 1) ∣ (ρ y).charpolyRev * (E ρ u).det - 1 := by
    simp only [map_neg, map_one, neg_mul, one_mul, pow_one, neg_comp, X_comp, neg_neg, comp_X] at e
    rw [e, add_assoc, add_sub_cancel_left, sq, ← mul_assoc, ← add_mul]
    exact dvd_mul_left _ _
  rw [X_pow_dvd_iff] at hd
  have h0 : (E ρ u).det.coeff 0 = 1 := by
    simpa [coeff_zero_eq_eval_zero, sub_eq_zero] using hd 0 k.succ_pos
  have hk := hd k k.lt_succ_self
  rw [coeff_sub, sub_eq_zero, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, h0, mul_one] at hk
  rw [eq_sub_of_add_eq' hk]
  exact sub_mem (mem_polys.1 (one_mem _) k)
    (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) (mem_polys.1 hu _))

theorem det_mem (h : ∀ y k, (ρ y).charpolyRev.coeff k ∈ R) (y : Y) : (ρ y).det ∈ R := by
  have := eval_charpolyRev (ρ (1 - y)) 1
  rw [one_smul, ← ρ.map_one, ← map_sub, sub_sub_cancel, eval_eq_sum_range] at this
  rw [← this]
  exact sum_mem fun i _ => by simpa only [one_pow, mul_one] using h (1 - y) i

theorem det_comp_mem {m : Type} [Fintype m] [DecidableEq m] (h : ∀ y k, (ρ y).charpolyRev.coeff k ∈ R)
    (M : Matrix m m Y) : (comp m m n n B (M.map ρ)).det ∈ R := by
  let σ : Matrix m m Y →+* Matrix (m × n) (m × n) B := (compRingEquiv m n B).toRingHom.comp ρ.mapMatrix
  refine det_mem σ R (charpolyRev_mem σ R fun M => ?_) M
  rw [matrix_eq_sum_single M]
  refine sum_mem fun i _ => sum_mem fun j _ => AddSubmonoid.subset_closure fun k => ?_
  let U : Matrix (m × n) n B := of fun a b => if i = a.1 then ρ (M i j) a.2 b else 0
  let V : Matrix n (m × n) B := of fun a b => if a = b.2 then if j = b.1 then 1 else 0 else 0
  have e1 : σ (single i j (M i j)) = U * V := by
    ext a b
    by_cases h1 : i = a.1 <;> by_cases h2 : j = b.1 <;> simp [σ, U, V, mul_apply, single, h1, h2]
  have e2 : V * U = ρ (if i = j then M i j else 0) := by
    ext a b
    by_cases h1 : i = j <;> simp [U, V, mul_apply, Fintype.sum_prod_type, h1, eq_comm]
  rw [e1, charpolyRev_mul_comm, e2]
  exact h _ _

theorem charpolyRev_mem_of_adjoin {G A : Type} [Monoid G] [CommRing A] [Algebra A B]
    (hA : ∀ a, algebraMap A B a ∈ R) (r : G →* Matrix n n B) (h : ∀ g k, (r g).charpolyRev.coeff k ∈ R)
    {y : Matrix n n B} (hy : y ∈ Algebra.adjoin A (Set.range r)) (k : ℕ) : y.charpolyRev.coeff k ∈ R := by
  let σ := MonoidAlgebra.lift A (Matrix n n B) G r
  obtain ⟨z, rfl⟩ : y ∈ σ.range :=
    Algebra.adjoin_le (S := σ.range) (by rintro _ ⟨g, rfl⟩; exact ⟨MonoidAlgebra.of A G g, by simp [σ]⟩) hy
  refine charpolyRev_mem σ.toRingHom R (fun z => ?_) z k
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | single g a =>
    refine AddSubmonoid.subset_closure fun k => ?_
    have : σ.toRingHom (MonoidAlgebra.single g a) = algebraMap A B a • r g := by simp [σ]
    rw [this, charpolyRev_smul, comp_C_mul_X_coeff]
    exact mul_mem (h g k) (pow_mem (hA a) k)

theorem compare (ρ ρ' : Y →+* Matrix n n B)
    (h : ∀ y : Y, y ∈ AddSubmonoid.closure {z | (ρ z).charpolyRev = (ρ' z).charpolyRev}) :
    (∀ y, (ρ y).charpolyRev = (ρ' y).charpolyRev) ∧ ∀ {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m Y),
      (comp m m n n B (M.map ρ)).det = (comp m m n n B (M.map ρ')).det := by
  let σ : Y →+* Matrix n n (B × B) :=
    { toFun y := of fun i j => (ρ y i j, ρ' y i j)
      map_one' := by ext i j <;> by_cases h : i = j <;> simp [h, one_apply]
      map_mul' a b := by ext i j <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
      map_zero' := by ext i j <;> simp
      map_add' a b := by ext i j <;> simp }
  let R := (RingHom.fst B B).eqLocus (RingHom.snd B B)
  have key (y : Y) : (ρ y).charpolyRev = (ρ' y).charpolyRev ↔ ∀ k, (σ y).charpolyRev.coeff k ∈ R := by
    rw [show ρ y = (σ y).map (RingHom.fst B B) from rfl, show ρ' y = (σ y).map (RingHom.snd B B) from rfl,
      charpolyRev_map, charpolyRev_map, Polynomial.ext_iff]
    simp only [coeff_map]
    rfl
  have H := charpolyRev_mem σ R (by simpa only [key] using h)
  refine ⟨fun y => (key y).2 (H y), fun M => ?_⟩
  have : RingHom.fst B B _ = RingHom.snd B B _ := det_comp_mem σ R H M
  rwa [RingHom.map_det, RingHom.map_det] at this

end ArtinSoluble.Amitsur
