import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.RationalCurves.JordanDecomposition

open Matrix Polynomial

namespace MumfordTateTateForms

variable {n : ℕ}

section Forms

variable {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]

def tensorSlotPart {ι : Type} (w : (J → Fin n) → S) (e : ι → Matrix (Fin n) (Fin n) S) (f : J → ι)
    (I : J → Fin n) : S :=
  ∑ i : J → Fin n, w i * ∏ j, e (f j) (i j) (I j)

def weightDerivationLinear (X : Matrix (Fin n) (Fin n) S) :
    ((J → Fin n) → S) →ₗ[S] ((J → Fin n) → S) where
  toFun := der X
  map_add' u v := by
    funext I
    simp [der, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    funext I
    simp [der, Finset.mul_sum, mul_assoc]

theorem weightDerivationLinear_apply (X : Matrix (Fin n) (Fin n) S) (w : (J → Fin n) → S) :
    weightDerivationLinear X w = der X w := rfl

theorem tensorEval_one_matrix (w : (J → Fin n) → S) : ev w 1 = w := by
  funext I
  unfold ev
  rw [Finset.sum_eq_single I]
  · simp
  · intro i _ hi
    obtain ⟨j, hj⟩ : ∃ j, i j ≠ I j := by
      by_contra h
      push_neg at h
      exact hi (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply_ne hj]), mul_zero]
  · simp

theorem tensorEval_sum_smul_eq_sum_tensorSlotPart {ι : Type} [Fintype ι] [DecidableEq ι] (w : (J → Fin n) → S)
    (a : ι → S) (e : ι → Matrix (Fin n) (Fin n) S) :
    ev w (∑ s, a s • e s) = ∑ f : J → ι, (∏ j, a (f j)) • tensorSlotPart w e f := by
  funext I
  simp only [ev, tensorSlotPart, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => by ring

theorem sum_tensorSlotPart {ι : Type} [Fintype ι] [DecidableEq ι] (w : (J → Fin n) → S)
    (e : ι → Matrix (Fin n) (Fin n) S) (he : ∑ s, e s = 1) :
    ∑ f : J → ι, tensorSlotPart w e f = w := by
  have h := tensorEval_sum_smul_eq_sum_tensorSlotPart w (fun _ => (1 : S)) e
  simp only [one_smul, Finset.prod_const_one, he, tensorEval_one_matrix] at h
  exact h.symm

theorem tensorDerivation_tensorSlotPart {ι : Type} (X : Matrix (Fin n) (Fin n) S) (x : ι → S)
    (e : ι → Matrix (Fin n) (Fin n) S) (he : ∀ s, e s * X = x s • e s)
    (w : (J → Fin n) → S) (f : J → ι) :
    der X (tensorSlotPart w e f) = (∑ j, x (f j)) • tensorSlotPart w e f := by
  funext I
  simp only [der, tensorSlotPart, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∀ (i : J → Fin n) (b : Fin n), ∏ k, e (f k) (i k) (Function.update I j b k) =
      e (f j) (i j) b * ∏ k ∈ Finset.univ.erase j, e (f k) (i k) (I k) := by
    intro i b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hI : ∀ i : J → Fin n, ∏ k, e (f k) (i k) (I k) =
      e (f j) (i j) (I j) * ∏ k ∈ Finset.univ.erase j, e (f k) (i k) (I k) := by
    intro i
    have := hsplit i (I j)
    rwa [Function.update_eq_self] at this
  have hx : ∀ p, ∑ a, e (f j) p a * X a (I j) = x (f j) * e (f j) p (I j) := by
    intro p
    have := congrFun (congrFun (he (f j)) p) (I j)
    simpa [Matrix.mul_apply] using this
  simp_rw [hsplit, hI, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hx (i j)
  calc ∑ a, w i * (e (f j) (i j) a * ∏ k ∈ Finset.univ.erase j, e (f k) (i k) (I k)) * X a (I j)
      = (w i * ∏ k ∈ Finset.univ.erase j, e (f k) (i k) (I k)) *
          ∑ a, e (f j) (i j) a * X a (I j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by rw [this]; ring

theorem tensorDerivation_iterate_eq_sum_tensorSlotPart {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix (Fin n) (Fin n) S)
    (x : ι → S) (e : ι → Matrix (Fin n) (Fin n) S) (h1 : ∑ s, e s = 1)
    (he : ∀ s, e s * X = x s • e s) (w : (J → Fin n) → S) (k : ℕ) :
    (der X)^[k] w = ∑ f : J → ι, (∑ j, x (f j)) ^ k • tensorSlotPart w e f := by
  induction k with
  | zero => simp [sum_tensorSlotPart w e h1]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← weightDerivationLinear_apply, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, weightDerivationLinear_apply, tensorDerivation_tensorSlotPart X x e he, smul_smul, pow_succ]

theorem sum_eval_smul_tensorSlotPart {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix (Fin n) (Fin n) S)
    (x : ι → S) (e : ι → Matrix (Fin n) (Fin n) S) (h1 : ∑ s, e s = 1)
    (he : ∀ s, e s * X = x s • e s) (w : (J → Fin n) → S) (G : S[X]) :
    ∑ f : J → ι, G.eval (∑ j, x (f j)) • tensorSlotPart w e f =
      ∑ k ∈ Finset.range (G.natDegree + 1), G.coeff k • (der X)^[k] w := by
  simp_rw [tensorDerivation_iterate_eq_sum_tensorSlotPart X x e h1 he w, Polynomial.eval_eq_sum_range, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

end Forms

section Coeff

variable {S : Type} [CommRing S]

theorem coeff_zero_one_mul_of_coeff_zero_eq_one (f g : S[X]) (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) :
    (f * g).coeff 0 = 1 ∧ (f * g).coeff 1 = f.coeff 1 + g.coeff 1 := by
  refine ⟨by simp [Polynomial.mul_coeff_zero, hf, hg], ?_⟩
  rw [show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [hf, hg, add_comm]

theorem coeff_zero_one_pow_of_coeff_zero_eq_one (f : S[X]) (hf : f.coeff 0 = 1) (k : ℕ) :
    (f ^ k).coeff 0 = 1 ∧ (f ^ k).coeff 1 = k * f.coeff 1 := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ]
    obtain ⟨h0, h1⟩ := coeff_zero_one_mul_of_coeff_zero_eq_one _ _ ih.1 hf
    refine ⟨h0, ?_⟩
    rw [h1, ih.2]
    push_cast
    ring

theorem coeff_zero_one_prod_of_coeff_zero_eq_one {ι : Type} (s : Finset ι) (F : ι → S[X]) (hF : ∀ i ∈ s, (F i).coeff 0 = 1) :
    (∏ i ∈ s, F i).coeff 0 = 1 ∧ (∏ i ∈ s, F i).coeff 1 = ∑ i ∈ s, (F i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨h0, h1⟩ := coeff_zero_one_mul_of_coeff_zero_eq_one _ _ (hF a (Finset.mem_insert_self a s)) ih'.1
    exact ⟨h0, by rw [h1, ih'.2]⟩

theorem coeff_zero_one_one_sub_C_mul_X (r : S) :
    (1 - C r * X : S[X]).coeff 0 = 1 ∧ (1 - C r * X : S[X]).coeff 1 = -r := by
  constructor
  · simp [Polynomial.coeff_one]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X]
    simp [Polynomial.coeff_one]

end Coeff

end MumfordTateTateForms
