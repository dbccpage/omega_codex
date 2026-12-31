import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Statement

open Matrix Fintype Polynomial
open scoped Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.TX
open JetModuleSystems
open MumfordTateTateForms.N (Tri)
variable {A A' O K V ν : Type} [CommRing A] [CommRing A'] [CommRing O] [CommRing K] [Fintype V] [DecidableEq V] [Fintype ν] [DecidableEq ν] {e : V → ℕ}
def kp (M : ∀ u, Matrix (Fin (e u)) (Fin (e u)) A) : Matrix (ExponentBox₅ e) (ExponentBox₅ e) A := fun s m => ∏ u, M u (s u) (m u)
theorem kroneckerPi_mul₂ (M M' : ∀ u, Matrix (Fin (e u)) (Fin (e u)) A) : kp M * kp M' = kp fun u => M u * M' u := by
  ext s t; simp only [kp, Matrix.mul_apply, Finset.prod_univ_sum, piFinset_univ, Finset.prod_mul_distrib]
theorem kroneckerProd_smul (c : V → A) : kp (e := e) (fun u => c u • (1 : Matrix _ _ A)) = (∏ u, c u) • (1 : Matrix _ _ A) := by
  ext s t
  by_cases h : s = t
  · simp [kp, h]
  · obtain ⟨u, k⟩ := Function.ne_iff.1 h
    rw [kp, Finset.prod_eq_zero (Finset.mem_univ u) (by simp [k])]; simp [h]
def sh (n : ℕ) (x : A) : Matrix (Fin n) (Fin n) A := fun b m => (m : ℕ).choose b * x ^ (m - b : ℕ)
theorem sh_zero (n : ℕ) : sh n (0 : A) = (1 : A) • (1 : Matrix _ _ A) := by
  ext b m
  rcases lt_trichotomy b m with h | rfl | h
  · simp [sh, h.ne, (Nat.sub_pos_of_lt h).ne']
  · simp [sh]
  · simp [sh, h.ne', Nat.choose_eq_zero_of_lt h]
theorem sh_mul (n : ℕ) (x s : A) : sh n x * sh n s = sh n (x + s) := by
  ext b m
  have := congrArg (coeff · b) (add_pow (X + C x) (C s) m)
  simp only [add_assoc, ← C_add, coeff_X_add_C_pow, finset_sum_coeff, ← C_pow, coeff_mul_natCast, coeff_mul_C] at this
  simp only [sh, Matrix.mul_apply]
  rw [mul_comm, this, Fin.sum_univ_eq_sum_range fun i => (i.choose b : A) * x ^ (i - b) * ((m : ℕ).choose i * s ^ (m - i : ℕ))]
  exact ((Finset.sum_subset (Finset.range_mono m.2) fun i _ k => by
    rw [Nat.choose_eq_zero_of_lt (n := m) (by simpa using k)]; simp).symm.trans (Finset.sum_congr rfl fun _ _ => by ring))
def e1 (n : ℕ) (N x : A) : Matrix (Fin n) (Fin n) A := fun s m => N ^ (n - m : ℕ) * (x + N * (s : ℕ)) ^ (m : ℕ)
theorem desc (s i : ℕ) : ∏ r ∈ Finset.range i, ((s : A) - r) = i.factorial * s.choose i := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction i with
  | zero => simp
  | succ i h =>
    rw [Finset.prod_range_succ, h, Nat.descFactorial_succ]
    rcases le_or_gt i s with k | k
    · rw [Nat.cast_mul, Nat.cast_sub k, mul_comm]
    · simp [Nat.descFactorial_of_lt k]
theorem e1_inv (n : ℕ) (N x : A) : ∃ I : Matrix (Fin n) (Fin n) A, e1 n N x * I = (N ^ n * N ^ n * n.factorial : A) • (1 : Matrix _ _ A) := by
  let P := fun i : Fin n => ∏ r ∈ Finset.range i, (X - C (x + N * (r : ℕ)) : A[X])
  have a : e1 n N x * (Matrix.of fun m i : Fin n => N ^ (m : ℕ) * (P i).coeff m * (N ^ (n - i : ℕ) * (n.factorial / (i : ℕ).factorial : ℕ))) =
      (N ^ n * N ^ n * n.factorial : A) • (sh n (1 : A))ᵀ := by
    ext s i
    have d : (P i).natDegree < n := by
      have a := natDegree_prod_le (Finset.range i) fun r : ℕ => X - C (x + N * r)
      have b := Finset.sum_le_card_nsmul (Finset.range i) (fun r : ℕ => (X - C (x + N * r)).natDegree) 1 fun r _ => natDegree_X_sub_C_le (x + N * r)
      exact (a.trans b).trans_lt (by simp)
    have v : (P i).eval (x + N * (s : ℕ)) = N ^ (i : ℕ) * ((i : ℕ).factorial * (s : ℕ).choose i) := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C, add_sub_add_left_eq_sub, ← mul_sub, Finset.prod_mul_distrib, desc, Finset.prod_const, Finset.card_range]
    rw [eval_eq_sum_range' d, ← Fin.sum_univ_eq_sum_range fun m => (P i).coeff m * (x + N * (s : ℕ)) ^ m] at v
    have f : (n.factorial : A) = (i : ℕ).factorial * (n.factorial / (i : ℕ).factorial : ℕ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial i.2.le)]
    have p : ∀ m : Fin n, N ^ n = N ^ (n - m : ℕ) * N ^ (m : ℕ) := fun m => (pow_sub_mul_pow _ m.2.le).symm
    trans N ^ n * (N ^ (n - i : ℕ) * (n.factorial / (i : ℕ).factorial : ℕ)) * ∑ m : Fin n, (P i).coeff m * (x + N * (s : ℕ)) ^ (m : ℕ)
    · rw [Finset.mul_sum, Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ => ?_; rw [p m, e1, of_apply]; ring
    · rw [v, Matrix.smul_apply, transpose_apply, sh, one_pow, smul_eq_mul]
      generalize (n.factorial / (i : ℕ).factorial : ℕ) = q at f ⊢
      rw [f]; nth_rewrite 3 [p i]; ring
  exact ⟨_ * (sh n (-1))ᵀ, by rw [← Matrix.mul_assoc, a, smul_mul_assoc, ← transpose_mul, sh_mul, neg_add_cancel, sh_zero, one_smul, transpose_one]⟩
variable (e) in
def GridEvaluationMatrix (N : A) (x : V → A) : Matrix (ExponentBox₅ e) (ExponentBox₅ e) A := kp fun u => e1 _ N (x u)
variable (e) in
def SecondGridMatrix (N : A) (x : V → A) : Matrix (ExponentBox₅ e) (ExponentBox₅ e) A := kp fun u => (e1_inv _ N (x u)).choose
theorem gridEval_mul_gridInverse (N : A) (x : V → A) : GridEvaluationMatrix e N x * SecondGridMatrix e N x = (∏ u, N ^ e u * N ^ e u * (e u).factorial : A) • (1 : Matrix _ _ A) := by
  rw [GridEvaluationMatrix, SecondGridMatrix, kroneckerPi_mul₂, ← kroneckerProd_smul]; exact congrArg kp (funext fun u => (e1_inv _ N (x u)).choose_spec)
theorem gridEval_mul_gridInverse_apply_eq_zero (N : A) {x x' : V → A} {u} (h : x' u = x u) {s t : ExponentBox₅ e} (k : s u ≠ t u) : (GridEvaluationMatrix e N x' * SecondGridMatrix e N x) s t = 0 := by
  rw [GridEvaluationMatrix, SecondGridMatrix, kroneckerPi_mul₂, kp, Finset.prod_eq_zero (Finset.mem_univ u) (by rw [h, (e1_inv _ N (x u)).choose_spec]; simp [k])]
theorem Ev_mul (N : A) (x : V → A) (s m : ExponentBox₅ e) : GridEvaluationMatrix e N (fun u => N * x u) s m = (∏ u, N ^ e u) * ∏ u, (x u + (s u : ℕ)) ^ (m u : ℕ) := by
  simp only [GridEvaluationMatrix, kp, e1, ← Finset.prod_mul_distrib, ← mul_add, mul_pow, ← mul_assoc, pow_sub_mul_pow _ (Fin.is_lt _).le]
theorem rel_Ev {M M' : Type} [Ring M] [Ring M'] (φ : A →+* M) (φ' : A' →+* M') (r : Subring (M × M')) {N N'} {x : V → A} {x' : V → A'} (h : (φ N, φ' N') ∈ r)
    (k : ∀ u, (φ (x u), φ' (x' u)) ∈ r) (s m : ExponentBox₅ e) : (φ (GridEvaluationMatrix e N x s m), φ' (GridEvaluationMatrix e N' x' s m)) ∈ r := by
  have h' : (N, N') ∈ r.comap (φ.prodMap φ') := h
  have k' : ∀ u, (x u, x' u) ∈ r.comap (φ.prodMap φ') := k
  have : φ.prodMap φ' (GridEvaluationMatrix e (N, N') (fun u => (x u, x' u)) s m) ∈ r := Subring.mem_comap.1 <|
    prod_mem fun u _ => mul_mem (pow_mem h' _) (pow_mem (add_mem (k' u) (mul_mem h' (natCast_mem _ _))) _)
  convert this using 1
  refine Prod.ext (congrArg φ ?_) (congrArg φ' ?_) <;> simp [GridEvaluationMatrix, kp, e1, Prod.fst_prod, Prod.snd_prod]
variable {ν' B : Type} [Fintype ν'] [DecidableEq ν'] [Fintype B] [DecidableEq B]
def intertwinedPairs₂ (t : Matrix ν' ν O) : Subring (Matrix ν ν O × Matrix ν' ν' O) where
  carrier := {p | t * p.1 = p.2 * t}
  mul_mem' {a b} h k := show t * (a.1 * b.1) = a.2 * b.2 * t by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, k, Matrix.mul_assoc]
  one_mem' := by simp
  add_mem' {a b} h k := show t * (a.1 + b.1) = (a.2 + b.2) * t by rw [Matrix.mul_add, h, k, Matrix.add_mul]
  zero_mem' := by simp
  neg_mem' {a} h := show t * (-a.1) = -a.2 * t by rw [Matrix.mul_neg, h, Matrix.neg_mul]
theorem tri_smul (d : ν → ℕ) (c : O) : Tri d d (c • (1 : Matrix ν ν O)) (c • (1 : Matrix ν ν O)) := fun a b => by
  by_cases h : a = b <;> simp [h]
def rT (O : Type) [CommRing O] (d : ν → ℕ) : Subring (Matrix ν ν O × Matrix ν ν O) where
  carrier := {p | Tri d d p.1 p.2}
  mul_mem' {s t} h k a b := ⟨fun l => Finset.sum_eq_zero fun c _ => by
      rcases lt_or_ge (d a) (d c) with m | m
      · simp [(h a c).1 m]
      · simp [(k c b).1 (m.trans_lt l)], by
    show ∑ c, s.2 a c * t.2 c b = if _ then ∑ c, s.1 a c * t.1 c b else 0
    simp only [(h _ _).2, (k _ _).2]
    split_ifs with l
    · refine Finset.sum_congr rfl fun c _ => ?_
      rcases lt_trichotomy (d a) (d c) with m | m | m
      · simp [(h a c).1 m]
      · simp [m, m.symm.trans l]
      · simp [(k c b).1 (m.trans_eq l)]
    · exact Finset.sum_eq_zero fun c _ => by
        by_cases m : d a = d c
        · rw [if_neg (m ▸ l : ¬d c = d b), mul_zero]
        · rw [if_neg m, zero_mul]⟩
  one_mem' := by simpa using tri_smul d (1 : O)
  add_mem' {s t} h k a b := ⟨fun l => by simp [(h a b).1 l, (k a b).1 l], by by_cases l : d a = d b <;> simp [(h a b).2, (k a b).2, l]⟩
  zero_mem' := by simpa using tri_smul d (0 : O)
  neg_mem' {s} h a b := ⟨fun l => by simp [(h a b).1 l], by by_cases l : d a = d b <;> simp [(h a b).2, l]⟩
variable (φ : A →+* Matrix ν ν O) (M M' : Matrix B B A)
def swapFactorsMatrix : Matrix ((Unit × ν) × B) ((Unit × B) × ν) O := fun y x => φ (M y.2 x.1.2) y.1.2 x.2
def atI : Matrix ((Unit × B) × ν) ((Unit × ν) × B) O := fun x y => φ (M x.1.2 y.2) x.2 y.1.2
theorem swapFactorsMatrix_mul_apply (y z) : (swapFactorsMatrix φ M * atI φ M') y z = φ ((M * M') y.2 z.2) y.1.2 z.1.2 := by
  simp [swapFactorsMatrix, atI, Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
theorem swapFactorsMatrix_gridEval_mul_inverse {N} {c : O} (h : φ N = c • (1 : Matrix _ _ O)) (x : V → A) :
    swapFactorsMatrix φ (GridEvaluationMatrix e N x) * atI φ (SecondGridMatrix e N x) = (∏ u, c ^ e u * c ^ e u * (e u).factorial : O) • (1 : Matrix _ _ O) := by
  have : φ (∏ u, N ^ e u * N ^ e u * (e u).factorial) = algebraMap O _ (∏ u, c ^ e u * c ^ e u * (e u).factorial) := by
    rw [← Algebra.algebraMap_eq_smul_one] at h
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, map_mul, map_pow, map_natCast, h]
  ext y z
  rw [swapFactorsMatrix_mul_apply, gridEval_mul_gridInverse]
  by_cases k : y.2 = z.2
  · simp [k, this, Algebra.algebraMap_eq_smul_one, one_apply, Prod.ext_iff]
  · simp [k, one_apply, Prod.ext_iff]
theorem kronecker_mul_swapFactorsMatrix {φ' : A' →+* Matrix ν' ν' O} {M' : Matrix B B A'} {t : Matrix ν' ν O} (h : ∀ s m, t * φ (M s m) = φ' (M' s m) * t) :
    ((1 : Matrix Unit Unit O) ⊗ₖ t) ⊗ₖ (1 : Matrix B B O) * swapFactorsMatrix φ M = swapFactorsMatrix φ' M' * (1 : Matrix (Unit × B) _ O) ⊗ₖ t := by
  ext y x
  simpa [swapFactorsMatrix, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, Prod.ext_iff] using congrFun₂ (h y.2 x.1.2) y.1.2 x.2
theorem ex_lift (f : O →+* K) (i : Function.Injective f) (ψ : A →+* Matrix ν ν K) : ∃ (S : Subring A) (φ : S →+* Matrix ν ν O) (l : A → S),
    ∀ p (t : Matrix ν ν O), t.map f = ψ p → φ (l p) = t := by
  have j : Function.Injective (f.mapMatrix (m := ν)) := Matrix.map_injective i
  let q := RingEquiv.ofBijective (f.mapMatrix (m := ν)).rangeRestrict ⟨fun _ _ h => j (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  classical
  exact ⟨f.mapMatrix.range.comap ψ, q.symm.toRingHom.comp (ψ.restrict _ _ fun _ => id), fun p => if h : _ then ⟨p, h⟩ else 0, fun p t a => by
    have m : p ∈ f.mapMatrix.range.comap ψ := ⟨t, a⟩
    simp only [dif_pos m]
    exact q.symm_apply_eq.2 (Subtype.ext a.symm)⟩
def sf (ψ : PolynomialModuleStructure V K ν) (s : V → ℕ) : PolynomialModuleStructure V K ν := ψ.comp (MvPolynomial.aeval fun u => .X u + (s u : MvPolynomial V K))
def shB (K : Type) [CommRing K] (e : V → ℕ) (s : V → K) : Matrix (Unit × ExponentBox₅ e) (Unit × ExponentBox₅ e) K := fun y x => kp (fun u => sh _ (s u)) y.2 x.2
theorem boxShiftMatrix_mul (s t : V → K) : shB K e s * shB K e t = shB K e (s + t) := by
  ext y x
  simpa [shB, Matrix.mul_apply, Fintype.sum_prod_type, sh_mul] using congrFun₂ (kroneckerPi_mul₂ (fun u => sh (e u) (s u)) fun u => sh (e u) (t u)) y.2 x.2
theorem boxShiftMatrix_zero : shB K e 0 = 1 := by
  ext y x; simp only [shB, Pi.zero_apply, sh_zero, kroneckerProd_smul]; simp [one_apply, Prod.ext_iff]
theorem tau_eq (ψ : PolynomialModuleStructure V K ν) : tau Unit e ψ = swapFactorsMatrix ψ.toRingHom (kp fun u => sh _ (.X u)) := by
  ext y x
  simp [tau, swapFactorsMatrix, kp, sh, MvPolynomial.monomial_eq, Finsupp.prod_fintype, Finset.prod_mul_distrib, mon]
theorem tau_mul_boxShiftMatrix (ψ : PolynomialModuleStructure V K ν) (s : V → ℕ) : tau Unit e ψ * shB K e (s ·) ⊗ₖ (1 : Matrix ν ν K) = tau Unit e (sf ψ s) := by
  ext y x
  have a := congrFun₂ (kroneckerPi_mul₂ (fun u => sh (e u) (MvPolynomial.X u : MvPolynomial V K)) fun u => sh (e u) (s u)) y.2 x.1.2
  have b : ∀ m, kp (fun u => sh (e u) (s u : MvPolynomial V K)) m x.1.2 = algebraMap K _ (kp (fun u => sh (e u) (s u : K)) m x.1.2) := fun m => by simp [kp, sh]
  have c : sf ψ s (kp (fun u => sh (e u) (.X u)) y.2 x.1.2) = ψ (kp (fun u => sh (e u) (.X u + s u)) y.2 x.1.2) := congrArg ψ (by simp [kp, sh])
  simp only [sh_mul, Matrix.mul_apply, b] at a
  simp only [tau_eq, swapFactorsMatrix, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, c, ← a, map_sum, map_mul, AlgHom.commutes]
  simp [swapFactorsMatrix, shB, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, Matrix.sum_apply, Algebra.algebraMap_eq_smul_one, mul_comm]
def blockDiagonalModule (ψ : B → PolynomialModuleStructure V K ν) : PolynomialModuleStructure V K (ν × B) :=
  { (blockDiagonalRingHom ν B K).comp (Pi.ringHom fun q => (ψ q).toRingHom) with
    commutes' := fun r => by
      show blockDiagonal (fun q => ψ q (algebraMap _ _ r)) = _
      simp only [AlgHom.commutes]
      simp only [Algebra.algebraMap_eq_smul_one, ← blockDiagonal_one, ← blockDiagonal_smul]; rfl }
theorem cyclic_blockDiagonal_eq_swapFactorsMatrix (ψ : PolynomialModuleStructure V K ν) : MumfordTateTateForms.N.mx K (fun a : Unit × ν × ExponentBox₅ e => ((a.1, a.2.1), a.2.2)) * cyc Unit e (blockDiagonalModule fun s : ExponentBox₅ e => sf ψ (s ·)) (MumfordTateTateForms.N.mx K Prod.fst)ᵀ =
    swapFactorsMatrix ψ.toRingHom (GridEvaluationMatrix e 1 .X) := by
  ext y x
  have c : ∀ s : ExponentBox₅ e, sf ψ (s ·) (MvPolynomial.monomial (mon x.1.2) 1) = ψ (GridEvaluationMatrix e 1 .X s x.1.2) := fun s => congrArg ψ (by
    refine (MvPolynomial.aeval_monomial _ _ _).trans ?_; simp [GridEvaluationMatrix, kp, e1, Finsupp.prod_fintype, mon])
  have d : ∀ p, (blockDiagonalModule fun s : ExponentBox₅ e => sf ψ (s ·)) p = blockDiagonal fun s : ExponentBox₅ e => sf ψ (s ·) p := fun _ => rfl
  simp [MumfordTateTateForms.N.mx, cyc, Matrix.mul_apply, Fintype.sum_prod_type, d, c, blockDiagonal_apply, swapFactorsMatrix, Prod.ext_iff, ite_and]

end TranscendenceDegreeOne.E.TX
