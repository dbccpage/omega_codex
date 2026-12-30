import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Defs
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

section fNdAux
variable {R S β : Type} [CommRing R] [CommRing S] [Fintype β] [DecidableEq β] (y : R →+* S) (fr : β → S)

def matrixRepresents (M : Matrix β β R) (s : S) : Prop := ∀ i, s * fr i = ∑ x, y (M x i) * fr x

theorem matrixRepresents_one : matrixRepresents y fr 1 1 := by
  intro i
  simp [Matrix.one_apply, apply_ite y]

theorem matrixRepresents_mul {M N : Matrix β β R} {s t : S} (hM : matrixRepresents y fr M s) (hN : matrixRepresents y fr N t) :
    matrixRepresents y fr (M * N) (s * t) := by
  intro i
  have e1 : s * t * fr i = ∑ x, y (N x i) * (s * fr x) := by
    rw [mul_assoc, hN i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hM' : ∀ x, s * fr x = ∑ z, y (M z x) * fr z := hM
  rw [e1]
  simp_rw [hM', Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matrixRepresents_pow {M : Matrix β β R} {s : S} (hM : matrixRepresents y fr M s) (n : ℕ) :
    matrixRepresents y fr (M ^ n) (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact matrixRepresents_one y fr
  | succ n ih => rw [pow_succ, pow_succ]; exact matrixRepresents_mul y fr ih hM

theorem matrixRepresents_smul {M : Matrix β β R} {s : S} (hM : matrixRepresents y fr M s) (r : R) :
    matrixRepresents y fr (r • M) (y r * s) := by
  intro i
  rw [mul_assoc, hM i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem matrixRepresents_sum {ι : Type} (t : Finset ι) (M : ι → Matrix β β R) (s : ι → S)
    (hs : ∀ j ∈ t, matrixRepresents y fr (M j) (s j)) : matrixRepresents y fr (∑ j ∈ t, M j) (∑ j ∈ t, s j) := by
  intro i
  rw [Finset.sum_mul, Finset.sum_congr rfl fun j hj => hs j hj i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply, map_sum, Finset.sum_mul]

theorem matrixRepresents_unique (hind : ∀ p : β → R, ∑ i, y (p i) * fr i = 0 → p = 0) {M N : Matrix β β R} {s : S}
    (hM : matrixRepresents y fr M s) (hN : matrixRepresents y fr N s) : M = N := by
  ext x i
  have := congrFun (hind (fun x => M x i - N x i) ?_) x
  · simpa [sub_eq_zero] using this
  · simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, ← hM i, ← hN i, sub_self]

theorem matrixRepresents_mulVec {M : Matrix β β R} {s : S} (hM : matrixRepresents y fr M s) (w : β → R) :
    ∑ x, y ((M *ᵥ w) x) * fr x = s * ∑ i, y (w i) * fr i := by
  have e1 : s * ∑ i, y (w i) * fr i = ∑ i, y (w i) * ∑ x, y (M x i) * fr x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hM i]; ring
  rw [e1]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end fNdAux

theorem trace_mul_mul_eq_sum_traceForm_mulVec {R β : Type} [CommRing R] [Fintype β] [DecidableEq β] (a : Option β → Matrix β β R) (u v : β → R) :
    trace (a none * (∑ x, v x • a (some x)) * (∑ x, u x • a (some x))) = ∑ x, v x * (fT a *ᵥ u) x := by
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Matrix.mulVec, dotProduct, fT]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem finiteAlgebraMatrixProperty_holds : FiniteAlgebraMatrixProperty := by
  intro R S β _ _ _ _ _ _ _ y fr h a h0 hrep hind hq
  have hA : ∀ c, matrixRepresents y fr (a c) (h * c.elim 1 fr) := fun c i => hrep c i
  have hAn : matrixRepresents y fr (a none) h := fun i => by
    have := hrep none i
    rwa [Option.elim_none, mul_one] at this
  have hAs : ∀ c, matrixRepresents y fr (a (some c)) (h * fr c) := fun c i => by
    have := hrep (some c) i
    rwa [Option.elim_some] at this
  have hfalg : FAlg a := by
    refine ⟨fun c i => ?_, fun c i x => ?_, fun c c' => ?_⟩
    · apply matrixRepresents_unique y fr hind (matrixRepresents_mul y fr (hA c) (hAs i))
      have := matrixRepresents_sum y fr Finset.univ (fun x => a c x i • a (some x)) (fun x => y (a c x i) * (h * fr x))
        (fun x _ => matrixRepresents_smul y fr (hAs x) _)
      convert this using 1
      rw [show ∑ x, y (a c x i) * (h * fr x) = h * ∑ x, y (a c x i) * fr x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, ← hrep c i]
      ring
    · have := congrFun (hind (fun x => a (some c) x i - a (some i) x c) ?_) x
      · simpa [sub_eq_zero] using this
      · simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, ← hAs c i, ← hAs i c]
        ring
    · have h2 := matrixRepresents_mul y fr (hA c') (hA c)
      rw [mul_comm (h * c'.elim 1 fr)] at h2
      exact matrixRepresents_unique y fr hind (matrixRepresents_mul y fr (hA c) (hA c')) h2
  have hpow : ∀ n i, h ^ n * fr i = ∑ x, y ((a none ^ n) x i) * fr x ∧
      h ^ n * fr i ^ (n + 1) = ∑ x, y (fP a n x i) * fr x := by
    intro n i
    refine ⟨matrixRepresents_pow y fr hAn n i, ?_⟩
    have := matrixRepresents_pow y fr (hAs i) n i
    rw [mul_pow, mul_assoc, ← pow_succ] at this
    exact this
  refine ⟨hfalg, ?_, hpow⟩
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨q, hq0, p, hqp⟩ := hq
  have hne : Nonempty β := by
    obtain ⟨x, _⟩ := Function.ne_iff.mp hu0
    exact ⟨x⟩
  have hAv : ∀ v : β → R, matrixRepresents y fr (∑ x, v x • a (some x)) (h * ∑ x, y (v x) * fr x) := by
    intro v
    have := matrixRepresents_sum y fr Finset.univ (fun x => v x • a (some x)) (fun x => y (v x) * (h * fr x))
      (fun x _ => matrixRepresents_smul y fr (hAs x) (v x))
    convert this using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have htr : ∀ v : β → R, trace (a none * (∑ x, v x • a (some x)) * (∑ x, u x • a (some x))) = 0 := by
    intro v
    rw [trace_mul_mul_eq_sum_traceForm_mulVec]
    simp [hu]
  have hsu : ∑ x, y (u x) * fr x ≠ 0 := fun e => hu0 (hind u e)
  have hs0 : h * (h * ∑ x, y (u x) * fr x) * h ≠ 0 := mul_ne_zero (mul_ne_zero h0 (mul_ne_zero h0 hsu)) h0
  have hM := matrixRepresents_mul y fr (matrixRepresents_mul y fr hAn (hAv u)) hAn
  generalize a none * (∑ x, u x • a (some x)) * a none = M at hM
  have hMdet : M.det ≠ 0 := by
    intro h'
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h'
    apply hw0
    apply hind
    have := matrixRepresents_mulVec y fr hM w
    rw [hw] at this
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hs0
  obtain ⟨u', hMu'⟩ : ∃ u' : β → R, M *ᵥ u' = M.det • p :=
    ⟨adjugate M *ᵥ p, by rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  have hkey : ∑ x, y ((M *ᵥ u') x) * fr x = y (M.det * q) := by
    rw [hMu', map_mul, ← mul_one (y q), hqp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  have hrep' : matrixRepresents y fr (a none * (∑ x, u' x • a (some x)) * (∑ x, u x • a (some x))) (y (M.det * q)) := by
    have := matrixRepresents_mul y fr (matrixRepresents_mul y fr hAn (hAv u')) (hAv u)
    convert this using 1
    rw [← hkey, matrixRepresents_mulVec y fr hM u']
    ring
  have h1 := matrixRepresents_smul y fr (matrixRepresents_one y fr) (M.det * q)
  rw [mul_one] at h1
  have heq := matrixRepresents_unique y fr hind hrep' h1
  have ht := htr u'
  rw [heq, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at ht
  exact mul_ne_zero (mul_ne_zero hMdet hq0) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ht

theorem gridPointOffZeros_holds : GridPointOffZeros := by
  intro K V β _ _ _ _ _ T d hT hdeg
  classical
  have hdegdet : ∀ v, T.det.degreeOf v ≤ Fintype.card β * d := by
    intro v
    rw [Matrix.det_apply']
    refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial V K)]
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
    calc ∑ i, (T (σ i) i).degreeOf v ≤ ∑ _i : β, d := Finset.sum_le_sum fun i _ => hdeg _ _ _
      _ = Fintype.card β * d := by simp
  by_contra hne
  push_neg at hne
  apply hT
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset T.det
    (fun _ => (Finset.range (Fintype.card β * d + 1)).image (fun n : ℕ => (n : K)))
  · intro v
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have := hdegdet v
    omega
  · intro x hx
    choose s hs1 hs2 using fun v => Finset.mem_image.mp (hx v)
    have := hne s fun v => by have := Finset.mem_range.mp (hs1 v); omega
    have e : MvPolynomial.eval (fun v => (s v : K)) T.det = (T.map (MvPolynomial.eval fun v => (s v : K))).det :=
      RingHom.map_det _ T
    rw [← e, show (fun v => (s v : K)) = x from funext hs2] at this
    exact this

end MumfordTateTateForms.LU
