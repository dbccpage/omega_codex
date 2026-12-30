import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.PowerSums
noncomputable section
namespace ArtinAllFields.EisensteinLadder.PowerSumMasses.PowerSumResidues
open PowerSeries IsLocalRing
open scoped Kronecker
variable {B R Z ι σ : Type} [CommRing B] [CommRing R] [CommRing Z] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {j : ℕ} {ξ η : B⟦X⟧} {s s' : B}

def Res (j : ℕ) (ξ : B⟦X⟧) (s : B) : Prop := ∃ (a : ℕ) (t : _), X ^ a * CompatibilityTheory.PowerSeries.derivative B ξ = ξ * t ∧ coeff a (X * (1 + X) ^ j * t) = s

theorem Res.unit (u : B⟦X⟧ˣ) : Res j u.1 0 := ⟨0, u⁻¹.1 * CompatibilityTheory.PowerSeries.derivative B u, by simp, by simp⟩

theorem Res.mul : Res j ξ s → Res j η s' → Res j (ξ * η) (s + s') := by
  rintro ⟨a, t, h, rfl⟩ ⟨b, u, k, rfl⟩
  refine ⟨a + b, t * X ^ b + u * X ^ a, ?_, ?_⟩
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; linear_combination X ^ b * η * h + X ^ a * ξ * k
  · rw [mul_add, map_add, ← mul_assoc, ← mul_assoc, coeff_mul_X_pow, add_comm a, coeff_mul_X_pow]

theorem Res.unique {N : ℕ} : Res j ξ s → Res j ξ s' → ξ ∣ X ^ N → s = s' := by
  rintro ⟨a, t, h, rfl⟩ ⟨b, u, k, rfl⟩ ⟨c, e⟩
  have : t * X ^ b = u * X ^ a := X_pow_mul_cancel (k := N) (by rw [e]; linear_combination c * (X ^ a * k - X ^ b * h))
  rw [← coeff_mul_X_pow _ b a, mul_assoc, this, ← mul_assoc, add_comm a, coeff_mul_X_pow]

theorem map_der (f : B →+* R) (ξ) : map f (CompatibilityTheory.PowerSeries.derivative B ξ) = CompatibilityTheory.PowerSeries.derivative R (map f ξ) := by ext; simp [coeff_derivative]

theorem Res.map (f : B →+* R) : Res j ξ s → Res j (PowerSeries.map f ξ) (f s) := by
  rintro ⟨a, t, h, rfl⟩
  exact ⟨a, t.map f, by simpa [map_der] using congr(PowerSeries.map f $h), by rw [← coeff_map]; congr 1; simp⟩

theorem Res.lin (h : IsNilpotent (s - 1)) : Res j (1 + X - C s) (s ^ j) ∧ ∃ N : ℕ, 1 + X - C s ∣ X ^ N := by
  obtain ⟨a, h⟩ := h
  obtain ⟨t, e, c⟩ : ∃ t, X ^ (a + 1) = (1 + X - C s) * t ∧ coeff a t = 1 := by
    have := geom_sum₂_mul X (C (s - 1)) (a + 1)
    simp only [← map_pow C, pow_succ (s - 1), h, zero_mul, map_zero, sub_zero] at this
    refine ⟨_, this.symm.trans ((mul_comm _ _).trans (congrArg (· * _) (by rw [map_sub, map_one]; ring))), ?_⟩
    simp only [map_sum, coeff_mul_C, coeff_X_pow]; simp
  refine ⟨⟨a + 1, t, by simp [e], ?_⟩, _, t, e⟩
  obtain ⟨u, k⟩ := sub_dvd_pow_sub_pow (1 + X) (C s) j
  rw [mul_assoc, coeff_succ_X_mul, show (1 + X) ^ j * t = C (s ^ j) * t + X ^ (a + 1) * u by rw [map_pow, e]; linear_combination t * k,
    map_add, coeff_C_mul, coeff_X_pow_mul', c]
  simp

abbrev sh : Polynomial B →ₐ[B] B⟦X⟧ := Polynomial.aeval (1 + X)

theorem map_sh (f : B →+* R) (W) : map f (sh W) = sh (W.map f) := by induction W using Polynomial.induction_on' <;> simp [*]

theorem psum_map (f : B →+* R) {W : Polynomial B} (h : W.Monic) : f (psum j W) = psum j (W.map f) := by
  nontriviality R
  rw [psum, psum, ArtinAllFieldsProofs.CyclicColumnMatrices.map_newton', h.natDegree_map]
  congr 1; ext i; simp [Polynomial.coeff_reverse, h.natDegree_map]

theorem Res.eq {W : Polynomial B} (h : Res j (sh W) s) (m : W.Monic) {d : ℕ} (nil : IsNilpotent ((.X - 1) ^ d - W)) : psum j W = s := by
  nontriviality B
  obtain ⟨R, _, _, _, _, _, sp⟩ := m.exists_splits_map
  refine FaithfulSMul.algebraMap_injective B R ?_
  generalize algebraMap B R = f at sp ⊢
  obtain ⟨N, a, e⟩ : ∃ (N : ℕ) (a : Fin N → R), W.map f = ∏ i, (.X - .C (a i)) := by
    obtain ⟨⟨l⟩, e⟩ := Polynomial.splits_iff_exists_multiset.1 sp
    rw [(m.map f).leadingCoeff, map_one, one_mul] at e
    exact ⟨_, _, e.trans (Fin.prod_univ_fun_getElem l fun a => Polynomial.X - Polynomial.C a).symm⟩
  choose r k dv using fun i => Res.lin (j := j) (s := a i) (.of_pow (m := d) (by
    have : W.eval₂ f (a i) = 0 := by rw [← Polynomial.eval_map, e, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have nil := nil.map (Polynomial.eval₂RingHom f (a i))
    rw [map_sub, map_pow] at nil
    simpa [this] using nil))
  have pr (I : Finset (Fin N)) : Res j (∏ i ∈ I, (1 + X - C (a i))) (∑ i ∈ I, a i ^ j) := by
    induction I using Finset.cons_induction with
    | empty => exact .unit 1
    | cons i I _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact (r i).mul ih
  rw [← (pr .univ).unique (s' := f s) (N := ∑ i, k i) (by simpa [map_sh, e] using h.map f)
    (by rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => dv i), psum_map f m, e, ← Matrix.charpoly_diagonal, psum,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Matrix.reverse_charpoly, ArtinAllFieldsProofs.CyclicColumnMatrices.newton_eq_trace, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

theorem jacobi [Algebra B R] (D : Derivation B R R) (M : Matrix ι ι R) : D M.det = (M.adjugate * M.map D).trace := by
  have pr (f : ι → R) (I : Finset ι) : D (∏ i ∈ I, f i) = ∑ i ∈ I, ∏ k ∈ I, if k = i then D (f k) else f k := by
    induction I using Finset.cons_induction with
    | empty => simp
    | cons i I h ih =>
      simp only [Finset.prod_cons, Finset.sum_cons, D.leibniz, ih, smul_eq_mul, Finset.mul_sum, if_true]
      rw [add_comm, mul_comm, Finset.prod_ite_of_false fun k hk => ne_of_mem_of_not_mem hk h]
      exact congrArg _ (Finset.sum_congr rfl fun k hk => by rw [if_neg (ne_of_mem_of_not_mem hk h).symm])
  simp only [Matrix.det_apply', map_sum, D.leibniz, D.map_intCast, smul_eq_mul, mul_zero, add_zero, pr, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Eq.trans ?_ (congrFun (M.cramer_eq_adjugate_mulVec fun k => D (M k i)) i))
  simp +contextual only [Matrix.cramer_apply, Matrix.det_apply', Matrix.updateCol_apply]

theorem Res.det {M Q : Matrix ι ι B⟦X⟧} {a : ℕ} (h : (X ^ a : B⟦X⟧) • 1 = M * Q) :
    Res j M.det (coeff a (X * (1 + X) ^ j * (Q * M.map (CompatibilityTheory.PowerSeries.derivative B)).trace)) := by
  refine ⟨a, _, ?_, rfl⟩
  simpa only [jacobi, ← mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, Matrix.trace_smul, smul_eq_mul]
    using congr((M.adjugate * $h * M.map (CompatibilityTheory.PowerSeries.derivative B)).trace)

def HasBlockCoeffsIn (L : Subring (Matrix ι ι B)) (M : Matrix (σ × ι) (σ × ι) B⟦X⟧) : Prop := ∀ d a b, .of (fun i k => coeff d (M (a, i) (b, k))) ∈ L

variable {L : Subring (Matrix ι ι B)} {M N : Matrix (σ × ι) (σ × ι) B⟦X⟧}

theorem HasBlockCoeffsIn.sub (h : HasBlockCoeffsIn L M) (k : HasBlockCoeffsIn L N) : HasBlockCoeffsIn L (M - N) := fun d a b => sub_mem (h d a b) (k d a b)

theorem HasBlockCoeffsIn.mul (h : HasBlockCoeffsIn L M) (k : HasBlockCoeffsIn L N) : HasBlockCoeffsIn L (M * N) := fun d a b => by
  convert L.sum_mem (t := Finset.HasAntidiagonal.antidiagonal d) fun x _ => L.sum_mem (t := .univ) fun c _ => mul_mem (h x.1 a c) (k x.2 c b) using 1
  ext; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, map_sum, coeff_mul]
  rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

theorem HasBlockCoeffsIn.der (h : HasBlockCoeffsIn L M) : HasBlockCoeffsIn L (M.map (CompatibilityTheory.PowerSeries.derivative B)) := fun d a b => by
  convert nsmul_mem (h (d + 1) a b) (d + 1) using 1
  ext; rw [Matrix.smul_apply]; simp [coeff_derivative, mul_comm]

theorem map_one_smul (f : B →+* R) (a : B) : f.mapMatrix (a • (1 : Matrix ι ι B)) = f a • 1 := by ext; simp [Matrix.one_apply, apply_ite f]

theorem map_kron (f : B →+* R) (A : Matrix σ σ B) : f.mapMatrix (A ⊗ₖ (1 : Matrix ι ι B)) = f.mapMatrix A ⊗ₖ 1 := by
  ext; simp [Matrix.one_apply, apply_ite f]

theorem mod_iff (I : Ideal B) : (map (Ideal.Quotient.mk I)).mapMatrix M = 0 ↔ ∀ i k d, coeff d (M i k) ∈ I := by
  simp [← Matrix.ext_iff, PowerSeries.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

variable [IsLocalRing B] (z : Z →+* B) {A : Matrix σ σ Z⟦X⟧} {v : Z⟦X⟧} {l : ℕ}
  (res : (map (residue B)).mapMatrix M = (map (residue B)).mapMatrix ((map z).mapMatrix A) ⊗ₖ 1) (hv : map (residue B) (map z (v * A.det)) = X ^ l)
include res hv

theorem exists_res (hz : ∀ a, z a • 1 ∈ L) (hM : HasBlockCoeffsIn L M) (j k : ℕ) :
    ∃ m ∈ L, Res j (map (Ideal.Quotient.mk (maximalIdeal B ^ k)) M.det) (Ideal.Quotient.mk _ m.trace) := by
  have kr (A : Matrix σ σ Z⟦X⟧) : HasBlockCoeffsIn L ((map z).mapMatrix A ⊗ₖ 1) := fun d a b => by
    convert hz (coeff d (A a b)) using 1
    ext i k; by_cases h : i = k <;> simp [h]
  have sm (f) {N : Matrix (σ × ι) _ _} (h : HasBlockCoeffsIn L N) : HasBlockCoeffsIn L (map z f • N) := by
    simpa only [map_one_smul, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul, one_mul] using (kr (f • 1)).mul h
  obtain ⟨Q₀, i₀, h₀⟩ : ∃ Q, HasBlockCoeffsIn L Q ∧ (map (residue B)).mapMatrix ((X ^ l : B⟦X⟧) • 1 - M * Q) = 0 := ⟨_, kr (v • A.adjugate), by
    rw [map_sub, map_mul, res, map_kron, ← Matrix.mul_kronecker_mul, ← map_mul, ← map_mul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    simp only [map_one_smul, hv, mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one, map_pow, map_X, sub_self]⟩
  obtain ⟨a, Q, i, h⟩ : ∃ (a : ℕ) (Q : _), HasBlockCoeffsIn L Q ∧ ∀ i j d, coeff d (((X ^ a : B⟦X⟧) • 1 - M * Q : Matrix _ _ _) i j) ∈ maximalIdeal B ^ k := by
    induction k with
    | zero => exact ⟨0, Q₀, i₀, by simp⟩
    | succ k ih =>
      obtain ⟨a, Q, i, h⟩ := ih
      refine ⟨a + l, _, (sm (X ^ a) i₀).sub ((i.mul (hM.mul i₀)).sub (sm (X ^ l) i)), fun i j d => ?_⟩
      have : coeff d ((((X ^ a : B⟦X⟧) • 1 - M * Q) * ((X ^ l : B⟦X⟧) • 1 - M * Q₀) : Matrix _ _ _) i j) ∈ maximalIdeal B ^ (k + 1) := by
        simp only [Matrix.mul_apply, map_sum, coeff_mul, pow_succ]
        exact sum_mem fun _ _ => sum_mem fun _ _ => Ideal.mul_mem_mul (h ..) ((mod_iff (maximalIdeal B)).1 h₀ _ _ _)
      convert this using 2
      refine congrFun₂ (?_ : @Eq (Matrix _ _ _) _ _) i j
      simp only [map_pow, map_X, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, mul_assoc, smul_sub, smul_smul,
        ← pow_add, add_comm l]
      abel
  rw [← mod_iff, map_sub, map_one_smul, map_pow, map_X, map_mul, sub_eq_zero] at h
  generalize Ideal.Quotient.mk (maximalIdeal B ^ k) = f at h ⊢
  have r := Res.det (j := j) h
  rw [show ((map f).mapMatrix M).map (CompatibilityTheory.PowerSeries.derivative _) = (map f).mapMatrix (M.map (CompatibilityTheory.PowerSeries.derivative B)) from Matrix.ext fun a b => (map_der f (M a b)).symm,
    ← map_mul, ← RingHom.map_det] at r
  have := sm (X * (1 + X) ^ j) (i.mul hM.der)
  generalize Q * M.map (CompatibilityTheory.PowerSeries.derivative B) = N at r this
  refine ⟨_, L.sum_mem (t := .univ) fun c _ => this a c c, ?_⟩
  convert r using 1
  rw [Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, map_sum, Fintype.sum_prod_type, Matrix.of_apply, ← coeff_map, Matrix.smul_apply, smul_eq_mul,
    map_mul, map_pow, map_add, map_one, map_X, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem exists_poly [IsAdicComplete (maximalIdeal B) B] : ∃ W : Polynomial B, W.Monic ∧ W.map (residue B) = (.X - 1) ^ W.natDegree ∧
    Associated M.det (sh W) ∧ ∀ L : Subring (Matrix ι ι B), (∀ a, z a • 1 ∈ L) → HasBlockCoeffsIn L M → ∀ j k : ℕ, ∃ m ∈ L, psum j W - m.trace ∈ maximalIdeal B ^ k := by
  obtain ⟨V, u, H⟩ := M.det.exists_isWeierstrassFactorization (by
    rw [RingHom.map_det, res, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, ← RingHom.map_det, ← RingHom.map_det]
    rw [map_mul, map_mul] at hv
    exact pow_ne_zero _ (right_ne_zero_of_mul (hv ▸ pow_ne_zero l X_ne_zero)))
  obtain ⟨W, m, r, as⟩ : ∃ W : Polynomial B, W.Monic ∧ W.map (residue B) = (.X - 1) ^ W.natDegree ∧ Associated M.det (sh W) := by
    refine ⟨_, H.isDistinguishedAt.monic.comp_X_sub_C 1, ?_, .symm ⟨H.isUnit.unit, .symm (H.eq_mul.trans (congrArg (· * u) ?_))⟩⟩
    · rw [Polynomial.map_comp, show V.map (residue B) = .X ^ V.natDegree from H.isDistinguishedAt.map_eq_X_pow,
        show (V.comp (.X - .C 1)).natDegree = V.natDegree by simpa only [Polynomial.taylor_apply, map_neg, sub_eq_add_neg] using V.natDegree_taylor (-1)]
      simp
    · rw [Polynomial.aeval_comp, ← Polynomial.eval₂_C_X_eq_coe, Polynomial.aeval_def]; congr 1; simp
  refine ⟨W, m, r, as, fun L hz hM j k => (exists_res z res hv hz hM j k).imp fun t h => ⟨h.1, Ideal.Quotient.eq.1 ?_⟩⟩
  obtain ⟨u, e⟩ := as
  rw [psum_map _ m]
  refine Res.eq ?_ (m.map _) (d := W.natDegree) ?_
  · rw [← map_sh, ← e, map_mul, ← add_zero (Ideal.Quotient.mk _ t.trace)]
    exact h.2.mul (.unit (u.isUnit.map (map (Ideal.Quotient.mk _))).unit)
  have : IsNilpotent (((.X - 1) ^ W.natDegree - W).map (Ideal.Quotient.mk (maximalIdeal B ^ k))) := Polynomial.isNilpotent_iff.2 fun i => ⟨k, by
    rw [Polynomial.coeff_map, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.pow_mem_pow ((residue_eq_zero_iff _).1 ?_) k
    rw [← Polynomial.coeff_map, Polynomial.map_sub, r]; simp⟩
  simpa using this

end ArtinAllFields.EisensteinLadder.PowerSumMasses.PowerSumResidues
