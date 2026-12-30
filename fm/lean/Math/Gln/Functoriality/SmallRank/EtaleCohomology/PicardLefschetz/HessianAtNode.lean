import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
section

open MvPolynomial
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel

section taylor
variable {R : Type} [CommRing R] {n : ℕ}

theorem exists_lin (f : MvPolynomial (Fin n) R) :
    ∃ g : Fin n → MvPolynomial (Fin n) R, f = C (constantCoeff f) + ∑ i, X i * g i := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨h, hh⟩ := hq
    refine ⟨g + h, ?_⟩
    rw [map_add, map_add]
    nth_rw 1 [hg, hh]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p a _ => exact ⟨Pi.single a p, by simp [Pi.single_apply, mul_comm]⟩

theorem pderiv_sum_X (g : Fin n → MvPolynomial (Fin n) R) (a : Fin n) :
    pderiv a (∑ i, X i * g i) = g a + ∑ i, X i * pderiv a (g i) := by
  simp only [map_sum, pderiv_mul, pderiv_X, Finset.sum_add_distrib]
  simp [Pi.single_apply]

theorem cc_sum_X (g : Fin n → MvPolynomial (Fin n) R) : constantCoeff (∑ i, X i * g i) = 0 := by
  simp

theorem taylor2 (f : MvPolynomial (Fin n) R) (h0 : constantCoeff f = 0) (h1 : ∀ a, constantCoeff (pderiv a f) = 0) :
    ∃ F : Fin n → Fin n → MvPolynomial (Fin n) R, f = ∑ i, ∑ j, X i * X j * F i j ∧
      ∀ a b, constantCoeff (pderiv a (pderiv b f)) = constantCoeff (F a b) + constantCoeff (F b a) := by
  obtain ⟨g, hg⟩ := exists_lin f
  rw [h0, map_zero, zero_add] at hg
  choose h hh using fun i => exists_lin (g i)
  have hd : ∀ a, pderiv a f = g a + ∑ i, X i * pderiv a (g i) := fun a => by
    conv_lhs => rw [hg]
    exact pderiv_sum_X g a
  have g0 : ∀ a, constantCoeff (g a) = 0 := fun a => by
    have := h1 a
    rwa [hd, map_add, cc_sum_X, add_zero] at this
  have hg' : ∀ i, g i = ∑ j, X j * h i j := fun i => by
    conv_lhs => rw [hh i, g0, map_zero, zero_add]
  refine ⟨h, ?_, fun a b => ?_⟩
  · conv_lhs => rw [hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have e1 : ∀ a b, constantCoeff (pderiv b (g a)) = constantCoeff (h a b) := fun a b => by
      rw [hg', pderiv_sum_X, map_add, cc_sum_X, add_zero]
    rw [hd b, map_add, pderiv_sum_X, map_add, map_add, cc_sum_X, add_zero, e1, e1, add_comm]
end taylor

section H
variable {R : Type} [CommRing R] {M : ℕ}

theorem pderiv_prod_one_add (a : Fin M) (s : Finset (Fin M)) :
    pderiv a (∏ k ∈ s, (1 + X k : MvPolynomial (Fin M) R)) = if a ∈ s then ∏ k ∈ s.erase a, (1 + X k) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, pderiv_mul, ih]
    by_cases hab : a = b
    · subst hab
      simp [hb, pderiv_X, Finset.erase_insert hb]
    · have : a ∈ insert b s ↔ a ∈ s := by simp [hab]
      have e : pderiv a (1 + X b : MvPolynomial (Fin M) R) = 0 := by simp [pderiv_X, Ne.symm hab]
      rw [e, zero_mul, zero_add]
      by_cases has : a ∈ s
      · rw [if_pos has, if_pos (Finset.mem_insert_of_mem has), Finset.erase_insert_of_ne (Ne.symm hab),
          Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h))]
      · rw [if_neg has, if_neg (by simp [hab, has]), mul_zero]

def Hf (R : Type) [CommRing R] (M : ℕ) : MvPolynomial (Fin M) R :=
  1 + ∑ k, (1 + X k) ^ (M + 1) - C ((M + 1 : ℕ) : R) * ∏ k, (1 + X k)

theorem Hf_cc : constantCoeff (Hf R M) = 0 := by
  simp [Hf]
  ring

theorem Hf_d (b : Fin M) : pderiv b (Hf R M) =
    C ((M + 1 : ℕ) : R) * (1 + X b) ^ M - C ((M + 1 : ℕ) : R) * ∏ k ∈ Finset.univ.erase b, (1 + X k) := by
  have e : ∀ k, pderiv b ((1 + X k : MvPolynomial (Fin M) R) ^ (M + 1)) =
      if k = b then C ((M + 1 : ℕ) : R) * (1 + X b) ^ M else 0 := fun k => by
    rw [pderiv_pow]
    by_cases h : k = b
    · subst h
      simp
    · simp [h, pderiv_X]
  simp only [Hf, map_sub, map_add, pderiv_one, map_sum, e, pderiv_C_mul, pderiv_prod_one_add]
  simp

theorem Hf_cc_d (b : Fin M) : constantCoeff (pderiv b (Hf R M)) = 0 := by
  rw [Hf_d]
  simp

theorem hessian_dworkPolynomialAtNode (a b : Fin M) : constantCoeff (pderiv a (pderiv b (Hf R M))) =
    if a = b then ((M + 1 : ℕ) : R) * M else - ((M + 1 : ℕ) : R) := by
  rw [Hf_d, map_sub, pderiv_C_mul, pderiv_C_mul, pderiv_prod_one_add, pderiv_pow]
  by_cases h : a = b
  · subst h
    simp
  · simp [h, pderiv_X, Ne.symm h]
end H

section K
open Matrix
variable {k : Type} [Field k] [CharZero k] {M : ℕ}

def xv (R : Type) [CommRing R] (M : ℕ) : Fin M → MvPolynomial (Fin M) R := fun i => X i
def lf {R : Type} [CommRing R] (V : Matrix (Fin M) (Fin M) R) : Fin M → MvPolynomial (Fin M) R :=
  (V.map C) *ᵥ xv R M

theorem exists_Q : ∃ Q : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) k),
    Hf k M = xv k M ⬝ᵥ (Q *ᵥ xv k M) ∧ ∀ i j, constantCoeff (Q i j) =
      ((M + 1 : ℕ) : k) / 2 * ((if i = j then ((M + 1 : ℕ) : k) else 0) - 1) := by
  obtain ⟨F, hF, hF2⟩ := taylor2 (Hf k M) Hf_cc Hf_cc_d
  refine ⟨Matrix.of fun i j => C (1 / 2) * (F i j + F j i), ?_, fun i j => ?_⟩
  · have e : ∑ i, ∑ j, X i * X j * F j i = ∑ i, ∑ j, (X i * X j * F i j : MvPolynomial (Fin M) k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : xv k M ⬝ᵥ ((Matrix.of fun i j => C (1 / 2) * (F i j + F j i)) *ᵥ xv k M) =
        C (1 / 2) * (∑ i, ∑ j, X i * X j * F i j + ∑ i, ∑ j, X i * X j * F j i) := by
      simp only [dotProduct, mulVec, xv, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e2, e, ← hF, ← two_mul, ← mul_assoc]
    have : (C (1 / 2) * 2 : MvPolynomial (Fin M) k) = 1 := by
      rw [show (2 : MvPolynomial (Fin M) k) = C 2 from (map_ofNat C 2).symm, ← C_mul]
      simp
    rw [this, one_mul]
  · have := hF2 i j
    rw [hessian_dworkPolynomialAtNode] at this
    simp only [Matrix.of_apply, map_mul, map_add, constantCoeff_C, ← this]
    by_cases h : i = j
    · subst h
      simp only [if_true]
      push_cast
      ring
    · simp only [h, if_false]
      ring

theorem exists_K [IsAlgClosed k] (hM : 1 ≤ M) (t0 : k) (h0 : t0 ≠ 0) :
    ∃ (V W : Matrix (Fin M) (Fin M) k) (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) k)),
      W * V = 1 ∧ V * W = 1 ∧ (∀ i j, constantCoeff (K i j) = (1 : Matrix (Fin M) (Fin M) k) i j) ∧
      lf V ⬝ᵥ (K *ᵥ lf V) = C (t0 / ((M + 1 : ℕ) : k)) * Hf k M := by
  obtain ⟨Q, hQ, hc⟩ := exists_Q (k := k)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (t0 / 2) (n := 2) two_pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (((M + 1 : ℕ) : k)) (n := 2) two_pos
  let J : Matrix (Fin M) (Fin M) k := Matrix.of fun _ _ => 1
  have hJ : J * J = (M : k) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hJt : Jᵀ = J := rfl
  have hM0 : (M : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN0 : ((M + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let b : k := (1 - a) / M
  have hab : 2 * a * b + b ^ 2 * M = -1 := by
    have : a ^ 2 = M + 1 := by rw [ha]; push_cast; ring
    simp only [b]
    field_simp
    linear_combination -this
  let V : Matrix (Fin M) (Fin M) k := α • (a • 1 + b • J)
  have hVt : Vᵀ = V := by simp [V, Matrix.transpose_smul, Matrix.transpose_add, hJt]
  have hV : V * V = (t0 / 2) • (((M + 1 : ℕ) : k) • 1 - J) := by
    have e : (a • 1 + b • J) * (a • 1 + b • J) = (a ^ 2) • 1 + (2 * a * b + b ^ 2 * M) • J := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_smul]
      module
    have e2 : V * V = (α * α) • ((a • 1 + b • J) * (a • 1 + b • J)) := by
      simp only [V, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [e2, e, ha, hab, ← pow_two α, hα]
    module
  let Si : Matrix (Fin M) (Fin M) k := (2 / (t0 * ((M + 1 : ℕ) : k))) • (1 + J)
  have hS : Si * (V * V) = 1 := by
    have e : (1 + J) * (((M + 1 : ℕ) : k) • 1 - J) = ((M + 1 : ℕ) : k) • 1 := by
      simp only [add_mul, mul_sub, mul_smul_comm, one_mul, mul_one, hJ]
      push_cast
      module
    have e2 : Si * (V * V) = (2 / (t0 * ((M + 1 : ℕ) : k)) * (t0 / 2)) • ((1 + J) * (((M + 1 : ℕ) : k) • 1 - J)) := by
      rw [hV]
      simp only [Si, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (t0 / 2)]
    have e3 : 2 / (t0 * ((M + 1 : ℕ) : k)) * (t0 / 2) * ((M + 1 : ℕ) : k) = 1 := by
      field_simp
    rw [e2, e, smul_smul, e3, one_smul]
  let W := Si * V
  have hWV : W * V = 1 := by rw [mul_assoc]; exact hS
  have hVW : V * W = 1 := mul_eq_one_comm.1 hWV
  let c : k := t0 / ((M + 1 : ℕ) : k)
  let CW := W.map (C : k →+* MvPolynomial (Fin M) k)
  let CV := V.map (C : k →+* MvPolynomial (Fin M) k)
  have hCC : CW * CV = 1 := by
    rw [← Matrix.map_mul, hWV]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let K := (C c : MvPolynomial (Fin M) k) • (CWᵀ * Q * CW)
  refine ⟨V, W, K, hWV, hVW, fun i j => ?_, ?_⟩
  · have hq : (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix Q =
        (((M + 1 : ℕ) : k) / 2) • (((M + 1 : ℕ) : k) • 1 - J) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hc, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, J,
        Matrix.of_apply, smul_eq_mul]
      by_cases h : i = j <;> simp [h]
    have hw : (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix CW = W := by
      ext i j
      simp [CW]
    have hk : (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix K = 1 := by
      have e1 : (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix K =
          c • (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix (CWᵀ * Q * CW) := by
        ext i j
        change constantCoeff (C c * (CWᵀ * Q * CW) i j) = c * constantCoeff ((CWᵀ * Q * CW) i j)
        rw [map_mul, constantCoeff_C]
      have e2 : (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix CWᵀ = Wᵀ := by
        ext i j
        simp [CW]
      have e3 : c • (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix Q = Vᵀ * V := by
        rw [hq, hVt, hV, smul_smul]
        congr 1
        simp only [c]
        field_simp
      have e4 : c • (Wᵀ * (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix Q * W) =
          Wᵀ * (c • (constantCoeff : MvPolynomial (Fin M) k →+* k).mapMatrix Q) * W := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [e1, map_mul, map_mul, e2, hw, e4, e3, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ,
        ← Matrix.transpose_mul, hVW]
      simp
    exact congrFun (congrFun hk i) j
  · have h1 : lf V = CV *ᵥ xv k M := rfl
    have hk : K *ᵥ (CV *ᵥ xv k M) = (C c : MvPolynomial (Fin M) k) • (CWᵀ *ᵥ (Q *ᵥ xv k M)) := by
      simp only [K]
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hCC, mul_one, ← Matrix.mulVec_mulVec]
    rw [h1, hk, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hCC,
      Matrix.one_mulVec, ← hQ]
    rfl

end K
end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open MvPolynomial
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
variable {A : Type} [CommRing A]

theorem jac {σ τ ι : Type} [Fintype σ] [DecidableEq σ] [DecidableEq ι] (e : σ ⊕ τ ≃ ι) (f : σ → MvPolynomial ι A)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.det (Matrix.of fun i j => pderiv (e (.inl j)) (f i))))) :
    ((Ideal.Quotient.mk (Ideal.span (Set.range f))).comp
      (rename (e ∘ Sum.inr) : MvPolynomial τ A →ₐ[A] MvPolynomial ι A).toRingHom).Etale := by
  let R := MvPolynomial τ A
  let ϕ : MvPolynomial ι A ≃ₐ[A] MvPolynomial σ R := (renameEquiv A e.symm).trans (sumAlgEquiv A σ τ)
  let v : σ → MvPolynomial σ R := fun i => ϕ (f i)
  have hd : ∀ i p, pderiv i (ϕ p) = ϕ (pderiv (e (.inl i)) p) := fun i p => by
    change pderiv i (sumAlgEquiv A σ τ (rename e.symm p)) = sumAlgEquiv A σ τ (rename e.symm _)
    rw [pderiv_sumAlgEquiv, ← pderiv_rename e.symm.injective]
    simp
  let I := Ideal.span (Set.range f)
  let J := Ideal.span (Set.range v)
  have hIJ : J = I.map (ϕ : MvPolynomial ι A →+* MvPolynomial σ R) := by
    simp only [I, J, Ideal.map_span, v]
    congr 1
    ext x
    simp
  let Q : (MvPolynomial ι A ⧸ I) ≃+* (MvPolynomial σ R ⧸ J) := Ideal.quotientEquiv I J ϕ.toRingEquiv hIJ
  have hQ : ∀ p, Q (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J (ϕ p) := fun p => rfl
  let P := Algebra.PreSubmersivePresentation.naive (R := R) (v := v) (a := id) Function.injective_id
  have hm : ∀ p : MvPolynomial σ R, algebraMap P.Ring (MvPolynomial σ R ⧸ J) p = Ideal.Quotient.mk J p := fun p => by
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (f := algebraMap P.Ring (MvPolynomial σ R ⧸ J))
      (g := Ideal.Quotient.mk J) (fun r => ?_) (fun i => ?_)) p
    · rw [Algebra.Generators.algebraMap_apply, aeval_C]; rfl
    · rw [Algebra.Generators.algebraMap_apply, aeval_X]; rfl
  have hJ : IsUnit P.jacobian := by
    rw [P.jacobian_eq_jacobiMatrix_det, hm]
    have : P.jacobiMatrix.det = ϕ (Matrix.det (Matrix.of fun i j => pderiv (e (.inl j)) (f i))) := by
      have h : P.jacobiMatrix = Matrix.transpose ((ϕ : MvPolynomial ι A →+* MvPolynomial σ R).mapMatrix
          (Matrix.of fun i j => pderiv (e (.inl j)) (f i))) := by
        ext1 i j
        rw [Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
        exact hd i (f j)
      rw [h, Matrix.det_transpose, ← RingHom.map_det]
      rfl
    rw [this, ← hQ]
    exact hu.map Q
  let P' : Algebra.SubmersivePresentation R (MvPolynomial σ R ⧸ J) σ σ := ⟨P, hJ⟩
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R (MvPolynomial σ R ⧸ J) :=
    P'.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  have h0 : Algebra.Etale R (MvPolynomial σ R ⧸ J) := inferInstance
  have h1 := (RingHom.etale_algebraMap (R := R) (S := MvPolynomial σ R ⧸ J)).2 h0
  let q : (MvPolynomial σ R ⧸ J) →+* (MvPolynomial ι A ⧸ I) := Q.symm.toRingHom
  have h2 := RingHom.Etale.of_bijective (R := MvPolynomial σ R ⧸ J) (S := MvPolynomial ι A ⧸ I) (f := q) Q.symm.bijective
  have h3 := RingHom.Etale.stableUnderComposition _ _ h1 h2
  convert h3 using 1
  have key : (ϕ : MvPolynomial ι A →ₐ[A] MvPolynomial σ R).comp (rename (e ∘ Sum.inr)) =
      (IsScalarTower.toAlgHom A R (MvPolynomial σ R)) := by
    apply MvPolynomial.algHom_ext
    intro k
    have h : ϕ (X (e (Sum.inr k))) = C (X k) := by
      change sumAlgEquiv A σ τ (rename e.symm (X _)) = _
      rw [rename_X, Equiv.symm_apply_apply]
      exact sumRingEquiv_X_inr A σ τ k
    rw [AlgHom.comp_apply, rename_X]
    exact h
  refine RingHom.ext fun p => ?_
  change Ideal.Quotient.mk I (rename _ p) = Q.symm (Ideal.Quotient.mk J (C p))
  rw [Q.eq_symm_apply, hQ]
  exact congrArg _ (DFunLike.congr_fun key p)

theorem pderiv_rename_ne {τ ι : Type} [DecidableEq ι] {f : τ → ι} {i : ι} (h : ∀ k, f k ≠ i) (p : MvPolynomial τ A) :
    pderiv i (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp => simp [hp, pderiv_X, (h a).symm]

def eqs {σ ι : Type} (g : σ → MvPolynomial ι A) (d : MvPolynomial ι A) : σ ⊕ Unit → MvPolynomial (ι ⊕ Unit) A :=
  Sum.elim (fun i => rename Sum.inl (g i)) fun _ => X (Sum.inr ()) * rename Sum.inl d - 1

abbrev OpenZeroLocusRing {σ ι : Type} (g : σ → MvPolynomial ι A) (d : MvPolynomial ι A) : Type :=
  MvPolynomial (ι ⊕ Unit) A ⧸ Ideal.span (Set.range (eqs g d))

def eqv {σ τ ι : Type} (e : σ ⊕ τ ≃ ι) : (σ ⊕ Unit) ⊕ τ ≃ ι ⊕ Unit where
  toFun := Sum.elim (Sum.elim (fun i => Sum.inl (e (Sum.inl i))) Sum.inr) fun i => Sum.inl (e (Sum.inr i))
  invFun := Sum.elim (fun i => Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr (e.symm i)) fun u => Sum.inl (Sum.inr u)
  left_inv := by rintro ((i | u) | i) <;> simp
  right_inv := by
    rintro (i | u)
    · obtain ⟨j, rfl⟩ := e.surjective i
      rcases j with j | j <;> simp
    · simp

theorem etale_of_jacobian_dvd {σ τ ι : Type} [Fintype σ] [DecidableEq σ] [DecidableEq ι] (e : σ ⊕ τ ≃ ι)
    (g : σ → MvPolynomial ι A) (d : MvPolynomial ι A)
    (hd : Matrix.det (Matrix.of fun i j => pderiv (e (.inl j)) (g i)) ∣ d) :
    ((Ideal.Quotient.mk (Ideal.span (Set.range (eqs g d)))).comp
      (rename (Sum.inl ∘ e ∘ Sum.inr) : MvPolynomial τ A →ₐ[A] MvPolynomial (ι ⊕ Unit) A).toRingHom).Etale := by
  have h := jac (eqv e) (eqs g d) ?_
  · exact h
  let mk := Ideal.Quotient.mk (Ideal.span (Set.range (eqs g d)))
  have hu : IsUnit (mk (rename Sum.inl d)) := by
    refine IsUnit.of_mul_eq_one (mk (X (Sum.inr ()))) ?_
    have : mk (X (Sum.inr ()) * rename Sum.inl d - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨Sum.inr (), rfl⟩)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at this
    rwa [mul_comm]
  have hm : (Matrix.of fun i j => pderiv (eqv e (.inl j)) (eqs g d i)) =
      Matrix.fromBlocks ((rename Sum.inl : MvPolynomial ι A →ₐ[A] MvPolynomial (ι ⊕ Unit) A).toRingHom.mapMatrix
        (Matrix.of fun i j => pderiv (e (.inl j)) (g i))) 0
        (Matrix.of fun _ j => pderiv (eqv e (.inl (.inl j))) (X (Sum.inr ()) * rename Sum.inl d - 1))
        (Matrix.of fun _ _ => rename Sum.inl d) := by
    ext1 (i | i) (j | j)
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact (pderiv_rename Sum.inl_injective _ _)
    · exact pderiv_rename_ne (by simp [eqv]) _
    · rfl
    · simp [eqv, eqs, pderiv_rename_ne, Derivation.leibniz]
  have hD : (Matrix.of fun _ _ => rename Sum.inl d : Matrix Unit Unit (MvPolynomial (ι ⊕ Unit) A)).det = rename Sum.inl d :=
    Matrix.det_unique _
  rw [hm, Matrix.det_fromBlocks_zero₁₂, hD, ← RingHom.map_det]
  obtain ⟨c, rfl⟩ := hd
  have h1 : IsUnit (mk (rename Sum.inl (Matrix.det (Matrix.of fun i j => pderiv (e (.inl j)) (g i))))) := by
    rw [map_mul, map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  rw [map_mul]
  exact h1.mul hu

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open MvPolynomial Matrix
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
variable {A : Type} [CommRing A] {M : ℕ}

abbrev MorseVariables (M : ℕ) : Type := Fin M ⊕ Fin M ⊕ (Fin M × Fin M)
abbrev Sg (M : ℕ) : Type := Fin M ⊕ (Fin M × Fin M)

abbrev zr : MvPolynomial (Fin M) A →ₐ[A] MvPolynomial (MorseVariables M) A := rename Sum.inl
abbrev yv (i : Fin M) : MvPolynomial (MorseVariables M) A := X (.inr (.inl i))
abbrev lv (i j : Fin M) : MvPolynomial (MorseVariables M) A := X (.inr (.inr (i, j)))
def MorseUnknownMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (MorseVariables M) A) := Matrix.of lv

def gq (V : Matrix (Fin M) (Fin M) A) (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A))
    (D : MvPolynomial (Fin M) A) : Sg M → MvPolynomial (MorseVariables M) A
  | .inl i => yv i - ∑ j, lv i j * zr (lf V j)
  | .inr (i, j) => zr D * ∑ r, lv r i * lv r j - zr (K i j) + lv i j - lv j i

def e1 : Sg M ⊕ Fin M ≃ MorseVariables M where
  toFun := Sum.elim (Sum.elim (fun i => .inr (.inl i)) fun ij => .inr (.inr ij)) .inl
  invFun := Sum.elim .inr (Sum.elim (fun i => .inl (.inl i)) fun ij => .inl (.inr ij))
  left_inv := by rintro ((i | i) | i) <;> rfl
  right_inv := by rintro (i | i | i) <;> rfl
def e2 : Sg M ⊕ Fin M ≃ MorseVariables M where
  toFun := Sum.elim (Sum.elim .inl fun ij => .inr (.inr ij)) fun i => .inr (.inl i)
  invFun := Sum.elim (fun i => .inl (.inl i)) (Sum.elim .inr fun ij => .inl (.inr ij))
  left_inv := by rintro ((i | i) | i) <;> rfl
  right_inv := by rintro (i | i | i) <;> rfl

def jm (e : Sg M ⊕ Fin M ≃ MorseVariables M) (g : Sg M → MvPolynomial (MorseVariables M) A) : Matrix (Sg M) (Sg M) (MvPolynomial (MorseVariables M) A) :=
  Matrix.of fun i j => pderiv (e (.inl j)) (g i)

def dq (V : Matrix (Fin M) (Fin M) A) (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A))
    (D q : MvPolynomial (Fin M) A) : MvPolynomial (MorseVariables M) A :=
  (jm e1 (gq V K D)).det * (jm e2 (gq V K D)).det * (zr D * zr q * (MorseUnknownMatrix.det * (1 + MorseUnknownMatrix).det))

section pt
variable {κ : Type} [Field κ] (ρ : A →+* κ)

def pt : MorseVariables M → κ := Sum.elim 0 (Sum.elim 0 fun ij => if ij.1 = ij.2 then 1 else 0)
abbrev morseEvalAtPoint : MvPolynomial (MorseVariables M) A →+* κ := eval₂Hom ρ pt

theorem evp_zr_eq_constantCoeff (f : MvPolynomial (Fin M) A) : morseEvalAtPoint ρ (zr f) = ρ (constantCoeff f) := by
  have : (morseEvalAtPoint ρ).comp (zr (A := A) (M := M)).toRingHom = ρ.comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp [pt]
  exact RingHom.congr_fun this f
theorem evp_lv_eq_ite (i j : Fin M) : morseEvalAtPoint ρ (lv i j : MvPolynomial (MorseVariables M) A) = if i = j then 1 else 0 := by
  simp [pt]
theorem evp_yv_eq_zero (i : Fin M) : morseEvalAtPoint ρ (yv i : MvPolynomial (MorseVariables M) A) = 0 := by
  simp [pt]
theorem constantCoeff_linearForm (V : Matrix (Fin M) (Fin M) A) (j) : constantCoeff (lf V j) = 0 := by
  simp [lf, mulVec, dotProduct, xv]

variable {V : Matrix (Fin M) (Fin M) A} {K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)}
  {D : MvPolynomial (Fin M) A}

theorem evp_gq_eq_zero (hD : constantCoeff D = 1) (hK : ∀ i j, constantCoeff (K i j) = (1 : Matrix (Fin M) (Fin M) A) i j) (s : Sg M) :
    morseEvalAtPoint ρ (gq V K D s) = 0 := by
  rcases s with i | ⟨i, j⟩
  · simp only [gq, map_sub, map_sum, map_mul, evp_yv_eq_zero, evp_lv_eq_ite, evp_zr_eq_constantCoeff, constantCoeff_linearForm]
    simp
  · simp only [gq, map_sub, map_add, map_sum, map_mul, evp_lv_eq_ite, evp_zr_eq_constantCoeff, hD, hK]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem pderiv_zr_eq_zero {c : MorseVariables M} (h : ∀ k, Sum.inl k ≠ c) (f : MvPolynomial (Fin M) A) : pderiv c (zr f) = 0 :=
  pderiv_rename_ne h f

theorem pderiv_morseEquation_matrix_matrix (hD : constantCoeff D = 1) (i j k l : Fin M) :
    morseEvalAtPoint ρ (pderiv (.inr (.inr (k, l))) (gq V K D (.inr (i, j)))) = if i = k ∧ j = l then 2 else 0 := by
  have hz : ∀ f : MvPolynomial (Fin M) A, pderiv (.inr (.inr (k, l)) : MorseVariables M) (zr f) = 0 := fun f => pderiv_zr_eq_zero (by simp) f
  have hl : ∀ r s, morseEvalAtPoint ρ (pderiv (.inr (.inr (k, l)) : MorseVariables M) (lv r s : MvPolynomial (MorseVariables M) A)) =
      if r = k ∧ s = l then 1 else 0 := fun r s => by
    by_cases h : r = k ∧ s = l
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [pderiv_X_of_ne (by simpa using h), if_neg h, map_zero]
  have aux : ∀ (k j : Fin M) (P : Prop) [Decidable P], ∑ r, (if r = k ∧ P then (1 : κ) else 0) * (if r = j then 1 else 0) =
      if k = j ∧ P then 1 else 0 := fun k j P _ => by
    by_cases hP : P <;> simp [hP, eq_comm]
  have aux2 : ∀ (k j : Fin M) (P : Prop) [Decidable P], ∑ r, (if r = j then (1 : κ) else 0) * (if r = k ∧ P then 1 else 0) =
      if k = j ∧ P then 1 else 0 := fun k j P _ => by
    by_cases hP : P <;> simp [hP, eq_comm]
  simp only [gq, map_sub, map_add, pderiv_mul, hz, zero_mul, zero_add, sub_zero, map_sum, map_mul, hl, evp_lv_eq_ite, evp_zr_eq_constantCoeff, hD,
    map_one, one_mul, aux, aux2, Finset.sum_add_distrib]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : k = j <;> by_cases h4 : i = l <;>
    simp_all [eq_comm] <;> norm_num

theorem pderiv_lf_eq_C (V : Matrix (Fin M) (Fin M) A) (j k : Fin M) : pderiv k (lf V j) = C (V j k) := by
  simp [lf, mulVec, dotProduct, xv, pderiv_X, Pi.single_apply]

theorem pderiv_morseEquation_coord_matrix (i k l : Fin M) : morseEvalAtPoint ρ (pderiv (.inr (.inr (k, l))) (gq V K D (.inl i))) = 0 := by
  have hz : ∀ f : MvPolynomial (Fin M) A, pderiv (.inr (.inr (k, l)) : MorseVariables M) (zr f) = 0 := fun f => pderiv_zr_eq_zero (by simp) f
  simp only [gq, map_sub, map_sum, pderiv_mul, hz, mul_zero, add_zero, map_mul, evp_zr_eq_constantCoeff, constantCoeff_linearForm, map_zero, zero_sub]
  rw [pderiv_X_of_ne (by simp)]
  simp

theorem pderiv_morseEquation_coord_coord (i k : Fin M) : morseEvalAtPoint ρ (pderiv (.inr (.inl k)) (gq V K D (.inl i))) = if i = k then 1 else 0 := by
  have hz : ∀ f : MvPolynomial (Fin M) A, pderiv (.inr (.inl k) : MorseVariables M) (zr f) = 0 := fun f => pderiv_zr_eq_zero (by simp) f
  have hl : ∀ r s, pderiv (.inr (.inl k) : MorseVariables M) (lv r s : MvPolynomial (MorseVariables M) A) = 0 := fun r s =>
    pderiv_X_of_ne (by simp)
  simp only [gq, map_sub, map_sum, pderiv_mul, hz, hl, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  by_cases h : i = k
  · subst h
    simp
  · rw [pderiv_X_of_ne (by simpa using h)]
    simp [h]

theorem d_yz (i k : Fin M) : morseEvalAtPoint ρ (pderiv (.inl k) (gq V K D (.inl i))) = - ρ (V i k) := by
  have hl : ∀ r s, pderiv (.inl k : MorseVariables M) (lv r s : MvPolynomial (MorseVariables M) A) = 0 := fun r s => pderiv_X_of_ne (by simp)
  have hy : pderiv (.inl k : MorseVariables M) (yv i : MvPolynomial (MorseVariables M) A) = 0 := pderiv_X_of_ne (by simp)
  have hz : ∀ j, pderiv (.inl k : MorseVariables M) (zr (lf V j)) = zr (C (V j k)) := fun j => by
    rw [pderiv_rename Sum.inl_injective, pderiv_lf_eq_C]
  simp only [gq, map_sub, map_sum, pderiv_mul, hl, hy, hz, zero_mul, zero_add, map_zero, zero_sub, map_neg, map_mul, evp_lv_eq_ite,
    evp_zr_eq_constantCoeff, constantCoeff_C]
  simp

theorem det_blk {α β R : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]
    (J : Matrix (α ⊕ β) (α ⊕ β) R) (h : ∀ a b, J (.inl a) (.inr b) = 0) :
    J.det = J.toBlocks₁₁.det * J.toBlocks₂₂.det := by
  have h0 : J.toBlocks₁₂ = 0 := by
    ext a b
    exact h a b
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks J, h0]
  exact Matrix.det_fromBlocks_zero₁₂ _ _ _

theorem morseJacobian_lower_right_block (hD : constantCoeff D = 1) (e : Sg M ⊕ Fin M ≃ MorseVariables M) (he : ∀ ij, e (.inl (.inr ij)) = .inr (.inr ij)) :
    ((morseEvalAtPoint ρ).mapMatrix (jm e (gq V K D))).toBlocks₂₂ = (2 : κ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) κ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jm, he, pderiv_morseEquation_matrix_matrix ρ hD,
    Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem ev_j1 (hD : constantCoeff D = 1) : morseEvalAtPoint ρ (jm e1 (gq V K D)).det = 2 ^ Fintype.card (Fin M × Fin M) := by
  rw [RingHom.map_det, det_blk _ (fun a b => pderiv_morseEquation_coord_matrix ρ a b.1 b.2), morseJacobian_lower_right_block ρ hD e1 (fun _ => rfl), Matrix.det_smul, Matrix.det_one, mul_one]
  have : ((morseEvalAtPoint ρ).mapMatrix (jm e1 (gq V K D))).toBlocks₁₁ = 1 := by
    ext i k
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jm, Matrix.one_apply]
    exact pderiv_morseEquation_coord_coord ρ i k
  rw [this, Matrix.det_one, one_mul]

theorem ev_j2 (hD : constantCoeff D = 1) : morseEvalAtPoint ρ (jm e2 (gq V K D)).det =
    (- V.map ρ).det * 2 ^ Fintype.card (Fin M × Fin M) := by
  rw [RingHom.map_det, det_blk _ (fun a b => pderiv_morseEquation_coord_matrix ρ a b.1 b.2), morseJacobian_lower_right_block ρ hD e2 (fun _ => rfl), Matrix.det_smul, Matrix.det_one, mul_one]
  have : ((morseEvalAtPoint ρ).mapMatrix (jm e2 (gq V K D))).toBlocks₁₁ = - V.map ρ := by
    ext i k
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jm, Matrix.neg_apply]
    exact d_yz ρ i k
  rw [this]

end pt
end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open MvPolynomial Matrix
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
variable {A : Type} [CommRing A] {M : ℕ}

section abs
variable {R : Type} [CommRing R]

theorem sum_sq (l K : Matrix (Fin M) (Fin M) R) (v y : Fin M → R) (D : R) (hy : y = l *ᵥ v)
    (h : D • (lᵀ * l) - K + l - lᵀ = 0) : D * (y ⬝ᵥ y) = v ⬝ᵥ (K *ᵥ v) := by
  have e : K = D • (lᵀ * l) + l - lᵀ := by
    have h' : D • (lᵀ * l) + l - lᵀ - K = 0 := by
      rw [← h]
      abel
    exact (sub_eq_zero.1 h').symm
  have e1 : y ⬝ᵥ y = v ⬝ᵥ ((lᵀ * l) *ᵥ v) := by
    rw [hy, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
  have e2 : v ⬝ᵥ (lᵀ *ᵥ v) = v ⬝ᵥ (l *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [e, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, e1, e2,
    smul_eq_mul]
  ring

theorem one_of_sq [IsDomain R] (h2 : (2 : R) ≠ 0) (l : Matrix (Fin M) (Fin M) R) (h : lᵀ * l - 1 + l - lᵀ = 0)
    (hd : (1 + l).det ≠ 0) : l = 1 := by
  have ht : lᵀ * l - 1 + lᵀ - l = 0 := by
    have := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_add] using this
  have hs : l = lᵀ := by
    have e : (2 : R) • (l - lᵀ) = 0 := by
      have := sub_eq_zero.2 (h.trans ht.symm)
      rw [two_smul, ← this]
      abel
    rw [← sub_eq_zero]
    exact (smul_eq_zero.1 e).resolve_left h2
  have h1 : (1 + l) * (l - 1) = 0 := by
    have h0 : l * l - 1 = 0 := by
      have h' := h
      rw [← hs] at h'
      simpa using h'
    rw [← h0]
    noncomm_ring
  have h3 : (1 + l).det • (l - 1) = 0 := by
    calc (1 + l).det • (l - 1) = ((1 + l).det • (1 : Matrix (Fin M) (Fin M) R)) * (l - 1) := by simp
      _ = 0 := by rw [← Matrix.adjugate_mul, Matrix.mul_assoc, h1, mul_zero]
  rw [← sub_eq_zero]
  exact (smul_eq_zero.1 h3).resolve_left hd
end abs

section model
variable (V : Matrix (Fin M) (Fin M) A) (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A))
  (D q : MvPolynomial (Fin M) A)

abbrev MorseModelRing : Type := OpenZeroLocusRing (gq V K D) (dq V K D q)
abbrev mkE : MvPolynomial (MorseVariables M ⊕ Unit) A →+* MorseModelRing V K D q := Ideal.Quotient.mk _
def sE : MvPolynomial (MorseVariables M) A →+* MorseModelRing V K D q :=
  (mkE V K D q).comp (rename Sum.inl : MvPolynomial (MorseVariables M) A →ₐ[A] MvPolynomial (MorseVariables M ⊕ Unit) A).toRingHom
def toZ : MvPolynomial (Fin M) A →+* MorseModelRing V K D q :=
  (mkE V K D q).comp (rename (Sum.inl ∘ e1 ∘ Sum.inr) : MvPolynomial (Fin M) A →ₐ[A] MvPolynomial (MorseVariables M ⊕ Unit) A).toRingHom
def toY : MvPolynomial (Fin M) A →+* MorseModelRing V K D q :=
  (mkE V K D q).comp (rename (Sum.inl ∘ e2 ∘ Sum.inr) : MvPolynomial (Fin M) A →ₐ[A] MvPolynomial (MorseVariables M ⊕ Unit) A).toRingHom

theorem etale_z : (toZ V K D q).Etale :=
  etale_of_jacobian_dvd e1 (gq V K D) (dq V K D q) ⟨_, by rw [dq, mul_assoc]; rfl⟩
theorem etale_y : (toY V K D q).Etale :=
  etale_of_jacobian_dvd e2 (gq V K D) (dq V K D q) ⟨(jm e1 (gq V K D)).det * (zr D * zr q * (MorseUnknownMatrix.det * (1 + MorseUnknownMatrix).det)), by
    rw [dq]; change _ = (jm e2 (gq V K D)).det * _; ring⟩

theorem toZ_eq (p : MvPolynomial (Fin M) A) : toZ V K D q p = sE V K D q (zr p) := by
  simp only [toZ, sE, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_rename]
  rfl
theorem morseCoordMap_X (i : Fin M) : toY V K D q (X i) = sE V K D q (yv i) := by
  simp only [toY, sE, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
  rfl

theorem sE_gq_eq_zero (s : Sg M) : sE V K D q (gq V K D s) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨Sum.inl s, rfl⟩)
theorem mkE_X_mul_sE_dq_eq_one : mkE V K D q (X (Sum.inr ())) * sE V K D q (dq V K D q) = 1 := by
  have : mkE V K D q (X (Sum.inr ()) * rename Sum.inl (dq V K D q) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨Sum.inr (), rfl⟩)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at this
  exact this
theorem isUnit_sE_dq : IsUnit (sE V K D q (dq V K D q)) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact mkE_X_mul_sE_dq_eq_one V K D q)

theorem sE_mul_sum_sq_eq_quadratic_form : sE V K D q (zr D) * ∑ i, sE V K D q (yv i) ^ 2 = sE V K D q (zr (lf V ⬝ᵥ (K *ᵥ lf V))) := by
  let f := (sE V K D q).comp (zr (A := A) (M := M)).toRingHom
  let l := (sE V K D q).mapMatrix MorseUnknownMatrix
  let v : Fin M → MorseModelRing V K D q := fun j => f (lf V j)
  let y : Fin M → MorseModelRing V K D q := fun i => sE V K D q (yv i)
  have hy : y = l *ᵥ v := by
    funext i
    have := sE_gq_eq_zero V K D q (.inl i)
    simp only [gq, map_sub, map_sum, map_mul] at this
    exact sub_eq_zero.1 this
  have hΦ : sE V K D q (zr D) • (lᵀ * l) - f.mapMatrix K + l - lᵀ = 0 := by
    ext i j
    have := sE_gq_eq_zero V K D q (.inr (i, j))
    simp only [gq, map_sub, map_add, map_sum, map_mul] at this
    exact this
  have := sum_sq l (f.mapMatrix K) v y _ hy hΦ
  have e3 : f (lf V ⬝ᵥ (K *ᵥ lf V)) = v ⬝ᵥ (f.mapMatrix K *ᵥ v) := by
    have e5 : (⇑f ∘ (K *ᵥ lf V)) = f.mapMatrix K *ᵥ v := funext fun i => RingHom.map_mulVec f K (lf V) i
    rw [RingHom.map_dotProduct, e5]
    rfl
  have e4 : ∑ i, sE V K D q (yv i) ^ 2 = y ⬝ᵥ y := Finset.sum_congr rfl fun i _ => pow_two _
  rw [e4, this]
  exact e3.symm
end model

section pt
variable {κ : Type} [Field κ] (ρ : A →+* κ)
variable {V : Matrix (Fin M) (Fin M) A} {K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)}
  {D q : MvPolynomial (Fin M) A}

structure Hy (ρ : A →+* κ) (V : Matrix (Fin M) (Fin M) A) (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A))
    (D q : MvPolynomial (Fin M) A) : Prop where
  hD : constantCoeff D = 1
  hK : ∀ i j, constantCoeff (K i j) = (1 : Matrix (Fin M) (Fin M) A) i j
  hq : ρ (constantCoeff q) ≠ 0
  h2 : (2 : κ) ≠ 0
  hV : (V.map ρ).det ≠ 0

theorem evalNode_mapMatrix_eq_one : (morseEvalAtPoint ρ).mapMatrix (MorseUnknownMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (MorseVariables M) A)) = 1 := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, MorseUnknownMatrix, Matrix.of_apply, evp_lv_eq_ite, Matrix.one_apply]

theorem evalNode_det_ne_zero (h : Hy ρ V K D q) : morseEvalAtPoint ρ (dq V K D q) ≠ 0 := by
  have h2 := h.h2
  have e1 : morseEvalAtPoint ρ (MorseUnknownMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (MorseVariables M) A)).det = 1 := by
    rw [RingHom.map_det, evalNode_mapMatrix_eq_one, Matrix.det_one]
  have e2 : morseEvalAtPoint ρ (1 + MorseUnknownMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (MorseVariables M) A)).det ≠ 0 := by
    rw [RingHom.map_det, map_add, evalNode_mapMatrix_eq_one, map_one, ← two_smul κ, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ h2
  rw [dq, map_mul, map_mul, map_mul, map_mul, map_mul, ev_j1 ρ h.hD, ev_j2 ρ h.hD, evp_zr_eq_constantCoeff, evp_zr_eq_constantCoeff, h.hD, e1, map_one, one_mul, one_mul,
    Matrix.det_neg]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (mul_ne_zero (mul_ne_zero ?_ h.hV) (pow_ne_zero _ h2))) (mul_ne_zero h.hq e2)
  simp

theorem eval_rename_inl_eq_pointEval (c : Unit → κ) (p : MvPolynomial (MorseVariables M) A) :
    eval₂Hom ρ (Sum.elim pt c) (rename Sum.inl p) = morseEvalAtPoint ρ p := by
  simp only [coe_eval₂Hom, eval₂_rename]
  rfl

def evE (h : Hy ρ V K D q) : MorseModelRing V K D q →+* κ :=
  Ideal.Quotient.lift _ (eval₂Hom ρ (Sum.elim pt fun _ => (morseEvalAtPoint ρ (dq V K D q))⁻¹)) (by
    have : Ideal.span (Set.range (eqs (gq V K D) (dq V K D q))) ≤
        RingHom.ker (eval₂Hom ρ (Sum.elim pt fun _ => (morseEvalAtPoint ρ (dq V K D q))⁻¹)) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨s | u, rfl⟩
      · exact (eval_rename_inl_eq_pointEval ρ _ _).trans (evp_gq_eq_zero ρ h.hD h.hK s)
      · simp only [eqs, Sum.elim_inr, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one, eval_rename_inl_eq_pointEval]
        rw [eval₂Hom_X', Sum.elim_inr, inv_mul_cancel₀ (evalNode_det_ne_zero ρ h), sub_self]
    exact fun a ha => this ha)

theorem morseModelEval_inclusion (h : Hy ρ V K D q) (p : MvPolynomial (MorseVariables M) A) : evE ρ h (sE V K D q p) = morseEvalAtPoint ρ p :=
  eval_rename_inl_eq_pointEval ρ _ p
theorem morseModelEval_mk_C (h : Hy ρ V K D q) (a : A) : evE ρ h (mkE V K D q (C a)) = ρ a :=
  eval₂Hom_C _ _ _

theorem pi_eq (h : Hy ρ V K D q) (h2 : IsUnit (2 : A)) {W : Matrix (Fin M) (Fin M) A} (hWV : W * V = 1) (θ : κ →+* A)
    (hθ : ∀ x, ρ (θ x) = x) {S : Type} [CommRing S] [IsDomain S] (π : MorseModelRing V K D q →+* S)
    (hA : ∀ a, ρ a = 0 → π (mkE V K D q (C a)) = 0) (hy : ∀ i, π (sE V K D q (yv i)) = 0) :
    π = (((π.comp (mkE V K D q)).comp C).comp θ).comp (evE ρ h) := by
  let f : MvPolynomial (MorseVariables M) A →+* S := π.comp (sE V K D q)
  have fy : ∀ i, f (yv i) = 0 := hy
  have hdu : IsUnit (f (dq V K D q)) := (isUnit_sE_dq V K D q).map π
  let l := f.mapMatrix MorseUnknownMatrix
  have hd2 : IsUnit l.det ∧ IsUnit (1 + l).det := by
    have e1 : f MorseUnknownMatrix.det = l.det := RingHom.map_det _ _
    have e2 : f (1 + MorseUnknownMatrix).det = (1 + l).det := by
      rw [RingHom.map_det, map_add, map_one]
    rw [dq, map_mul, map_mul, map_mul, map_mul, map_mul, e1, e2] at hdu
    have := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hdu)
    exact ⟨isUnit_of_mul_isUnit_left this, isUnit_of_mul_isUnit_right this⟩
  let v : Fin M → S := fun j => f (zr (lf V j))
  have hlv : l *ᵥ v = 0 := by
    funext i
    have e := congrArg π (sE_gq_eq_zero V K D q (.inl i))
    simp only [gq, map_sub, map_sum, map_mul, map_zero] at e
    have e' : f (yv i) - ∑ j, l i j * v j = 0 := e
    rw [fy, zero_sub, neg_eq_zero] at e'
    exact e'
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd2.1.ne_zero hlv
  let g : A →+* S := f.comp C
  let zq : Fin M → S := fun k => f (zr (X k))
  have hv : v = (V.map g) *ᵥ zq := by
    funext j
    simp only [v, lf, mulVec, dotProduct, xv, map_sum, map_mul, Matrix.map_apply, zq, g, RingHom.comp_apply, rename_C]
  have hz0 : zq = 0 := by
    have e : (W.map g) * (V.map g) = 1 := by
      rw [← Matrix.map_mul, hWV]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [← Matrix.one_mulVec zq, ← e, ← Matrix.mulVec_mulVec, ← hv, hv0, Matrix.mulVec_zero]
  have hc : ∀ p, f (zr p) = g (constantCoeff p) := fun p => by
    have : f.comp (zr (A := A) (M := M)).toRingHom = g.comp constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [g]
      · intro i
        have e : f (zr (X i)) = 0 := congrFun hz0 i
        simpa using e
    exact RingHom.congr_fun this p
  have h2' : (2 : S) ≠ 0 := by
    have := (h2.map g).ne_zero
    rwa [map_ofNat] at this
  have hΦ : lᵀ * l - 1 + l - lᵀ = 0 := by
    ext i j
    have e := congrArg π (sE_gq_eq_zero V K D q (.inr (i, j)))
    simp only [gq, map_sub, map_add, map_sum, map_mul, map_zero] at e
    have e' : f (zr D) * ∑ r, l r i * l r j - f (zr (K i j)) + l i j - l j i = 0 := e
    rw [hc, hc, h.hD, h.hK, map_one, one_mul] at e'
    have e3 : g ((1 : Matrix (Fin M) (Fin M) A) i j) = (1 : Matrix (Fin M) (Fin M) S) i j := by
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    rw [e3] at e'
    exact e'
  have hl : l = 1 := one_of_sq h2' l hΦ hd2.2.ne_zero
  let T : κ →+* S := g.comp θ
  have hT : ((π.comp (mkE V K D q)).comp C).comp θ = T := by
    ext x
    simp [T, g, f, sE]
  rw [hT]
  have hg : ∀ a, g a = T (ρ a) := fun a => by
    have := hA (a - θ (ρ a)) (by rw [map_sub, hθ, sub_self])
    rw [C_sub, map_sub, map_sub, sub_eq_zero] at this
    simpa [g, f, sE, T] using this
  have hf : f = T.comp (morseEvalAtPoint ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, coe_eval₂Hom, eval₂_C]
      exact hg a
    · rintro (k | i | ⟨i, j⟩)
      · have e : f (zr (X k)) = 0 := congrFun hz0 k
        rw [rename_X] at e
        rw [e]
        simp [pt]
      · rw [show (X (.inr (.inl i)) : MvPolynomial (MorseVariables M) A) = yv i from rfl, fy]
        simp [pt]
      · have e : f (X (.inr (.inr (i, j)))) = (1 : Matrix (Fin M) (Fin M) S) i j := congrFun (congrFun hl i) j
        rw [e, RingHom.comp_apply, show (X (.inr (.inr (i, j))) : MvPolynomial (MorseVariables M) A) = lv i j from rfl, evp_lv_eq_ite,
          Matrix.one_apply]
        split_ifs <;> simp
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply]
    rw [morseModelEval_mk_C]
    have := hg a
    simpa [g, f, sE] using this
  · rintro (c | u)
    · have e : mkE V K D q (X (Sum.inl c)) = sE V K D q (X c) := by simp [sE]
      simp only [RingHom.comp_apply]
      rw [e, morseModelEval_inclusion]
      exact RingHom.congr_fun hf (X c)
    · obtain rfl : u = () := rfl
      have e1 := congrArg π (mkE_X_mul_sE_dq_eq_one V K D q)
      rw [map_mul, map_one] at e1
      have e2 : f (dq V K D q) = T (morseEvalAtPoint ρ (dq V K D q)) := RingHom.congr_fun hf _
      change _ * f _ = 1 at e1
      rw [e2] at e1
      have e3 : evE ρ h (mkE V K D q (X (Sum.inr ()))) = (morseEvalAtPoint ρ (dq V K D q))⁻¹ := eval₂Hom_X' _ _ _
      simp only [RingHom.comp_apply]
      rw [e3]
      have e4 : T (morseEvalAtPoint ρ (dq V K D q))⁻¹ * T (morseEvalAtPoint ρ (dq V K D q)) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (evalNode_det_ne_zero ρ h), map_one]
      exact mul_right_cancel₀ (fun h0 => by rw [h0, mul_zero] at e1; exact zero_ne_one e1) (e1.trans e4.symm)

theorem prime_unique (h : Hy ρ V K D q) (h2 : IsUnit (2 : A)) {W : Matrix (Fin M) (Fin M) A} (hWV : W * V = 1) (θ : κ →+* A)
    (hθ : ∀ x, ρ (θ x) = x) (Q : Ideal (MorseModelRing V K D q)) [Q.IsPrime] (hA : ∀ a, ρ a = 0 → mkE V K D q (C a) ∈ Q)
    (hy : ∀ i, sE V K D q (yv i) ∈ Q) : Q = RingHom.ker (evE ρ h) := by
  have e := pi_eq ρ h h2 hWV θ hθ (S := MorseModelRing V K D q ⧸ Q) (Ideal.Quotient.mk Q) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (hA a ha))
    (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hy i))
  have hle : RingHom.ker (evE ρ h) ≤ Q := fun x hx => by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [e, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  have hs : Function.Surjective (evE ρ h) := fun x => ⟨mkE V K D q (C (θ x)), by rw [morseModelEval_mk_C, hθ]⟩
  have hm := RingHom.ker_isMaximal_of_surjective (evE ρ h) hs
  exact (hm.eq_of_le (Ideal.IsPrime.ne_top ‹_›) hle).symm
end pt

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
attribute [local instance] MvPolynomial.gradedAlgebra

theorem hyp_pull {R : Type} [CommRing R] {M : ℕ} {F : MvPolynomial (Fin (M + 1)) R} {Y : Scheme.{0}}
    {i : Y ⟶ Proj (HomogeneousGrading₂ R M)} (h : DworkFamily.DworkGeometryAllRanks.Hyp M F i) {E : Type} [CommRing E] (φ : R →+* E) (a : Fin (M + 1) → E)
    (g : Sp E ⟶ Proj (HomogeneousGrading₂ R M)) (hg : IsHomogeneousCoords g a) (hπ : g ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom φ))
    (s v : E) (hv : IsUnit v) (hs : s * v = eval₂Hom φ a F) :
    ∃ e : Sp (E ⧸ Ideal.span {s}) ⟶ Y, IsPullback (specMapOfRingHom₂ (Ideal.Quotient.mk (Ideal.span {s}))) e g i := by
  have := h.1
  let mk := Ideal.Quotient.mk (Ideal.span {s})
  let ρ : Sp (E ⧸ Ideal.span {s}) ⟶ Sp E := specMapOfRingHom₂ mk
  have hs0 : mk s = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self s)
  have hρ : IsClosedImmersion ρ := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨e, he⟩ := (h.2 (.of (E ⧸ Ideal.span {s})) (ρ ≫ g) (fun l => mk (a l)) (CommRingCat.ofHom φ ≫ CommRingCat.ofHom mk)
    (hg.nat (CommRingCat.ofHom mk)) (by rw [Category.assoc, hπ, ← Spec.map_comp])).2 (by
      have : mk (eval₂Hom φ a F) = 0 := by rw [← hs, map_mul, hs0, zero_mul]
      rw [map_eval₂Hom] at this
      exact this)
  refine ⟨e, ?_⟩
  have hi : IsClosedImmersion (pullback.fst g i) := inferInstance
  have : IsAffine (pullback g i) := isAffine_of_isAffineHom (pullback.fst g i)
  let t := (pullback g i).isoSpec
  obtain ⟨χ, hχ⟩ := Spec.map_surjective (t.inv ≫ pullback.fst g i)
  have h0 := (h.2 _ (Spec.map χ ≫ g) (fun l => χ.hom (a l)) (CommRingCat.ofHom φ ≫ χ) (hg.nat χ)
    (by rw [Category.assoc, hπ, ← Spec.map_comp])).1 ⟨t.inv ≫ pullback.snd g i, by
      rw [Category.assoc, ← pullback.condition, hχ, Category.assoc]⟩
  have hχs : χ.hom s = 0 := by
    have e1 : χ.hom (eval₂Hom φ a F) = 0 := (map_eval₂Hom _ _ _ _).trans h0
    rw [← hs, map_mul] at e1
    exact (hv.map χ.hom).mul_left_eq_zero.1 e1
  let κ : E ⧸ Ideal.span {s} →+* _ := Ideal.Quotient.lift _ χ.hom fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, hχs, mul_zero]
  have hκ : CommRingCat.ofHom mk ≫ CommRingCat.ofHom κ = χ := by
    ext x
    rfl
  let k : Sp (E ⧸ Ideal.span {s}) ⟶ pullback g i := pullback.lift ρ e he.symm
  have e1 : k ≫ pullback.fst _ _ = ρ := pullback.lift_fst _ _ _
  have e2 : k ≫ pullback.snd _ _ = e := pullback.lift_snd _ _ _
  have e3 : (t.hom ≫ Spec.map (CommRingCat.ofHom κ)) ≫ ρ = pullback.fst _ _ := by
    rw [Category.assoc, ← Spec.map_comp, hκ, hχ, t.hom_inv_id_assoc]
  have : IsIso k := ⟨t.hom ≫ Spec.map (CommRingCat.ofHom κ), by
    rw [← cancel_mono ρ, Category.assoc, e3, e1, Category.id_comp], by
    rw [← cancel_mono (pullback.fst _ _), Category.assoc, e1, e3, Category.id_comp]⟩
  exact IsPullback.of_iso_pullback ⟨he.symm⟩ (asIso k) e1 e2

def principalQuotientMap {R E : Type} [CommRing R] [CommRing E] (f : R →+* E) (r : R) :
    R ⧸ Ideal.span {r} →+* E ⧸ Ideal.span {f r} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp f) fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [RingHom.comp_apply, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (f r)), mul_zero]

theorem etale_spec_quotient_map_of_etale {R E : Type} [CommRing R] [CommRing E] (f : R →+* E) (hf : f.Etale) (r : R) : Etale (specMapOfRingHom₂ (principalQuotientMap f r)) := by
  have hp : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f r}))) (CommRingCat.ofHom (principalQuotientMap f r)) := by
    have hc : ∀ (c : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))) (x : R),
        c.inl.hom (f x) = c.inr.hom (Ideal.Quotient.mk _ x) := fun c x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom c.condition) x
    let ds : ∀ c : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r}))),
        E ⧸ Ideal.span {f r} →+* c.pt := fun c => Ideal.Quotient.lift _ c.inl.hom fun p hp => by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      rw [map_mul, hc, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self r), map_zero, mul_zero]
    refine IsPushout.of_isColimit' ⟨by ext x; rfl⟩ (PushoutCocone.IsColimit.mk _ (fun c => CommRingCat.ofHom (ds c)) ?_ ?_ ?_)
    · intro c
      ext x
      rfl
    · intro c
      ext x
      exact hc c x
    · intro c m h1 _
      ext x
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) x
  have h1 : Etale (specMapOfRingHom₂ f) := HasRingHomProperty.Spec_iff.2 hf
  exact MorphismProperty.of_isPullback (isPullback_SpecMap_of_isPushout _ _ _ _ hp) h1

section chart
variable {A : Type} [CommRing A] {M : ℕ}

def aP (η : Fin M → Aˣ) : Fin (M + 1) → MvPolynomial (Fin M) A := Fin.cons 1 fun k => C (η k : A) * (1 + X k)

theorem chart_z (η : Fin M → Aˣ) : ∃ ψ : HomogeneousLocalization.Away (HomogeneousGrading₂ A M) (X 0) →ₐ[A] MvPolynomial (Fin M) A,
    Function.Bijective ψ ∧ ∀ l, ψ (ProjSpace.ratio A M 0 l) = aP η l := by
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq A M 0 (aP η) (by simp [aP])
  let φ : MvPolynomial (Fin M) A →ₐ[A] HomogeneousLocalization.Away (HomogeneousGrading₂ A M) (X 0) :=
    aeval fun k => algebraMap A _ ((η k)⁻¹ : Aˣ).1 * ProjSpace.ratio A M 0 k.succ - 1
  have h1 : ψ.comp φ = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.coe_comp, Function.comp_apply, φ, aeval_X, map_sub, map_mul, AlgHom.commutes, hψ, map_one,
      AlgHom.coe_id, id_eq]
    simp only [aP, Fin.cons_succ, algebraMap_eq, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]
    ring
  have h2 : φ.comp ψ = AlgHom.id A _ := by
    apply AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio A M 0)
    rintro _ ⟨l, rfl⟩
    simp only [AlgHom.coe_comp, Function.comp_apply, hψ, AlgHom.coe_id, id_eq]
    refine Fin.cases ?_ (fun k => ?_) l
    · simp [aP, ProjSpace.ratio_self]
    · have e : φ (C (η k : A) * (1 + X k)) = algebraMap A _ (η k : A) *
          (1 + (algebraMap A _ ((η k)⁻¹ : Aˣ).1 * ProjSpace.ratio A M 0 k.succ - 1)) := by
        simp only [φ, map_mul, map_add, map_one, aeval_X, aeval_C]
      simp only [aP, Fin.cons_succ]
      rw [e, add_sub_cancel, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  exact ⟨ψ, ⟨Function.LeftInverse.injective (g := φ) fun x => DFunLike.congr_fun h2 x,
    Function.RightInverse.surjective (g := φ) fun x => DFunLike.congr_fun h1 x⟩, hψ⟩
end chart

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open MvPolynomial Matrix
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
variable {A κ : Type} [CommRing A] [Field κ] {M : ℕ}

def ProdOneAddX (A : Type) [CommRing A] (M : ℕ) : MvPolynomial (Fin M) A := ∏ k, (1 + X k)
def qp (A : Type) [CommRing A] (M : ℕ) : MvPolynomial (Fin M) A := ∏ k, ∑ j ∈ Finset.range (M + 1), (1 + X k) ^ j
def qf (M : ℕ) (π : A) : MvPolynomial (Fin M) A := ∑ i, X i ^ 2 - C π

structure Dat (ρ : A →+* κ) (θ : κ →+* A) (tA : A) (t0 : κ) (η : Fin M → Aˣ) (V W : Matrix (Fin M) (Fin M) A)
    (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)) (c : A) : Prop where
  hθ : ∀ x, ρ (θ x) = x
  ht : ρ tA = t0
  hη : ∀ k, (η k : A) ^ (M + 1) = 1
  hP : (∏ k, (η k : A)) * θ t0 = 1
  hN : IsUnit ((M + 1 : ℕ) : A)
  h2 : IsUnit (2 : A)
  hWV : W * V = 1
  hK : ∀ i j, constantCoeff (K i j) = (1 : Matrix (Fin M) (Fin M) A) i j
  hQ : lf V ⬝ᵥ (K *ᵥ lf V) = C c * Hf A M
  hc : c * ((M + 1 : ℕ) : A) * ∏ k, (η k : A) = 1
  hmax : ∀ Q : Ideal A, Q.IsPrime → tA - θ t0 ∈ Q → ∀ a, ρ a = 0 → a ∈ Q

variable {ρ : A →+* κ} {θ : κ →+* A} {tA : A} {t0 : κ} {η : Fin M → Aˣ} {V W : Matrix (Fin M) (Fin M) A}
  {K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)} {c : A}

theorem Dat.hy (d : Dat ρ θ tA t0 η V W K c) : Hy ρ V K (ProdOneAddX A M) (qp A M) where
  hD := by simp [ProdOneAddX]
  hK := d.hK
  hq := by
    have : constantCoeff (qp A M) = ((M + 1 : ℕ) : A) ^ M := by simp [qp]
    rw [this]
    exact ((d.hN.pow M).map ρ).ne_zero
  h2 := by
    have := (d.h2.map ρ).ne_zero
    rwa [map_ofNat] at this
  hV := by
    have e : (W.map ρ) * (V.map ρ) = 1 := by
      rw [← Matrix.map_mul, d.hWV]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact right_ne_zero_of_mul_eq_one this

theorem dworkForm_in_node_coordinates (d : Dat ρ θ tA t0 η V W K c) : eval₂Hom C (aP η) (DworkFamily.DworkGeometryAllRanks.dwF M 1 tA) =
    Hf A M - C (((M + 1 : ℕ) : A) * (∏ k, (η k : A)) * (tA - θ t0)) * ProdOneAddX A M := by
  have e1 : ∀ k : Fin M, (aP η k.succ) ^ (M + 1) = (1 + X k) ^ (M + 1) := fun k => by
    simp only [aP, Fin.cons_succ, mul_pow, ← C_pow, d.hη, C_1, one_mul]
  have e2 : ∏ k : Fin (M + 1), aP η k = C (∏ k, (η k : A)) * ProdOneAddX A M := by
    rw [Fin.prod_univ_succ]
    simp only [aP, Fin.cons_zero, Fin.cons_succ, one_mul, Finset.prod_mul_distrib, ProdOneAddX, map_prod]
  have e3 : ∀ (k : Fin (M + 1)) (n : ℕ), eval₂Hom C (aP η) (X k ^ n) = aP η k ^ n := fun k n => by
    simp
  have e4 : eval₂Hom C (aP η) (∏ k, X k) = ∏ k, aP η k := by simp
  have e5 : (C ((M + 1 : ℕ) : A) : MvPolynomial (Fin M) A) =
      C ((M + 1 : ℕ) : A) * C (∏ k, (η k : A)) * C (θ t0) := by
    rw [mul_assoc, ← C_mul, d.hP, C_1, mul_one]
  have e7 : ∀ b : A, eval₂Hom C (aP η) (C b) = C b := fun b => by simp
  rw [DworkFamily.DworkGeometryAllRanks.dwF, map_sub, map_sum, map_mul, e4, e2, e7]
  simp only [e3, ite_self, C_1, one_mul]
  rw [Fin.sum_univ_succ]
  simp only [e1]
  have e6 : aP η 0 = 1 := rfl
  rw [e6, one_pow, Hf]
  change _ = 1 + _ - C ((M + 1 : ℕ) : A) * ProdOneAddX A M - _
  rw [e5]
  simp only [C_mul, C_sub]
  ring

section em
variable (V K) in
abbrev DworkMorseModelRing : Type := MorseModelRing V K (ProdOneAddX A M) (qp A M)

variable (V K) in
abbrev toMorseModelRing : MvPolynomial (Fin M) A →+* DworkMorseModelRing V K := toZ V K (ProdOneAddX A M) (qp A M)
variable (V K) in
abbrev tY : MvPolynomial (Fin M) A →+* DworkMorseModelRing V K := toY V K (ProdOneAddX A M) (qp A M)
variable (V K) in
abbrev tS : MvPolynomial (MorseVariables M) A →+* DworkMorseModelRing V K := sE V K (ProdOneAddX A M) (qp A M)

theorem tY_C_eq_tZ_C (a : A) : tY V K (C a) = toMorseModelRing V K (C a) := by
  simp [toY, toZ]

theorem s_rel (d : Dat ρ θ tA t0 η V W K c) : tY V K (qf M (tA - θ t0)) *
    (toMorseModelRing V K (ProdOneAddX A M) * toMorseModelRing V K (C (((M + 1 : ℕ) : A) * ∏ k, (η k : A)))) =
    eval₂Hom ((toMorseModelRing V K).comp C) (fun l => toMorseModelRing V K (aP η l)) (DworkFamily.DworkGeometryAllRanks.dwF M 1 tA) := by
  have e0 : toMorseModelRing V K (eval₂Hom C (aP η) (DworkFamily.DworkGeometryAllRanks.dwF M 1 tA)) = _ := map_eval₂Hom C (aP η) (toMorseModelRing V K) _
  refine Eq.trans ?_ e0
  rw [dworkForm_in_node_coordinates d]
  have hs := sE_mul_sum_sq_eq_quadratic_form V K (ProdOneAddX A M) (qp A M)
  rw [← toZ_eq, ← toZ_eq, d.hQ] at hs
  have h1 : toMorseModelRing V K (C c) * toMorseModelRing V K (C (((M + 1 : ℕ) : A) * ∏ k, (η k : A))) = 1 := by
    rw [← map_mul, ← C_mul, ← mul_assoc, d.hc, C_1, map_one]
  rw [map_mul] at hs
  have e1 : toMorseModelRing V K (C (((M + 1 : ℕ) : A) * (∏ k, (η k : A)) * (tA - θ t0))) =
      toMorseModelRing V K (C (((M + 1 : ℕ) : A) * ∏ k, (η k : A))) * toMorseModelRing V K (C (tA - θ t0)) := by
    rw [← map_mul, ← C_mul]
  have e2 : tY V K (qf M (tA - θ t0)) = ∑ i, tS V K (yv i) ^ 2 - toMorseModelRing V K (C (tA - θ t0)) := by
    simp only [qf, map_sub, map_sum, map_pow, morseCoordMap_X, tY_C_eq_tZ_C]
  rw [map_sub (toMorseModelRing V K), map_mul (toMorseModelRing V K) (C _) (ProdOneAddX A M), e1, e2]
  linear_combination (toMorseModelRing V K (C (((M + 1 : ℕ) : A) * ∏ k, (η k : A)))) * hs + toMorseModelRing V K (Hf A M) * h1

theorem isUnit_prodOneAddX_and_morseUnitPolynomial : IsUnit (toMorseModelRing V K (ProdOneAddX A M)) ∧ IsUnit (toMorseModelRing V K (qp A M)) := by
  have hd : zr (ProdOneAddX A M) * zr (qp A M) ∣ dq V K (ProdOneAddX A M) (qp A M) := by
    unfold dq
    exact (dvd_mul_right _ _).mul_left _
  have this := isUnit_of_dvd_unit (map_dvd (tS V K) hd) (isUnit_sE_dq V K (ProdOneAddX A M) (qp A M))
  rw [map_mul, ← toZ_eq, ← toZ_eq] at this
  exact ⟨isUnit_of_mul_isUnit_left this, isUnit_of_mul_isUnit_right this⟩

theorem key (d : Dat ρ θ tA t0 η V W K c) (Q : Ideal (DworkMorseModelRing V K)) [Q.IsPrime] (hs : tY V K (qf M (tA - θ t0)) ∈ Q)
    (hy : ∀ i, tS V K (yv i) ∈ Q) : Q = RingHom.ker (evE ρ d.hy) := by
  have hπ : toMorseModelRing V K (C (tA - θ t0)) ∈ Q := by
    have e2 : tY V K (qf M (tA - θ t0)) = ∑ i, tS V K (yv i) ^ 2 - toMorseModelRing V K (C (tA - θ t0)) := by
      simp only [qf, map_sub, map_sum, map_pow, morseCoordMap_X, tY_C_eq_tZ_C]
    rw [e2] at hs
    have h1 : ∑ i, tS V K (yv i) ^ 2 ∈ Q := Ideal.sum_mem _ fun i _ => Ideal.pow_mem_of_mem _ (hy i) 2 two_pos
    have h3 := Ideal.sub_mem _ h1 hs
    rwa [sub_sub_cancel] at h3
  refine prime_unique ρ d.hy d.h2 d.hWV θ d.hθ Q (fun a ha => ?_) hy
  have hq : (Q.comap ((toMorseModelRing V K).comp C)).IsPrime := Ideal.comap_isPrime _ _
  have := d.hmax _ hq hπ a ha
  have e : mkE V K (ProdOneAddX A M) (qp A M) (C a) = toMorseModelRing V K (C a) := by simp [toZ]
  rw [e]
  exact this

theorem z_of_root (Q : Ideal (DworkMorseModelRing V K)) [Q.IsPrime] (h : ∀ k, toMorseModelRing V K ((1 + X k) ^ (M + 1) - 1) ∈ Q) (k : Fin M) :
    toMorseModelRing V K (X k) ∈ Q := by
  have hd : (∑ j ∈ Finset.range (M + 1), (1 + X k) ^ j) ∣ qp A M := by
    unfold qp
    exact Finset.dvd_prod_of_mem (fun k : Fin M => ∑ j ∈ Finset.range (M + 1), (1 + X k : MvPolynomial (Fin M) A) ^ j)
      (Finset.mem_univ k)
  have hu : IsUnit (toMorseModelRing V K (∑ j ∈ Finset.range (M + 1), (1 + X k) ^ j)) :=
    isUnit_of_dvd_unit (map_dvd (toMorseModelRing V K) hd) (isUnit_prodOneAddX_and_morseUnitPolynomial (V := V) (K := K)).2
  have e := h k
  rw [← geom_sum_mul, add_sub_cancel_left, map_mul] at e
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 e

theorem y_of_z (Q : Ideal (DworkMorseModelRing V K)) (h : ∀ k, toMorseModelRing V K (X k) ∈ Q) (i : Fin M) : tS V K (yv i) ∈ Q := by
  have e := sE_gq_eq_zero V K (ProdOneAddX A M) (qp A M) (.inl i)
  simp only [gq, map_sub, map_sum, map_mul] at e
  rw [sub_eq_zero.1 e]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
  rw [← toZ_eq]
  simp only [lf, mulVec, dotProduct, xv, Matrix.map_apply, map_sum, map_mul]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)

theorem prime_eq_ker_constantCoeff (d : Dat ρ θ tA t0 η V W K c) (Q : Ideal (MvPolynomial (Fin M) A)) [Q.IsPrime] (hz : ∀ k, X k ∈ Q)
    (hπ : C (tA - θ t0) ∈ Q) : Q = RingHom.ker (ρ.comp constantCoeff) := by
  have hle : RingHom.ker (ρ.comp constantCoeff) ≤ Q := fun f hf => by
    obtain ⟨g, hg⟩ := exists_lin f
    rw [hg]
    refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hz i))
    have hq : (Q.comap (C : A →+* MvPolynomial (Fin M) A)).IsPrime := Ideal.comap_isPrime _ _
    exact d.hmax _ hq hπ _ hf
  have hs : Function.Surjective (ρ.comp (constantCoeff : MvPolynomial (Fin M) A →+* A)) := fun x =>
    ⟨C (θ x), by simp [d.hθ]⟩
  have hm := RingHom.ker_isMaximal_of_surjective _ hs
  exact (hm.eq_of_le (Ideal.IsPrime.ne_top ‹_›) hle).symm

end em

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
attribute [local instance] MvPolynomial.gradedAlgebra
variable {A κ : Type} [CommRing A] [Field κ] {M : ℕ}
variable {ρ : A →+* κ} {θ : κ →+* A} {tA : A} {t0 : κ} {η : Fin M → Aˣ} {V W : Matrix (Fin M) (Fin M) A}
  {K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)} {c : A}

variable (V K) in
abbrev DworkMorseChartRing (π : A) : Type := DworkMorseModelRing V K ⧸ Ideal.span {tY V K (qf M π)}
variable (V K) in
abbrev mB (π : A) : DworkMorseModelRing V K →+* DworkMorseChartRing V K π := Ideal.Quotient.mk _

theorem etale_phi (π : A) : Etale (specMapOfRingHom₂ (principalQuotientMap (tY V K) (qf M π))) :=
  etale_spec_quotient_map_of_etale _ (etale_y V K _ _) _

theorem chart_gen (d : Dat ρ θ tA t0 η V W K c) {Y : Scheme.{0}} {i : Y ⟶ Proj (HomogeneousGrading₂ A M)}
    (h : DworkFamily.DworkGeometryAllRanks.Hyp M (DworkFamily.DworkGeometryAllRanks.dwF M 1 tA) i) (ψ : HomogeneousLocalization.Away (HomogeneousGrading₂ A M) (X 0) →ₐ[A] MvPolynomial (Fin M) A)
    (hψ : Function.Bijective ψ) (hr : ∀ l, ψ (ProjSpace.ratio A M 0 l) = aP η l) :
    ∃ (e : Sp (DworkMorseChartRing V K (tA - θ t0)) ⟶ Y) (_ : Etale e),
      e ≫ i = specMapOfRingHom₂ (((mB V K (tA - θ t0)).comp (toMorseModelRing V K)).comp (ψ : _ →+* _)) ≫ ch A M 0 := by
  let ψ' : HomogeneousLocalization.Away (HomogeneousGrading₂ A M) (X 0) →+* DworkMorseModelRing V K := (toMorseModelRing V K).comp (ψ : _ →+* _)
  let g : Sp (DworkMorseModelRing V K) ⟶ Proj (HomogeneousGrading₂ A M) := specMapOfRingHom₂ ψ' ≫ ch A M 0
  have h0 := RingHom.Etale.of_bijective (R := HomogeneousLocalization.Away (HomogeneousGrading₂ A M) (X 0)) (S := MvPolynomial (Fin M) A)
    (f := (ψ : _ →+* _)) hψ
  have h1 : ψ'.Etale := RingHom.Etale.stableUnderComposition _ _ h0 (etale_z V K _ _)
  have hg : Etale g := by
    have : Etale (specMapOfRingHom₂ ψ') := HasRingHomProperty.Spec_iff.2 h1
    infer_instance
  have hc : IsHomogeneousCoords g (fun l => toMorseModelRing V K (aP η l)) := ⟨0, ψ', rfl, by simp [aP], fun l => by
    have e0 : toMorseModelRing V K (aP η 0) = 1 := by simp [aP]
    change ψ' _ * toMorseModelRing V K (aP η 0) = toMorseModelRing V K (aP η l)
    rw [e0, mul_one]
    exact congrArg (toMorseModelRing V K) (hr l)⟩
  have hπ : g ≫ ProjSpace.π A M = Spec.map (CommRingCat.ofHom ((toMorseModelRing V K).comp C)) := by
    rw [Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
    congr 1
    ext r
    exact congrArg (toMorseModelRing V K) (ψ.commutes r)
  have hv : IsUnit (toMorseModelRing V K (ProdOneAddX A M) * toMorseModelRing V K (C (((M + 1 : ℕ) : A) * ∏ k, (η k : A)))) := by
    have e1 : IsUnit (((M + 1 : ℕ) : A) * ∏ k, (η k : A)) := d.hN.mul (IsUnit.of_mul_eq_one _ d.hP)
    exact (isUnit_prodOneAddX_and_morseUnitPolynomial (V := V) (K := K)).1.mul (e1.map ((toMorseModelRing V K).comp C))
  obtain ⟨e, he⟩ := hyp_pull h ((toMorseModelRing V K).comp C) _ g hc hπ _ _ hv (s_rel d)
  refine ⟨e, MorphismProperty.of_isPullback he hg, he.w.symm.trans ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

def evB (d : Dat ρ θ tA t0 η V W K c) : DworkMorseChartRing V K (tA - θ t0) →+* κ :=
  Ideal.Quotient.lift _ (evE ρ d.hy) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have e : evE ρ d.hy (tY V K (qf M (tA - θ t0))) = 0 := by
      have e2 : tY V K (qf M (tA - θ t0)) = ∑ i, tS V K (yv i) ^ 2 - toMorseModelRing V K (C (tA - θ t0)) := by
        simp only [qf, map_sub, map_sum, map_pow, morseCoordMap_X, tY_C_eq_tZ_C]
      have e3 : ∀ i, evE ρ d.hy (tS V K (yv i) ^ 2) = 0 := fun i => by
        rw [map_pow, morseModelEval_inclusion, evp_yv_eq_zero]
        simp
      rw [e2, toZ_eq, map_sub, map_sum, morseModelEval_inclusion ρ d.hy, evp_zr_eq_constantCoeff ρ, Finset.sum_eq_zero (fun i _ => e3 i)]
      simp [d.ht, d.hθ]
    rw [map_mul, e, mul_zero]

theorem morseChartEval_surjective (d : Dat ρ θ tA t0 η V W K c) : Function.Surjective (evB d) := fun x =>
  ⟨mB V K _ (toMorseModelRing V K (C (θ x))), by
    change evE ρ d.hy (toMorseModelRing V K (C (θ x))) = x
    rw [toZ_eq, morseModelEval_inclusion, evp_zr_eq_constantCoeff]
    simp [d.hθ]⟩

def wP (d : Dat ρ θ tA t0 η V W K c) : Sp (DworkMorseChartRing V K (tA - θ t0)) :=
  ⟨RingHom.ker (evB d), RingHom.ker_isPrime _⟩

theorem uniq_y (d : Dat ρ θ tA t0 η V W K c) (u : Sp (DworkMorseChartRing V K (tA - θ t0)))
    (hy : ∀ i, mB V K (tA - θ t0) (tS V K (yv i)) ∈ u.asIdeal) : u = wP d := by
  have := u.isPrime
  let Q := u.asIdeal.comap (mB V K (tA - θ t0))
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have hs : tY V K (qf M (tA - θ t0)) ∈ Q := by
    change mB V K _ _ ∈ u.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact Ideal.zero_mem _
  have hQ := key d Q hs hy
  refine PrimeSpectrum.ext (Ideal.ext fun b => ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have e1 : (Ideal.Quotient.mk _ a) ∈ u.asIdeal ↔ a ∈ Q := Iff.rfl
  rw [e1, hQ]
  exact Iff.rfl

theorem mem_chartPoint_iff_constantCoeff (d : Dat ρ θ tA t0 η V W K c) (f : MvPolynomial (Fin M) A) :
    mB V K (tA - θ t0) (toMorseModelRing V K f) ∈ (wP d).asIdeal ↔ ρ (constantCoeff f) = 0 := by
  change evE ρ d.hy (toMorseModelRing V K f) = 0 ↔ _
  rw [toZ_eq, morseModelEval_inclusion, evp_zr_eq_constantCoeff]

theorem morseCoord_mem_chartPoint (d : Dat ρ θ tA t0 η V W K c) (i : Fin M) : mB V K (tA - θ t0) (tS V K (yv i)) ∈ (wP d).asIdeal := by
  change evE ρ d.hy (tS V K (yv i)) = 0
  rw [morseModelEval_inclusion, evp_yv_eq_zero]

theorem uniq_root (d : Dat ρ θ tA t0 η V W K c) (u : Sp (DworkMorseChartRing V K (tA - θ t0)))
    (h : ∀ k, mB V K (tA - θ t0) (toMorseModelRing V K ((1 + X k) ^ (M + 1) - 1)) ∈ u.asIdeal) : u = wP d := by
  have := u.isPrime
  let Q := u.asIdeal.comap (mB V K (tA - θ t0))
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  exact uniq_y d u fun i => y_of_z Q (z_of_root Q h) i

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
attribute [local instance] MvPolynomial.gradedAlgebra

section P
variable {R : Type} [CommRing R] {M : ℕ}

def DworkLogPartialDeriv (M : ℕ) (t : R) (k : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) R :=
  C ((M + 1 : ℕ) : R) * X k ^ (M + 1) - C (((M + 1 : ℕ) : R) * t) * ∏ l, X l

theorem pderiv_prod_X {n : ℕ} (a : Fin n) (s : Finset (Fin n)) :
    pderiv a (∏ k ∈ s, (X k : MvPolynomial (Fin n) R)) = if a ∈ s then ∏ k ∈ s.erase a, X k else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, pderiv_mul, ih]
    by_cases hab : a = b
    · subst hab
      simp [hb, Finset.erase_insert hb]
    · have e : pderiv a (X b : MvPolynomial (Fin n) R) = 0 := pderiv_X_of_ne (Ne.symm hab)
      rw [e, zero_mul, zero_add]
      by_cases has : a ∈ s
      · rw [if_pos has, if_pos (Finset.mem_insert_of_mem has), Finset.erase_insert_of_ne (Ne.symm hab),
          Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h))]
      · rw [if_neg has, if_neg (by simp [hab, has]), mul_zero]

theorem X_mul_pderiv_dworkForm (t : R) (k : Fin (M + 1)) : X k * pderiv k (DworkFamily.DworkGeometryAllRanks.dwF M 1 t) = DworkLogPartialDeriv M t k := by
  have e : ∀ j, pderiv k ((X j : MvPolynomial (Fin (M + 1)) R) ^ (M + 1)) =
      if j = k then C ((M + 1 : ℕ) : R) * X k ^ M else 0 := fun j => by
    rw [pderiv_pow]
    by_cases h : j = k
    · subst h
      simp
    · simp [h, pderiv_X]
  simp only [DworkFamily.DworkGeometryAllRanks.dwF, ite_self, C_1, one_mul, map_sub, map_sum, e, pderiv_C_mul, pderiv_prod_X]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_sub, DworkLogPartialDeriv]
  congr 1
  · ring
  · rw [mul_left_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]

theorem Pk_isHomogeneous (t : R) (k : Fin (M + 1)) : (DworkLogPartialDeriv M t k).IsHomogeneous (M + 1) := by
  refine IsHomogeneous.sub ((isHomogeneous_X_pow k (M + 1)).C_mul _) (IsHomogeneous.C_mul ?_ _)
  have := IsHomogeneous.prod Finset.univ (fun l : Fin (M + 1) => (X l : MvPolynomial (Fin (M + 1)) R)) (fun _ => 1)
    (fun l _ => isHomogeneous_X _ l)
  simpa using this

theorem eval_dworkLogPartialDeriv {S : Type} [CommRing S] (φ : R →+* S) (a : Fin (M + 1) → S) (t : R) (k : Fin (M + 1)) :
    eval₂Hom φ a (DworkLogPartialDeriv M t k) = φ ((M + 1 : ℕ) : R) * a k ^ (M + 1) - φ (((M + 1 : ℕ) : R) * t) * ∏ l, a l := by
  simp [DworkLogPartialDeriv]

theorem pow_sub_one_mem_of_dworkLogPartialDeriv {S : Type} [CommRing S] (φ : R →+* S) (a : Fin (M + 1) → S) (t : R) (ha : a 0 = 1) (I : Ideal S)
    (hN : IsUnit ((M + 1 : ℕ) : R)) (h : ∀ k, eval₂Hom φ a (DworkLogPartialDeriv M t k) ∈ I) (k : Fin (M + 1)) : a k ^ (M + 1) - 1 ∈ I := by
  have e := I.sub_mem (h k) (h 0)
  rw [eval_dworkLogPartialDeriv, eval_dworkLogPartialDeriv, ha, one_pow, mul_one, sub_sub_sub_cancel_right, ← mul_sub_one] at e
  exact (Ideal.unit_mul_mem_iff_mem _ (hN.map φ)).1 e
end P

section roots
open Polynomial in
theorem root_factor {k S : Type} [Field k] [IsAlgClosed k] [CommRing S] (τ : k →+* S) (I : Ideal S) (hI : I.IsPrime)
    (p : k[X]) (hp : p.Monic) (b : S) (h : p.eval₂ τ b ∈ I) : ∃ r, p.IsRoot r ∧ b - τ r ∈ I := by
  have hs := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  rw [hs, ← Polynomial.coe_eval₂RingHom, map_multiset_prod, hI.multiset_prod_mem_iff_exists_mem] at h
  obtain ⟨x, hx, hxI⟩ := h
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  refine ⟨r, (Polynomial.mem_roots'.1 hr).2, ?_⟩
  simpa using hxI
end roots

section pts
variable {R : Type} [CommRing R] {M : ℕ}

theorem not_all (y : Proj (HomogeneousGrading₂ R M)) : ∃ l, X l ∉ y.asHomogeneousIdeal := by
  obtain ⟨j, ζ, rfl⟩ := exists_mem_range_ch y
  obtain ⟨a, ha⟩ := co_of_range (ch R M j) j subset_rfl
  obtain ⟨l, hl⟩ := ha.unit
  refine ⟨l, fun hm => ?_⟩
  have he : ch R M j ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom (algebraMap R _)) := ProjSpace.awayι_comp_π ..
  have h1 := (DworkFamily.DworkPicardLefschetz.DworkSingularPoints.mem_iff ha he one_pos (isHomogeneous_X R l) ζ).1 hm
  rw [eval₂Hom_X'] at h1
  exact ζ.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 hl)

theorem in_chart (t : R) (hN : IsUnit ((M + 1 : ℕ) : R)) (y : Proj (HomogeneousGrading₂ R M)) (hy : ∀ k, DworkLogPartialDeriv M t k ∈ y.asHomogeneousIdeal) :
    X 0 ∉ y.asHomogeneousIdeal := by
  obtain ⟨l, hl⟩ := not_all y
  intro h0
  have hp : y.asHomogeneousIdeal.toIdeal.IsPrime := y.isPrime
  let I : Ideal (MvPolynomial (Fin (M + 1)) R) := y.asHomogeneousIdeal.toIdeal
  have h1 : (∏ l, X l : MvPolynomial (Fin (M + 1)) R) ∈ I := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun l : Fin (M + 1) => (X l : MvPolynomial (Fin (M + 1)) R)) (Finset.mem_univ 0)
    rw [hc]
    exact I.mul_mem_right _ h0
  have h2 : C ((M + 1 : ℕ) : R) * X l ^ (M + 1) ∈ I := by
    have := I.add_mem (hy l) (I.mul_mem_left (C (((M + 1 : ℕ) : R) * t)) h1)
    rwa [DworkLogPartialDeriv, sub_add_cancel] at this
  rw [Ideal.unit_mul_mem_iff_mem _ (hN.map C)] at h2
  exact hl (hp.mem_of_pow_mem _ h2)

open HomogeneousLocalization in
theorem exists_eta {A κ : Type} [CommRing A] [Field κ] [IsAlgClosed κ] (ρ : A →+* κ) (θ : κ →+* A) (hθ : ∀ x, ρ (θ x) = x)
    (hloc : ∀ a, ρ a ≠ 0 → IsUnit a) (tA : A) (hN : IsUnit ((M + 1 : ℕ) : A)) (y : Proj (HomogeneousGrading₂ A M))
    (hy : ∀ k, DworkLogPartialDeriv M tA k ∈ y.asHomogeneousIdeal) :
    ∃ (ξ : Sp (Away (HomogeneousGrading₂ A M) (X 0))) (ζ : Fin M → κ), ch A M 0 ξ = y ∧ (∀ k, ζ k ^ (M + 1) = 1) ∧
      (∀ k, ProjSpace.ratio A M 0 k.succ - algebraMap A _ (θ (ζ k)) ∈ ξ.asIdeal) ∧ ρ tA * ∏ k, ζ k = 1 ∧
      algebraMap A _ (tA - θ (ρ tA)) ∈ ξ.asIdeal := by
  have h0 := in_chart tA hN y hy
  have hr : y ∈ (ch A M 0).opensRange := by
    rw [Proj.opensRange_awayι]
    exact (Proj.mem_basicOpen _ _ _).2 h0
  obtain ⟨ξ, rfl⟩ := hr
  have hc : IsHomogeneousCoords (B := .of (Away (HomogeneousGrading₂ A M) (X 0))) (ch A M 0) (ProjSpace.ratio A M 0) :=
    ⟨0, RingHom.id _, by simp, by simp [ProjSpace.ratio_self], by simp [ProjSpace.ratio_self]⟩
  have he : ch A M 0 ≫ ProjSpace.π A M = Spec.map (CommRingCat.ofHom (algebraMap A _)) := ProjSpace.awayι_comp_π ..
  have hI : ∀ k, eval₂Hom (algebraMap A (Away (HomogeneousGrading₂ A M) (X 0))) (ProjSpace.ratio A M 0) (DworkLogPartialDeriv M tA k) ∈ ξ.asIdeal := fun k =>
    (DworkFamily.DworkPicardLefschetz.DworkSingularPoints.mem_iff hc he (Nat.succ_pos M) (Pk_isHomogeneous tA k) ξ).1 (hy k)
  have r1 := pow_sub_one_mem_of_dworkLogPartialDeriv (algebraMap A (Away (HomogeneousGrading₂ A M) (X 0))) (ProjSpace.ratio A M 0) tA (ProjSpace.ratio_self ..) ξ.asIdeal hN hI
  let τ : κ →+* Away (HomogeneousGrading₂ A M) (X 0) := (algebraMap A _).comp θ
  have hf : ∀ k : Fin M, ∃ r : κ, r ^ (M + 1) = 1 ∧ ProjSpace.ratio A M 0 k.succ - τ r ∈ ξ.asIdeal := fun k => by
    obtain ⟨r, h1, h2⟩ := root_factor τ ξ.asIdeal ξ.isPrime (Polynomial.X ^ (M + 1) - Polynomial.C 1)
      (Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero M)) (ProjSpace.ratio A M 0 k.succ) (by simpa using r1 k.succ)
    exact ⟨r, by simpa [Polynomial.IsRoot, sub_eq_zero] using h1, h2⟩
  choose ζ hζ hζ2 using hf
  let I := ξ.asIdeal
  have hm : ∀ k, Ideal.Quotient.mk I (ProjSpace.ratio A M 0 k.succ) = Ideal.Quotient.mk I (τ (ζ k)) := fun k =>
    Ideal.Quotient.eq.2 (hζ2 k)
  let φ := algebraMap A (Away (HomogeneousGrading₂ A M) (X 0))
  let c : A := 1 - tA * θ (∏ k, ζ k)
  have e0 := Ideal.Quotient.eq_zero_iff_mem.2 (hI 0)
  rw [eval_dworkLogPartialDeriv, ProjSpace.ratio_self, one_pow, mul_one, Fin.prod_univ_succ, ProjSpace.ratio_self, one_mul, map_sub, map_mul, map_prod] at e0
  have e1 : φ (((M + 1 : ℕ) : A) * c) ∈ I := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [← e0]
    simp only [c, mul_sub, mul_one, map_sub, map_mul, map_prod, ← mul_assoc]
    have hp : ∏ x : Fin M, Ideal.Quotient.mk I (φ (θ (ζ x))) = ∏ x : Fin M, Ideal.Quotient.mk I (ProjSpace.ratio A M 0 x.succ) :=
      Finset.prod_congr rfl fun k _ => (hm k).symm
    rw [hp]
  have e3 : φ c ∈ I := by
    rw [map_mul] at e1
    exact (Ideal.unit_mul_mem_iff_mem _ (hN.map φ)).1 e1
  have hcu : ¬ IsUnit c := fun h => ξ.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ e3 (h.map φ))
  have hρ : ρ c = 0 := by
    by_contra h
    exact hcu (hloc c h)
  have h1 : ρ tA * ∏ k, ζ k = 1 := by
    simp only [c, map_sub, map_one, map_mul, hθ] at hρ
    exact (sub_eq_zero.1 hρ).symm
  have h3 : θ (ρ tA) * θ (∏ k, ζ k) = 1 := by rw [← map_mul, h1, map_one]
  refine ⟨ξ, ζ, rfl, hζ, hζ2, h1, ?_⟩
  have e : tA - θ (ρ tA) = (- θ (ρ tA)) * c := by
    simp only [c]
    linear_combination (- tA) * h3
  rw [e, map_mul]
  exact I.mul_mem_left _ e3
end pts

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
attribute [local instance] MvPolynomial.gradedAlgebra

theorem notMem_puncturedQuadric_iff (O : Type) [CommRing O] (m : ℕ) (π : O) (v : Sp (affineQuadricFamilyRing O m π)) :
    v ∉ puncturedQuadricFamily O m π ↔ ∀ i, Ideal.Quotient.mk _ (X i) ∈ v.asIdeal := by
  simp only [puncturedQuadricFamily, TopologicalSpace.Opens.mem_iSup, not_exists]
  refine forall_congr' fun i => ?_
  rw [basicOpen_eq_of_affine]
  exact not_not

variable {A κ : Type} [CommRing A] [Field κ] {M : ℕ}
variable {ρ : A →+* κ} {θ : κ →+* A} {tA : A} {t0 : κ} {η : Fin M → Aˣ} {V W : Matrix (Fin M) (Fin M) A}
  {K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)} {c : A}

theorem nodeCoord_pow (d : Dat ρ θ tA t0 η V W K c) (k : Fin M) : (aP η k.succ) ^ (M + 1) = (1 + X k) ^ (M + 1) := by
  simp only [aP, Fin.cons_succ, mul_pow, ← C_pow, d.hη, C_1, one_mul]

open HomogeneousLocalization in
theorem over_xi (d : Dat ρ θ tA t0 η V W K c) (ψ : Away (HomogeneousGrading₂ A M) (X 0) →ₐ[A] MvPolynomial (Fin M) A)
    (hψ : Function.Bijective ψ) (hr : ∀ l, ψ (ProjSpace.ratio A M 0 l) = aP η l) (ξ : Sp (Away (HomogeneousGrading₂ A M) (X 0)))
    (h1 : ∀ k, ProjSpace.ratio A M 0 k.succ - algebraMap A _ (η k : A) ∈ ξ.asIdeal)
    (h2 : algebraMap A _ (tA - θ t0) ∈ ξ.asIdeal) (ψ' : Away (HomogeneousGrading₂ A M) (X 0) →+* DworkMorseChartRing V K (tA - θ t0))
    (hb : ∀ b, ψ' b = mB V K (tA - θ t0) (toMorseModelRing V K (ψ b))) : specMapOfRingHom₂ ψ' (wP d) = ξ := by
  have := ξ.isPrime
  let E : Away (HomogeneousGrading₂ A M) (X 0) ≃+* MvPolynomial (Fin M) A := RingEquiv.ofBijective ψ hψ
  have hE : ∀ b, E b = ψ b := fun _ => rfl
  let Q := ξ.asIdeal.comap (E.symm : MvPolynomial (Fin M) A →+* _)
  have hq : Q.IsPrime := Ideal.comap_isPrime _ _
  have hz : ∀ k, X k ∈ Q := fun k => by
    have e : E.symm (X k) = algebraMap A _ ((η k)⁻¹ : Aˣ).1 * (ProjSpace.ratio A M 0 k.succ - algebraMap A _ (η k : A)) := by
      rw [E.symm_apply_eq, hE, map_mul, map_sub, hr, AlgHom.commutes, AlgHom.commutes]
      simp only [aP, Fin.cons_succ, algebraMap_eq]
      rw [mul_add, mul_one, add_sub_cancel_left, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]
    change E.symm (X k) ∈ ξ.asIdeal
    rw [e]
    exact ξ.asIdeal.mul_mem_left _ (h1 k)
  have hπ : C (tA - θ t0) ∈ Q := by
    have e : E.symm (C (tA - θ t0)) = algebraMap A _ (tA - θ t0) := by
      rw [E.symm_apply_eq, hE, AlgHom.commutes]
      rfl
    change E.symm _ ∈ ξ.asIdeal
    rw [e]
    exact h2
  have hQ := prime_eq_ker_constantCoeff d Q hz hπ
  refine PrimeSpectrum.ext (Ideal.ext fun b => ?_)
  change ψ' b ∈ (wP d).asIdeal ↔ _
  rw [hb, mem_chartPoint_iff_constantCoeff]
  have e1 : b ∈ ξ.asIdeal ↔ ψ b ∈ Q := by
    change _ ↔ E.symm (E b) ∈ ξ.asIdeal
    rw [E.symm_apply_apply]
  rw [e1, hQ]
  exact Iff.rfl

open HomogeneousLocalization in
theorem co_of {B : Type} [CommRing B] (ψ' : Away (HomogeneousGrading₂ A M) (X 0) →+* B) (a : Fin (M + 1) → B) (ha : a 0 = 1)
    (hl : ∀ l, ψ' (ProjSpace.ratio A M 0 l) = a l) : IsHomogeneousCoords (B := .of B) (specMapOfRingHom₂ ψ' ≫ ch A M 0) a :=
  ⟨0, ψ', rfl, by rw [ha]; exact isUnit_one, fun l => by rw [ha, mul_one]; exact hl l⟩

open HomogeneousLocalization in
theorem pi_of {B : Type} [CommRing B] (ψ' : Away (HomogeneousGrading₂ A M) (X 0) →+* B) :
    (specMapOfRingHom₂ ψ' ≫ ch A M 0) ≫ ProjSpace.π A M = Spec.map (CommRingCat.ofHom (ψ'.comp (algebraMap A _))) := by
  rw [Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
  rfl

open HomogeneousLocalization in
theorem root_gen {B : Type} [CommRing B] (ψ' : Away (HomogeneousGrading₂ A M) (X 0) →+* B) (Ψ : MvPolynomial (Fin M) A →+* B)
    (hΨ : ∀ l, ψ' (ProjSpace.ratio A M 0 l) = Ψ (aP η l)) (hη : ∀ k, (η k : A) ^ (M + 1) = 1)
    (hN : IsUnit ((M + 1 : ℕ) : A)) (z : Sp B)
    (hz : ∀ k, DworkLogPartialDeriv M tA k ∈ ((specMapOfRingHom₂ ψ' ≫ ch A M 0) z).asHomogeneousIdeal) (k : Fin M) :
    Ψ ((1 + X k) ^ (M + 1) - 1) ∈ z.asIdeal := by
  have a0 : Ψ (aP η 0) = 1 := by simp [aP]
  have hco := co_of ψ' (fun l => Ψ (aP η l)) a0 hΨ
  have hpi := pi_of ψ'
  have hI : ∀ k', eval₂Hom (ψ'.comp (algebraMap A _)) (fun l => Ψ (aP η l)) (DworkLogPartialDeriv M tA k') ∈ z.asIdeal :=
    fun k' => (DworkFamily.DworkPicardLefschetz.DworkSingularPoints.mem_iff hco hpi (Nat.succ_pos _) (Pk_isHomogeneous tA k') z).1 (hz k')
  have h3 := pow_sub_one_mem_of_dworkLogPartialDeriv _ (fun l => Ψ (aP η l)) tA a0 z.asIdeal hN hI k.succ
  have e1 : (aP η k.succ) ^ (M + 1) = (1 + X k) ^ (M + 1) := by
    simp only [aP, Fin.cons_succ, mul_pow, ← C_pow, hη, C_1, one_mul]
  have e : Ψ ((1 + X k) ^ (M + 1) - 1) = (Ψ (aP η k.succ)) ^ (M + 1) - 1 := by
    rw [map_sub, map_one, ← map_pow, e1]
  rw [e]
  exact h3

open HomogeneousLocalization in
theorem chart_root (d : Dat ρ θ tA t0 η V W K c) (ψ : Away (HomogeneousGrading₂ A M) (X 0) →ₐ[A] MvPolynomial (Fin M) A)
    (hr : ∀ l, ψ (ProjSpace.ratio A M 0 l) = aP η l) (ψ' : Away (HomogeneousGrading₂ A M) (X 0) →+* DworkMorseChartRing V K (tA - θ t0))
    (hb : ∀ b, ψ' b = mB V K (tA - θ t0) (toMorseModelRing V K (ψ b))) (u : Sp (DworkMorseChartRing V K (tA - θ t0)))
    (hu : ∀ k, DworkLogPartialDeriv M tA k ∈ ((specMapOfRingHom₂ ψ' ≫ ch A M 0) u).asHomogeneousIdeal) : u = wP d := by
  refine uniq_root d u fun k => ?_
  have h0 := @root_gen A _ M tA η (DworkMorseChartRing V K (tA - θ t0)) _ ψ' ((mB V K (tA - θ t0)).comp (toMorseModelRing V K))
    (fun l => by rw [hb, hr, RingHom.comp_apply]) d.hη d.hN u
  have h := h0 hu k
  rwa [RingHom.comp_apply] at h

theorem morse_core {m : ℕ} {η : Fin (2 * m) → Aˣ} {V W : Matrix (Fin (2 * m)) (Fin (2 * m)) A}
    {K : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial (Fin (2 * m)) A)} (d : Dat ρ θ tA t0 η V W K c)
    {Y : Scheme.{0}} {i : Y ⟶ Proj (HomogeneousGrading₂ A (2 * m))} (h : DworkFamily.DworkGeometryAllRanks.Hyp (2 * m) (DworkFamily.DworkGeometryAllRanks.dwF (2 * m) 1 tA) i)
    (hi : Function.Injective i) (S : Set Y) (x : Y) (hxS : x ∈ S)
    (hS : ∀ y ∈ S, ∀ k, DworkLogPartialDeriv (2 * m) tA k ∈ (i y).asHomogeneousIdeal)
    (ξ : Sp (HomogeneousLocalization.Away (HomogeneousGrading₂ A (2 * m)) (X 0))) (hξ : ch A (2 * m) 0 ξ = i x)
    (h1 : ∀ k, ProjSpace.ratio A (2 * m) 0 k.succ - algebraMap A _ (η k : A) ∈ ξ.asIdeal)
    (h2 : algebraMap A _ (tA - θ t0) ∈ ξ.asIdeal) :
    ∃ (e : Sp (DworkMorseChartRing V K (tA - θ t0)) ⟶ Y) (_ : Etale e)
      (ψ : HomogeneousLocalization.Away (HomogeneousGrading₂ A (2 * m)) (X 0) →ₐ[A] MvPolynomial (Fin (2 * m)) A)
      (ψ' : HomogeneousLocalization.Away (HomogeneousGrading₂ A (2 * m)) (X 0) →+* DworkMorseChartRing V K (tA - θ t0)),
      (∀ l, ψ (ProjSpace.ratio A (2 * m) 0 l) = aP η l) ∧ (∀ b, ψ' b = mB V K (tA - θ t0) (toMorseModelRing V K (ψ b))) ∧
      e ≫ i = specMapOfRingHom₂ ψ' ≫ ch A (2 * m) 0 ∧
      e.base ⁻¹' S = {wP d} ∧ e.base (wP d) = x ∧
      (specMapOfRingHom₂ (principalQuotientMap (tY V K) (qf (2 * m) (tA - θ t0)))).base ⁻¹'
        (puncturedQuadricFamily A m (tA - θ t0) : Set (Sp (affineQuadricFamilyRing A m (tA - θ t0))))ᶜ = {wP d} := by
  obtain ⟨ψ, hψ, hr⟩ := chart_z η
  obtain ⟨e, he, hei⟩ := chart_gen d h ψ hψ hr
  generalize hψ' : ((mB V K (tA - θ t0)).comp (toMorseModelRing V K)).comp
    (ψ : HomogeneousLocalization.Away (HomogeneousGrading₂ A (2 * m)) (X 0) →+* MvPolynomial (Fin (2 * m)) A) = ψ' at hei
  have hb : ∀ b, ψ' b = mB V K (tA - θ t0) (toMorseModelRing V K (ψ b)) := fun b => by
    rw [← hψ', RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe]
  have hpt : ∀ u, i (e u) = ch A (2 * m) 0 (specMapOfRingHom₂ ψ' u) := fun u => by
    rw [← Scheme.Hom.comp_apply, hei, Scheme.Hom.comp_apply]
  have hw : e.base (wP d) = x := by
    apply hi
    rw [hpt, over_xi d ψ hψ hr ξ h1 h2 ψ' hb, hξ]
  refine ⟨e, he, ψ, ψ', hr, hb, hei, ?_, hw, ?_⟩
  · ext u
    refine ⟨fun hu => chart_root d ψ hr ψ' hb u fun k => ?_, fun hu => ?_⟩
    · rw [Scheme.Hom.comp_apply, ← hpt]
      exact hS _ hu k
    · rw [Set.mem_singleton_iff.1 hu]
      change e.base (wP d) ∈ S
      rw [hw]
      exact hxS
  · ext u
    have e0 : ∀ j : Fin (2 * m), mB V K (tA - θ t0) (tY V K (X j)) =
        principalQuotientMap (tY V K) (qf (2 * m) (tA - θ t0)) (Ideal.Quotient.mk _ (X j)) := fun j => rfl
    constructor
    · intro hu
      refine uniq_y d u fun j => ?_
      have h3 := (notMem_puncturedQuadric_iff A m (tA - θ t0) _).1 hu j
      rw [← morseCoordMap_X, e0]
      exact h3
    · intro hu
      rw [Set.mem_singleton_iff.1 hu]
      refine (notMem_puncturedQuadric_iff A m (tA - θ t0) _).2 fun j => ?_
      change principalQuotientMap (tY V K) (qf (2 * m) (tA - θ t0)) (Ideal.Quotient.mk _ (X j)) ∈ (wP d).asIdeal
      rw [← e0, morseCoordMap_X]
      exact morseCoord_mem_chartPoint d j

theorem morse_gen {m : ℕ} {η : Fin (2 * m) → Aˣ} {V W : Matrix (Fin (2 * m)) (Fin (2 * m)) A}
    {K : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial (Fin (2 * m)) A)} (d : Dat ρ θ tA t0 η V W K c)
    {Y : Scheme.{0}} {i : Y ⟶ Proj (HomogeneousGrading₂ A (2 * m))} (h : DworkFamily.DworkGeometryAllRanks.Hyp (2 * m) (DworkFamily.DworkGeometryAllRanks.dwF (2 * m) 1 tA) i)
    (hi : Function.Injective i) (S : Set Y) (x : Y) (hxS : x ∈ S)
    (hS : ∀ y ∈ S, ∀ k, DworkLogPartialDeriv (2 * m) tA k ∈ (i y).asHomogeneousIdeal)
    (ξ : Sp (HomogeneousLocalization.Away (HomogeneousGrading₂ A (2 * m)) (X 0))) (hξ : ch A (2 * m) 0 ξ = i x)
    (h1 : ∀ k, ProjSpace.ratio A (2 * m) 0 k.succ - algebraMap A _ (η k : A) ∈ ξ.asIdeal)
    (h2 : algebraMap A _ (tA - θ t0) ∈ ξ.asIdeal) :
    ∃ (W' : SmallScheme₂) (_ : IsQuasiCompactSeparated W') (e : W' ⟶ Y) (_ : Etale e) (w : W') (φ : W' ⟶ Sp (affineQuadricFamilyRing A m (tA - θ t0))) (_ : Etale φ),
      e.base ⁻¹' S = {w} ∧ e.base w = x ∧ φ.base ⁻¹' (puncturedQuadricFamily A m (tA - θ t0) : Set (Sp (affineQuadricFamilyRing A m (tA - θ t0))))ᶜ = {w} := by
  obtain ⟨e, he, -, -, -, -, -, a1, a2, a3⟩ := morse_core d h hi S x hxS hS ξ hξ h1 h2
  exact ⟨Sp (DworkMorseChartRing V K (tA - θ t0)), ⟨inferInstance, inferInstance⟩, e, he, wP d, specMapOfRingHom₂ (principalQuotientMap (tY V K) (qf (2 * m) (tA - θ t0))),
    etale_phi _, a1, a2, a3⟩

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre MorseModel
attribute [local instance] MvPolynomial.gradedAlgebra

namespace MorseModel
section map
open Matrix
variable {k A : Type} [Field k] [CommRing A] {M : ℕ} (θ : k →+* A)

theorem map_linearForm (V : Matrix (Fin M) (Fin M) k) (j : Fin M) : MvPolynomial.map θ (lf V j) = lf (V.map θ) j := by
  simp [lf, mulVec, dotProduct, xv, map_sum]

theorem map_Hf : MvPolynomial.map θ (Hf k M) = Hf A M := by
  simp [Hf]

theorem map_data (V : Matrix (Fin M) (Fin M) k) (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) k)) (c : k)
    (h : lf V ⬝ᵥ (K *ᵥ lf V) = C c * Hf k M) :
    lf (V.map θ) ⬝ᵥ ((K.map (MvPolynomial.map θ)) *ᵥ lf (V.map θ)) = C (θ c) * Hf A M := by
  have e1 : (⇑(MvPolynomial.map θ) ∘ lf V) = lf (V.map θ) := funext fun j => map_linearForm θ V j
  have e2 := congrArg (MvPolynomial.map θ) h
  rw [RingHom.map_dotProduct, map_mul, map_C, map_Hf, e1] at e2
  have e3 : (⇑(MvPolynomial.map θ) ∘ (K *ᵥ lf V)) = (K.map (MvPolynomial.map θ)) *ᵥ lf (V.map θ) := by
    rw [← e1]
    exact funext fun i => RingHom.map_mulVec (MvPolynomial.map θ) K (lf V) i
  rw [e3] at e2
  exact e2
end map
end MorseModel

section main
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0)

theorem param_sub_const_ne_zero : tO p - thO p t0 ≠ 0 := fun e => by
  have h := congrArg Subtype.val e
  have h2 : DworkFamily.tt - DworkFamily.kc t0 = 0 := h
  have h3 : (Polynomial.X : Polynomial Qb) = Polynomial.C t0 :=
    PlaceValuationTraitAnyRank.alg_inj (K := Qb) (sub_eq_zero.1 h2)
  have := congrArg Polynomial.natDegree h3
  simp at this

theorem mem_prime_of_residue_eq_zero (Q : Ideal p.O) (hQ : Q.IsPrime) (h : tO p - thO p t0 ∈ Q) (a : p.O) (ha : piO p a = 0) : a ∈ Q := by
  rcases Trait.two (O := p.O) (K := DworkFamily.Kb) Q hQ with rfl | rfl
  · exact absurd ((Submodule.mem_bot _).1 h) (param_sub_const_ne_zero p)
  · refine (IsLocalRing.mem_maximalIdeal a).2 fun hu => ?_
    exact (hu.map (piO p)).ne_zero ha

end main

theorem logPartialDeriv_mem_of_singular {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M) : ∀ y ∈ SgS p hM, ∀ k,
    DworkLogPartialDeriv M (tO p) k ∈ ((iO p hM) y).asHomogeneousIdeal := fun y hy k => by
  rw [← X_mul_pderiv_dworkForm]
  exact Ideal.mul_mem_left _ _ (hy k)

theorem exists_morseChart_data_at_singularPoint {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {m : ℕ} (hM : 1 ≤ 2 * m) (ht : t0 ^ (2 * m + 1) = 1) (x : xO p hM) (hx : x ∈ SgS p hM) :
    ∃ (ζ : Fin (2 * m) → Qb) (η : Fin (2 * m) → p.Oˣ) (V0 W0 : Matrix (Fin (2 * m)) (Fin (2 * m)) Qb)
      (K0 : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial (Fin (2 * m)) Qb)) (c0 : Qb)
      (ξ : Sp (HomogeneousLocalization.Away (HomogeneousGrading₂ p.O (2 * m)) (X 0))),
      (∀ k, (η k : p.O) = thO p (ζ k)) ∧
      Dat (piO p) (thO p) (tO p) t0 η (V0.map (thO p)) (W0.map (thO p)) (K0.map (MvPolynomial.map (thO p))) (thO p c0) ∧
      ch p.O (2 * m) 0 ξ = (iO p hM) x ∧
      (∀ k, ProjSpace.ratio p.O (2 * m) 0 k.succ - algebraMap p.O _ (η k : p.O) ∈ ξ.asIdeal) ∧
      algebraMap p.O _ (tO p - thO p t0) ∈ ξ.asIdeal := by
  have hN : IsUnit ((2 * m + 1 : ℕ) : p.O) := nat_unit p _ (Nat.succ_ne_zero _)
  have h2 : IsUnit (2 : p.O) := by
    have := nat_unit p 2 two_ne_zero
    simpa using this
  obtain ⟨ξ, ζ, hξ, hζ, hζ2, hP, hπ⟩ := exists_eta (piO p) (thO p) (residueMap_constant p) (fun a ha => unit_of p a ha) (tO p) hN
    ((iO p hM) x) (logPartialDeriv_mem_of_singular p hM x hx)
  rw [residueMap_parameter] at hP hπ
  have h0 : t0 ≠ 0 := fun h => by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at ht
    exact zero_ne_one ht
  obtain ⟨V0, W0, K0, hWV, -, hK, hQ⟩ := exists_K (k := Qb) hM t0 h0
  have hz : ∀ k, ζ k ≠ 0 := fun k h => by
    have := hζ k
    rw [h, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  let η : Fin (2 * m) → p.Oˣ := fun k => Units.map (thO p : Qb →* p.O) (Units.mk0 (ζ k) (hz k))
  have hη : ∀ k, (η k : p.O) = thO p (ζ k) := fun _ => rfl
  have d : Dat (piO p) (thO p) (tO p) t0 η (V0.map (thO p)) (W0.map (thO p)) (K0.map (MvPolynomial.map (thO p)))
      (thO p (t0 / ((2 * m + 1 : ℕ) : Qb))) := {
    hθ := residueMap_constant p
    ht := residueMap_parameter p
    hη := fun k => by rw [hη, ← map_pow, hζ, map_one]
    hP := by simp only [hη]; rw [← map_prod, ← map_mul, mul_comm, hP, map_one]
    hN := hN
    h2 := h2
    hWV := by
      rw [← Matrix.map_mul, hWV]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    hK := fun i j => by
      simp only [Matrix.map_apply, constantCoeff_map, hK]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    hQ := map_data (thO p) V0 K0 _ hQ
    hc := by
      simp only [hη]
      rw [← map_prod, ← map_natCast (thO p), ← map_mul, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), hP, map_one]
    hmax := mem_prime_of_residue_eq_zero p }
  exact ⟨ζ, η, V0, W0, K0, _, ξ, hη, d, hξ, hζ2, hπ⟩

theorem dworkMorseCharts_holds : DworkMorseCharts := by
  intro t0 p M hM hev ht x hx
  generalize hmm : M / 2 = m
  have hMm : M = 2 * m := by
    obtain ⟨r, hr⟩ := hev
    omega
  subst hMm
  obtain ⟨ζ, η, V0, W0, K0, c0, ξ, hη, d, hξ, h1, h2⟩ := exists_morseChart_data_at_singularPoint p hM ht x hx
  have hO' := hO p hM
  have hc := hO'.1
  exact morse_gen d hO' (Scheme.Hom.isClosedEmbedding _).injective (SgS p hM) x hx (logPartialDeriv_mem_of_singular p hM) ξ hξ h1 h2

end DworkFamily.DworkPicardLefschetz

end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MorseModel
attribute [local instance] MvPolynomial.gradedAlgebra

section
open Matrix
variable {A : Type} [CommRing A] {M : ℕ} (Θ : A →+* A) {V : Matrix (Fin M) (Fin M) A}
  {K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)}

structure FixesModelCoefficients (Θ : A →+* A) (V : Matrix (Fin M) (Fin M) A) (K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)) : Prop where
  hV : V.map Θ = V
  hK : K.map (MvPolynomial.map Θ) = K

theorem map_linearForm_commRing {k : Type} [CommRing k] (θ : k →+* A) (V : Matrix (Fin M) (Fin M) k) (j : Fin M) :
    MvPolynomial.map θ (lf V j) = lf (V.map θ) j := by
  simp [lf, mulVec, dotProduct, xv, map_sum]

theorem map_Dp : MvPolynomial.map Θ (ProdOneAddX A M) = ProdOneAddX A M := by
  simp [ProdOneAddX]
theorem map_morseUnitPolynomial : MvPolynomial.map Θ (qp A M) = qp A M := by
  simp [qp]

variable {Θ}

theorem map_morseEquation (h : FixesModelCoefficients Θ V K) (s : Sg M) : MvPolynomial.map Θ (gq V K (ProdOneAddX A M) s) = gq V K (ProdOneAddX A M) s := by
  have hz : ∀ f : MvPolynomial (Fin M) A, MvPolynomial.map Θ (zr f : MvPolynomial (MorseVariables M) A) = zr (MvPolynomial.map Θ f) :=
    fun f => map_rename _ _ _
  have hl : ∀ j, MvPolynomial.map Θ (lf V j) = lf V j := fun j => by rw [map_linearForm_commRing, h.hV]
  have hk : ∀ i j, MvPolynomial.map Θ (K i j) = K i j := fun i j => congrFun (congrFun h.hK i) j
  rcases s with i | ⟨i, j⟩
  · simp only [gq, map_sub, map_sum, map_mul, map_X, hz, hl]
  · simp only [gq, map_sub, map_add, map_sum, map_mul, map_X, hz, hk, map_Dp]

theorem map_morseJacobian (h : FixesModelCoefficients Θ V K) (e : Sg M ⊕ Fin M ≃ MorseVariables M) :
    (MvPolynomial.map Θ).mapMatrix (jm e (gq V K (ProdOneAddX A M))) = jm e (gq V K (ProdOneAddX A M)) := by
  ext1 i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jm, Matrix.of_apply]
  rw [← pderiv_map, map_morseEquation h]

theorem map_Lm : (MvPolynomial.map Θ).mapMatrix (MorseUnknownMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (MorseVariables M) A)) = MorseUnknownMatrix := by
  ext1 i j
  simp [MorseUnknownMatrix]

theorem map_morseDenominator (h : FixesModelCoefficients Θ V K) : MvPolynomial.map Θ (dq V K (ProdOneAddX A M) (qp A M)) = dq V K (ProdOneAddX A M) (qp A M) := by
  have hz : ∀ f : MvPolynomial (Fin M) A, MvPolynomial.map Θ (zr f : MvPolynomial (MorseVariables M) A) = zr (MvPolynomial.map Θ f) :=
    fun f => map_rename _ _ _
  simp only [dq, map_mul, RingHom.map_det, map_morseJacobian h, map_add, map_one, map_Lm, hz, map_Dp, map_morseUnitPolynomial]

theorem map_morseRelations (h : FixesModelCoefficients Θ V K) (s : Sg M ⊕ Unit) :
    MvPolynomial.map Θ (eqs (gq V K (ProdOneAddX A M)) (dq V K (ProdOneAddX A M) (qp A M)) s) =
      eqs (gq V K (ProdOneAddX A M)) (dq V K (ProdOneAddX A M) (qp A M)) s := by
  rcases s with s | u
  · simp only [eqs, Sum.elim_inl, map_rename, map_morseEquation h]
  · simp only [eqs, Sum.elim_inr, map_sub, map_mul, map_X, map_rename, map_morseDenominator h, map_one]

def morseModelCoeffMap (h : FixesModelCoefficients Θ V K) : DworkMorseModelRing V K →+* DworkMorseModelRing V K :=
  Ideal.quotientMap _ (MvPolynomial.map Θ) ((Ideal.span_le).2 (by
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_morseRelations h]
    exact Ideal.subset_span ⟨s, rfl⟩))

theorem morseModelCoeffMap_mk (h : FixesModelCoefficients Θ V K) (p : MvPolynomial (MorseVariables M ⊕ Unit) A) :
    morseModelCoeffMap h (mkE V K (ProdOneAddX A M) (qp A M) p) = mkE V K (ProdOneAddX A M) (qp A M) (MvPolynomial.map Θ p) :=
  Ideal.quotientMap_mk
theorem morseModelCoeffMap_nodeCoordMap (h : FixesModelCoefficients Θ V K) (f : MvPolynomial (Fin M) A) : morseModelCoeffMap h (toMorseModelRing V K f) = toMorseModelRing V K (MvPolynomial.map Θ f) := by
  simp only [toZ, RingHom.comp_apply]
  rw [morseModelCoeffMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_rename]
theorem morseModelCoeffMap_morseCoordMap (h : FixesModelCoefficients Θ V K) (f : MvPolynomial (Fin M) A) : morseModelCoeffMap h (tY V K f) = tY V K (MvPolynomial.map Θ f) := by
  simp only [toY, RingHom.comp_apply]
  rw [morseModelCoeffMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_rename]

theorem map_quadricEquation {π : A} (hπ : Θ π = π) : MvPolynomial.map Θ (qf M π) = qf M π := by
  simp [qf, hπ]

def morseChartCoeffMap (h : FixesModelCoefficients Θ V K) (π : A) (hπ : Θ π = π) : DworkMorseChartRing V K π →+* DworkMorseChartRing V K π :=
  Ideal.quotientMap _ (morseModelCoeffMap h) ((Ideal.span_le).2 (by
    rintro _ rfl
    rw [SetLike.mem_coe, Ideal.mem_comap, morseModelCoeffMap_morseCoordMap, map_quadricEquation hπ]
    exact Ideal.subset_span rfl))

theorem morseChartCoeffMap_mk (h : FixesModelCoefficients Θ V K) (π : A) (hπ : Θ π = π) (x : DworkMorseModelRing V K) : morseChartCoeffMap h π hπ (mB V K π x) = mB V K π (morseModelCoeffMap h x) :=
  Ideal.quotientMap_mk
end

end DworkFamily.DworkPicardLefschetz.MorseModel
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice MorseModel
attribute [local instance] MvPolynomial.gradedAlgebra

namespace MorseModel

open HomogeneousLocalization in
theorem compat {A B : Type} [CommRing A] [CommRing B] {M : ℕ} {Y : Scheme.{0}} {i : Y ⟶ Proj (HomogeneousGrading₂ A M)} [Mono i]
    (Θ : A →+* A) (α : Y ⟶ Y) (hα : ActsByPermSubstitution i i Θ (DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.up (M := M) (1 : A)) 1 α) (e : Sp B ⟶ Y)
    (ψ' : Away (HomogeneousGrading₂ A M) (X 0) →+* B) (hei : e ≫ i = specMapOfRingHom₂ ψ' ≫ ch A M 0) (τ : B →+* B)
    (ha : ∀ l, τ (ψ' (ProjSpace.ratio A M 0 l)) = ψ' (ProjSpace.ratio A M 0 l))
    (hτ : ∀ r, τ (ψ' (algebraMap A _ r)) = ψ' (algebraMap A _ (Θ r))) : specMapOfRingHom₂ τ ≫ e = e ≫ α := by
  let a : Fin (M + 1) → B := fun l => ψ' (ProjSpace.ratio A M 0 l)
  have a0 : a 0 = 1 := by simp [a, ProjSpace.ratio_self]
  have hco : IsHomogeneousCoords (e ≫ i) a := by
    rw [hei]
    exact co_of ψ' a a0 fun _ => rfl
  have hpi : (e ≫ i) ≫ ProjSpace.π A M = Spec.map (CommRingCat.ofHom (ψ'.comp (algebraMap A _))) := by
    rw [hei]
    exact pi_of ψ'
  have h1 := hα.2 (.of B) e a (CommRingCat.ofHom (ψ'.comp (algebraMap A _))) hco (by rw [← Category.assoc]; exact hpi)
  have e1 : (fun k => (CommRingCat.ofHom (ψ'.comp (algebraMap A _))).hom (DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.up (M := M) (1 : A) k) *
      a ((1 : Equiv.Perm (Fin (M + 1))) k)) = a := by
    funext k
    have : DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.up (M := M) (1 : A) k = 1 := by
      by_cases h : k = 0
      · rw [h, DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.up_zero]
      · exact DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.up_ne _ h
    simp [this]
  rw [e1] at h1
  have h2 := hco.nat (CommRingCat.ofHom τ)
  have e2 : (fun l => (CommRingCat.ofHom τ).hom (a l)) = a := funext ha
  rw [e2] at h2
  rw [← cancel_mono i, Category.assoc, Category.assoc]
  refine IsHomogeneousCoords.uniq h2 h1 ?_
  have e3 : (e ≫ α ≫ i) ≫ ProjSpace.π A M = e ≫ i ≫ ProjSpace.π A M ≫ UnitarySimilitudeShimura.spectrumMap₂ Θ := by
    rw [Category.assoc, Category.assoc, hα.1]
  rw [e3, ← Category.assoc e, ← Category.assoc (e ≫ i), hpi, Category.assoc, hpi]
  change _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom Θ)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact hτ r

section
variable {A : Type} [CommRing A] {M : ℕ} {Θ : A →+* A} {V : Matrix (Fin M) (Fin M) A}
  {K : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M) A)} {η : Fin M → Aˣ}

theorem map_nodeCoord (hη : ∀ k, Θ (η k : A) = η k) (l : Fin (M + 1)) : MvPolynomial.map Θ (aP η l) = aP η l := by
  refine Fin.cases ?_ (fun k => ?_) l
  · simp [aP]
  · simp [aP, hη]

open HomogeneousLocalization in
theorem tau_fix (h : FixesModelCoefficients Θ V K) (π : A) (hπ : Θ π = π) (hη : ∀ k, Θ (η k : A) = η k)
    (ψ : Away (HomogeneousGrading₂ A M) (X 0) →ₐ[A] MvPolynomial (Fin M) A) (hr : ∀ l, ψ (ProjSpace.ratio A M 0 l) = aP η l)
    (ψ' : Away (HomogeneousGrading₂ A M) (X 0) →+* DworkMorseChartRing V K π) (hb : ∀ b, ψ' b = mB V K π (toMorseModelRing V K (ψ b))) :
    (∀ l, morseChartCoeffMap h π hπ (ψ' (ProjSpace.ratio A M 0 l)) = ψ' (ProjSpace.ratio A M 0 l)) ∧
      ∀ r, morseChartCoeffMap h π hπ (ψ' (algebraMap A _ r)) = ψ' (algebraMap A _ (Θ r)) := by
  refine ⟨fun l => ?_, fun r => ?_⟩
  · rw [hb, hr, morseChartCoeffMap_mk, morseModelCoeffMap_nodeCoordMap, map_nodeCoord hη]
  · rw [hb, hb, AlgHom.commutes, AlgHom.commutes, morseChartCoeffMap_mk, morseModelCoeffMap_nodeCoordMap]
    simp only [algebraMap_eq, map_C]

theorem tauB_comp_principalQuotientMap {m : ℕ} {V : Matrix (Fin (2 * m)) (Fin (2 * m)) A}
    {K : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial (Fin (2 * m)) A)} {Θ : A ≃+* A} (h : FixesModelCoefficients (Θ : A →+* A) V K)
    (π : A) (hπ : Θ π = π) : (morseChartCoeffMap h π hπ).comp (principalQuotientMap (tY V K) (qf (2 * m) π)) =
      (principalQuotientMap (tY V K) (qf (2 * m) π)).comp (qAut m π Θ hπ) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun f => ?_)
  change morseChartCoeffMap h π hπ (mB V K π (tY V K f)) = mB V K π (tY V K (MvPolynomial.map (Θ : A →+* A) f))
  exact (morseChartCoeffMap_mk h π hπ _).trans (congrArg _ (morseModelCoeffMap_morseCoordMap h f))
end

end MorseModel

theorem dworkEquivariantMorseCharts_holds : DworkEquivariantMorseCharts := by
  intro t0 p M hM hev ht x hx
  generalize hmm : M / 2 = m
  have hMm : M = 2 * m := by
    obtain ⟨r, hr⟩ := hev
    omega
  subst hMm
  obtain ⟨ζ, η, V0, W0, K0, c0, ξ, hη, d, hξ, h1, h2⟩ := exists_morseChart_data_at_singularPoint p hM ht x hx
  have hO' := hO p hM
  have hc := hO'.1
  obtain ⟨e, he, ψ, ψ', hr, hb, hei, a1, a2, a3⟩ := morse_core d hO' (Scheme.Hom.isClosedEmbedding _).injective (SgS p hM) x hx
    (logPartialDeriv_mem_of_singular p hM) ξ hξ h1 h2
  refine ⟨Sp (DworkMorseChartRing _ _ (tO p - thO p t0)), ⟨inferInstance, inferInstance⟩, e, he, wP d,
    specMapOfRingHom₂ (principalQuotientMap (tY _ _) (qf (2 * m) (tO p - thO p t0))), etale_phi _, a1, a2, a3, ?_⟩
  intro g hg hd hgt hθ α hα
  have hf : ∀ x, (thG p g hg) (thO p x) = thO p x := fun x => Subtype.ext (hd.2 x (Set.mem_univ _))
  have fx : FixesModelCoefficients ((thG p g hg : p.O ≃+* p.O) : p.O →+* p.O) (V0.map (thO p)) (K0.map (MvPolynomial.map (thO p))) := by
    have hc : (((thG p g hg : p.O ≃+* p.O) : p.O →+* p.O)).comp (thO p) = thO p := RingHom.ext hf
    refine ⟨?_, ?_⟩
    · exact Matrix.ext fun i j => hf _
    · ext1 i j
      simp only [Matrix.map_apply, MvPolynomial.map_map, hc]
  have hη' : ∀ k, ((thG p g hg : p.O ≃+* p.O) : p.O →+* p.O) (η k : p.O) = η k := fun k => by
    rw [hη]
    exact hf _
  obtain ⟨t1, t2⟩ := tau_fix fx _ hθ hη' ψ hr ψ' hb
  refine ⟨specMapOfRingHom₂ (morseChartCoeffMap fx _ hθ), ?_, ?_⟩
  · exact compat _ α hα e ψ' hei _ t1 t2
  · have := tauB_comp_principalQuotientMap fx _ hθ
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact congrArg CommRingCat.ofHom this

end DworkFamily.DworkPicardLefschetz

end
end
