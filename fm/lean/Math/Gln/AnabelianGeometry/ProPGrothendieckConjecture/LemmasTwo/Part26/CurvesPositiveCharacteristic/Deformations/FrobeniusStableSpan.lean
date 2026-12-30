import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Deformations.DualFunctionals

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open TensorProduct

def derivationOfLeibniz₂ {A : Type} [CommRing A] (D : A →+ A) (h : ∀ a b, D (a * b) = a • D b + b • D a) : Derivation ℤ A A :=
  Derivation.mk' D.toIntLinearMap h

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def lTensorDerivation (S : Type) [CommRing S] [Algebra k S] (d : Derivation k F F) :=
  derivationOfLeibniz₂ (A := S ⊗[k] F) ((d : F →ₗ[k] F).lTensor S).toAddMonoidHom (by
    intro a b
    show (d : F →ₗ[k] F).lTensor S (a * b) = a • (d : F →ₗ[k] F).lTensor S b + b • (d : F →ₗ[k] F).lTensor S a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy, add_smul, smul_add]; abel
    | tmul s a =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_smul, smul_add]; abel
      | tmul s' a' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, smul_eq_mul,
          Derivation.coeFn_coe, Derivation.leibniz, TensorProduct.tmul_add]
        rw [mul_comm s' s])

variable {S : Type} [CommRing S] [Algebra k S]

theorem tensorDerivation_apply_eq_lTensor (d : Derivation k F F) (y : S ⊗[k] F) : lTensorDerivation S d y = (d : F →ₗ[k] F).lTensor S y := rfl

theorem tensorDerivation_iterate_eq_lTensor_pow (d : Derivation k F F) (n : ℕ) (y : S ⊗[k] F) :
    (lTensorDerivation S d)^[n] y = (((d : F →ₗ[k] F) ^ n).lTensor S) y := by
  rw [← LinearMap.lTensor_pow, Module.End.pow_apply]
  rfl

theorem tensorDerivation_of_mul_eq_one (d : Derivation k F F) (f f' : S ⊗[k] F) (hff : f * f' = 1) :
    lTensorDerivation S d f' = -(lTensorDerivation S d f * f' * f') := by
  have h1 : lTensorDerivation S d (f * f') = 0 := by rw [hff]; exact (lTensorDerivation S d).map_one_eq_zero
  rw [(lTensorDerivation S d).leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : lTensorDerivation S d f' = f' * (f * lTensorDerivation S d f') := by rw [← mul_assoc, mul_comm f' f, hff, one_mul]
  rw [h2, eq_neg_of_add_eq_zero_left h1]
  ring

theorem pCurvature_logDeriv_lTensor_eq_zero (jc : ConnectionPthPower) (p : ℕ) [Fact p.Prime] [CharP k p] (d : Derivation k F F) (hdp : ∀ a, d^[p] a = 0)
    (f f' : S ⊗[k] F) (hff : f * f' = 1) :
    ((d : F →ₗ[k] F).lTensor S f * f') ^ p
      + (((d : F →ₗ[k] F) ^ (p - 1)).lTensor S) ((d : F →ₗ[k] F).lTensor S f * f') = 0 := by
  have hp0 : (p : S ⊗[k] F) = 0 := by
    have : (p : S ⊗[k] F) = algebraMap k _ (p : k) := (map_natCast _ _).symm
    rw [this, CharP.cast_eq_zero, map_zero]
  have hDp : ∀ a, (lTensorDerivation S d)^[p] a = 0 := by
    intro a
    have h0 : (d : F →ₗ[k] F) ^ p = 0 := by
      ext a
      rw [Module.End.pow_apply]
      exact hdp a
    rw [tensorDerivation_iterate_eq_lTensor_pow, h0]
    simp
  have hN : ∀ n b, (fun b => lTensorDerivation S d b + (lTensorDerivation S d f * f') * b)^[n] (f' * b) = f' * (lTensorDerivation S d)^[n] b := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      show lTensorDerivation S d (f' * _) + (lTensorDerivation S d f * f') * (f' * _) = _
      rw [(lTensorDerivation S d).leibniz, tensorDerivation_of_mul_eq_one d f f' hff]
      simp only [smul_eq_mul]
      ring
  have h3 := jc p _ (lTensorDerivation S d) Fact.out hp0 hDp (lTensorDerivation S d f * f') 1
  have e := hN p f
  rw [mul_comm f' f, hff, hDp, mul_zero] at e
  have h4 := e.symm.trans h3
  rw [mul_one, tensorDerivation_iterate_eq_lTensor_pow] at h4
  exact h4.symm

theorem linearIndependent_pow_char_of_isAlgClosed [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (w : Fin n → F)
    (hw : LinearIndependent k w) : LinearIndependent k (fun j => w j ^ p) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro c hc i
  choose e he using fun j => IsAlgClosed.exists_pow_nat_eq (c j) (Fact.out : p.Prime).pos
  have h1 : (∑ j, e j • w j) ^ p = 0 := by
    rw [sum_pow_char]
    simp only [smul_pow, he]
    exact hc
  have h2 := hw e (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h1) i
  rw [← he i, h2, zero_pow (Fact.out : p.Prime).ne_zero]

theorem coeff_pow_char_mem_span_range [IsAlgClosed k] [Nontrivial S] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (w : Fin n → F)
    (hw : LinearIndependent k w) (s : Fin n → S) (L : F →ₗ[k] F)
    (h : (∑ j, s j ⊗ₜ[k] w j) ^ p + L.lTensor S (∑ j, s j ⊗ₜ[k] w j) = 0) (i : Fin n) :
    s i ^ p ∈ Submodule.span k (Set.range s) := by
  have : Nontrivial (S ⊗[k] F) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k S F (algebraMap k F).injective
  have : CharP (S ⊗[k] F) p := charP_of_injective_algebraMap (algebraMap k (S ⊗[k] F)).injective p
  obtain ⟨ψ, hψ⟩ := exists_dual_functionals_of_linearIndependent _ (linearIndependent_pow_char_of_isAlgClosed p w hw)
  have h1 := congrArg (cf S (ψ i)) h
  rw [cf_map_add, cf_map_zero, sum_pow_char, map_sum, cf_map_sum, cf_map_sum] at h1
  simp only [Algebra.TensorProduct.tmul_pow, LinearMap.lTensor_tmul, cf_tmul_eq_smul, hψ, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  rw [eq_neg_of_add_eq_zero_left h1]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
