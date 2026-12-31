import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.SymmetricForm
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam Matrix

variable {L : Type} [Field L] [CharZero L] {n m : ℕ}

def ht (I : Fin m → Fin n) : ℕ := ∑ q, ((I q : ℕ))

def GradeProjection (L : Type) [Field L] (n m : ℕ) (h : ℕ) : TensorPowerDetModel L n m →ₗ[L] TensorPowerDetModel L n m :=
  ∑ I, if ht I = h then (co I).smulRight (BB L n m I) else 0

theorem coord_gradeProjection (h : ℕ) (J : Fin m → Fin n) (x : TensorPowerDetModel L n m) :
    co J (GradeProjection L n m h x) = if ht J = h then co J x else 0 := by
  simp only [GradeProjection, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single J]
  · split_ifs <;> simp [coord_tensorBasis]
  · intro I _ hI
    split_ifs <;> simp [coord_tensorBasis, hI]
  · simp

def OneParameterTorus (t : L) (ht0 : t ≠ 0) : GL (Fin n) L :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i : Fin n => t ^ (i : ℕ))
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ht0)

theorem coord_tensorPowerDetRep_oneParameterTorus (k : ℕ) (t : L) (ht0 : t ≠ 0) (J : Fin m → Fin n) (x : TensorPowerDetModel L n m) :
    co J (tensorPowerDetRep L n m k (OneParameterTorus t ht0) x) = (OneParameterTorus (n := n) t ht0).val.det ^ (-(k : ℤ)) * (t ^ ht J * co J x) := by
  rw [co_tensorPowerDetRep, Finset.sum_eq_single J]
  · have : ∏ q, (OneParameterTorus (n := n) t ht0).val (J q) (J q) = t ^ ht J := by
      simp [OneParameterTorus, Matrix.GeneralLinearGroup.mkOfDetNeZero, ht, Finset.prod_pow_eq_pow_sum]
    rw [this]
    ring
  · intro I _ hI
    obtain ⟨q, hq⟩ : ∃ q, I q ≠ J q := by
      by_contra hc
      push Not at hc
      exact hI (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ q)]
    · ring
    · simp [OneParameterTorus, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
  · simp

theorem Pr_mem_of_invariant (k : ℕ) {S : Submodule L (TensorPowerDetModel L n m)}
    (hS : ∀ g, ∀ x ∈ S, tensorPowerDetRep L n m k g x ∈ S) {x : TensorPowerDetModel L n m} (hx : x ∈ S) (h : ℕ) : GradeProjection L n m h x ∈ S := by
  by_contra hn
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hf0 : ∀ y ∈ S, f y = 0 := fun y hy => by
    have : f y ∈ S.map f := Submodule.mem_map_of_mem hy
    rw [hfS] at this
    exact this
  let N := h + m * n + 1
  let p : Polynomial L := ∑ e ∈ Finset.range N, Polynomial.C (f (GradeProjection L n m e x)) * Polynomial.X ^ e
  have hN : ∀ J : Fin m → Fin n, ht J < N := by
    intro J
    have : ht J ≤ m * n := by
      unfold ht
      calc ∑ q, ((J q : ℕ)) ≤ ∑ _q : Fin m, n := Finset.sum_le_sum fun q _ => (J q).2.le
        _ = m * n := by simp
    omega
  have hroot : ∀ t : L, t ≠ 0 → p.IsRoot t := by
    intro t ht0
    have hsum : ∑ e ∈ Finset.range N, t ^ e • GradeProjection L n m e x =
        ((OneParameterTorus (n := n) t ht0).val.det ^ (k : ℤ)) • tensorPowerDetRep L n m k (OneParameterTorus t ht0) x := by
      refine ext_co fun J => ?_
      simp only [map_sum, map_smul, smul_eq_mul, coord_gradeProjection, coord_tensorPowerDetRep_oneParameterTorus]
      rw [Finset.sum_eq_single (ht J)]
      · have hd : (OneParameterTorus (n := n) t ht0).val.det ≠ 0 := (OneParameterTorus (n := n) t ht0).isUnit.map Matrix.detMonoidHom |>.ne_zero
        rw [if_pos rfl, ← mul_assoc, ← zpow_add₀ hd]
        simp
      · intro e _ he
        rw [if_neg (Ne.symm he), mul_zero]
      · intro hh
        exact absurd (Finset.mem_range.2 (hN J)) hh
    have : f (∑ e ∈ Finset.range N, t ^ e • GradeProjection L n m e x) = 0 := by
      rw [hsum]
      exact hf0 _ (S.smul_mem _ (hS _ _ hx))
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hinf : Set.Infinite {t : L | p.IsRoot t} := by
    have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
    refine Set.Infinite.mono (s := Set.univ \ {(0 : L)}) (fun t ht => hroot t (by simpa using ht)) ?_
    exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : L))
  have hp := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have hc := congrArg (fun q => Polynomial.coeff q h) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single h] at hc
  · exact hf (by simpa using hc)
  · intro e _ he
    rw [if_neg (Ne.symm he)]
  · intro hh
    exact absurd (Finset.mem_range.2 (by omega)) hh

end ArtinGaloisProofs.WeylModuleTensorBasis
