import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HighestWeightTensorLattice
open ArtinGalois.Fam

example (p : ℕ) [Fact p.Prime] : DworkFamily.St.Ql p = PadicAlgCl p := rfl

abbrev Kap (n m : ℕ) (j : Fin m ⊕ Unit) : Type := Sum.elim (fun _ => Fin n) (fun _ => Unit) j
instance kapFin (n m : ℕ) : ∀ j, Fintype (Kap n m j)
  | .inl _ => inferInstanceAs (Fintype (Fin n))
  | .inr _ => inferInstanceAs (Fintype Unit)
abbrev Idx (n m : ℕ) : Type := ∀ j : Fin m ⊕ Unit, Kap n m j

def tensorFactorBasis (L : Type) [Field L] (n m : ℕ) : ∀ j : Fin m ⊕ Unit, Module.Basis (Kap n m j) L (TensorModelFactor L n m j)
  | .inl _ => Pi.basisFun L (Fin n)
  | .inr _ => Module.Basis.singleton Unit L

def TensorPowerBasis (L : Type) [Field L] (n m : ℕ) : Module.Basis (Idx n m) L (TensorPowerDetModel L n m) :=
  Basis.piTensorProduct (tensorFactorBasis L n m)

def ix {n m : ℕ} (J : Idx n m) (q : Fin m) : Fin n := J (.inl q)

def Tm {R : Type} [CommRing R] (n m : ℕ) (g : Matrix (Fin n) (Fin n) R) : Matrix (Idx n m) (Idx n m) R :=
  fun J I => ∏ q : Fin m, g (ix J q) (ix I q)

def dk {L : Type} [Field L] {n : ℕ} (k : ℕ) (g : GL (Fin n) L) : L :=
  ((Matrix.GeneralLinearGroup.det g ^ (-(k : ℤ)) : Lˣ) : L)

set_option backward.isDefEq.respectTransparency false in
theorem repr_tensorPowerDetRep (L : Type) [Field L] (n m k : ℕ) (g : GL (Fin n) L) (x : TensorPowerDetModel L n m) (J : Idx n m) :
    (TensorPowerBasis L n m).repr (tensorPowerDetRep L n m k g x) J = dk k g * ∑ I, Tm n m g.val J I * (TensorPowerBasis L n m).repr x I := by
  have key : ∀ I0 : Idx n m, (TensorPowerBasis L n m).repr (tensorPowerDetRep L n m k g (TensorPowerBasis L n m I0)) J = dk k g * Tm n m g.val J I0 := by
    intro I0
    rw [TensorPowerBasis, Basis.piTensorProduct_apply]
    change (Basis.piTensorProduct (tensorFactorBasis L n m)).repr (PiTensorProduct.map _ (PiTensorProduct.tprod L _)) J = _
    rw [PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, Fintype.prod_sum_type]
    simp only [tensorFactorBasis, Tm, dk]
    rw [mul_comm]
    congr 1
    · rw [Fintype.prod_unique]
      change (Module.Basis.singleton Unit L).repr
        ((((GeneralLinearGroup.det g ^ (-(k:ℤ)) : Lˣ) : L)) • ((Module.Basis.singleton Unit L) (I0 (Sum.inr default))))
        (J (Sum.inr default)) = _
      simp
    · refine Finset.prod_congr rfl fun q _ => ?_
      change (Pi.basisFun L (Fin n)).repr (Matrix.toLin' g.val ((Pi.basisFun L (Fin n)) (I0 (Sum.inl q))))
        (J (Sum.inl q)) = _
      simp [Pi.basisFun_apply, Matrix.toLin'_apply]
      rfl
  let l1 : TensorPowerDetModel L n m →ₗ[L] L := ((TensorPowerBasis L n m).coord J).comp (tensorPowerDetRep L n m k g)
  let l2 : TensorPowerDetModel L n m →ₗ[L] L := dk k g • ∑ I, Tm n m g.val J I • (TensorPowerBasis L n m).coord I
  have e : l1 = l2 := (TensorPowerBasis L n m).ext fun I0 => by
    simp [l1, l2, key, LinearMap.sum_apply, Finsupp.single_apply]
  have := LinearMap.congr_fun e x
  simpa [l1, l2, Finset.mul_sum] using this

theorem Tm_transpose_eq_transpose {R : Type} [CommRing R] (n m : ℕ) (g : Matrix (Fin n) (Fin n) R) :
    Tm n m gᵀ = (Tm n m g)ᵀ := by
  ext J I; rfl

theorem tensorPowerMatrix_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (n m : ℕ) (g : Matrix (Fin n) (Fin n) R) :
    (Tm n m g).map f = Tm n m (g.map f) := by
  ext J I; simp [Tm, map_prod, Matrix.map_apply]

theorem tensorPowerMatrix_smul {R : Type} [CommRing R] (n m : ℕ) (s : R) (g : Matrix (Fin n) (Fin n) R) :
    Tm n m (s • g) = s ^ m • Tm n m g := by
  ext J I; simp [Tm, Finset.prod_mul_distrib, Finset.prod_const, Matrix.smul_apply, smul_eq_mul]

def idxEquiv (n m : ℕ) : Idx n m ≃ (Fin m → Fin n) where
  toFun L q := ix L q
  invFun f j := match j with
    | .inl q => f q
    | .inr _ => ()
  left_inv L := by
    funext j
    rcases j with q | ⟨⟩
    · rfl
    · rfl
  right_inv f := rfl

theorem tensorPowerMatrix_mul {R : Type} [CommRing R] (n m : ℕ) (g h : Matrix (Fin n) (Fin n) R) :
    Tm n m (g * h) = Tm n m g * Tm n m h := by
  ext J I
  simp only [Tm, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  symm
  exact Fintype.sum_equiv (idxEquiv n m) _ _ (fun L => Finset.prod_mul_distrib.symm)

theorem tensorPowerMatrix_one {R : Type} [CommRing R] (n m : ℕ) : Tm n m (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext J I
  by_cases h : J = I
  · subst h
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun q _ => Matrix.one_apply_eq _
  · rw [Matrix.one_apply_ne h]
    have : ∃ q, ix J q ≠ ix I q := by
      by_contra hc
      push Not at hc
      apply h
      funext j
      rcases j with q | ⟨⟩
      · exact hc q
      · rfl
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (Matrix.one_apply_ne hq)

theorem invDetPow_eq {L : Type} [Field L] {n : ℕ} (k : ℕ) (g : GL (Fin n) L) : dk k g = (g.val.det ^ k)⁻¹ := by
  simp [dk]

theorem invDetPow_mul {L : Type} [Field L] {n : ℕ} (k : ℕ) (g h : GL (Fin n) L) : dk k (g * h) = dk k g * dk k h := by
  simp [invDetPow_eq, Matrix.det_mul, mul_pow, mul_comm]

theorem invDetPow_map {L L' : Type} [Field L] [Field L'] {n : ℕ} (f : L →+* L') (k : ℕ) (g : GL (Fin n) L) :
    dk k (Matrix.GeneralLinearGroup.map f g) = f (dk k g) := by
  simp [invDetPow_eq, map_inv₀, map_pow, RingHom.map_det]

theorem repr_tensorPowerDetRep_vec (L : Type) [Field L] (n m k : ℕ) (g : GL (Fin n) L) (x : TensorPowerDetModel L n m) :
    ⇑((TensorPowerBasis L n m).repr (tensorPowerDetRep L n m k g x)) = dk k g • (Tm n m g.val *ᵥ ⇑((TensorPowerBasis L n m).repr x)) := by
  funext J
  rw [repr_tensorPowerDetRep]
  simp [Matrix.mulVec, dotProduct]

theorem repr_int (L : Type) [Field L] [CharZero L] (n m : ℕ) (y : TensorPowerDetModel L n m)
    (hy : y ∈ TensorPowerLattice L n m (algebraMap ℚ L).range) (I : Idx n m) :
    (TensorPowerBasis L n m).repr y I ∈ (algebraMap ℚ L).range := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf1, hf2, rfl⟩ := hz
    rw [TensorPowerBasis, Basis.piTensorProduct_repr_tprod_apply]
    refine prod_mem fun j _ => ?_
    rcases j with q | ⟨⟩
    · change (Pi.basisFun L (Fin n)).repr (f (.inl q)) (I (.inl q)) ∈ _
      erw [Pi.basisFun_repr]
      exact hf1 q _
    · change (Module.Basis.singleton Unit L).repr (f (.inr ())) (I (.inr ())) ∈ _
      erw [Module.Basis.singleton_repr]
      exact hf2
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul o z _ hz =>
    have e : (o • z : TensorPowerDetModel L n m) = (o : L) • z := rfl
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem o.2 hz

theorem repr_rat (L : Type) [Field L] [CharZero L] (n m : ℕ) (x : TensorPowerDetModel L n m)
    (hx : x ∈ Submodule.span ℚ (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m))) (I : Idx n m) :
    (TensorPowerBasis L n m).repr x I ∈ (algebraMap ℚ L).range := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact repr_int L n m y hy I
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul q z _ hz =>
    rw [← algebraMap_smul L q z, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem ⟨q, rfl⟩ hz

end ArtinGaloisProofs.HighestWeightTensorLattice
