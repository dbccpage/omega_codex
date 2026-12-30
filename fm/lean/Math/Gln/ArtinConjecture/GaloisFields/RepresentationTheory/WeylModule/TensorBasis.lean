import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam

variable {L : Type} [Field L]

abbrev Kap (n m : ℕ) (j : Fin m ⊕ Unit) : Type := Sum.elim (fun _ => Fin n) (fun _ => Unit) j

def fb (L : Type) [Field L] (n m : ℕ) : ∀ j, Module.Basis (Kap n m j) L (TensorModelFactor L n m j)
  | Sum.inl _ => Pi.basisFun L (Fin n)
  | Sum.inr _ => Module.Basis.singleton Unit L

def eqv (n m : ℕ) : (∀ j, Kap n m j) ≃ (Fin m → Fin n) where
  toFun J q := J (.inl q)
  invFun I j := match j with
    | .inl q => I q
    | .inr _ => ()
  left_inv J := by
    funext j
    rcases j with q | u
    · rfl
    · rfl
  right_inv I := rfl

def BB (L : Type) [Field L] (n m : ℕ) : Module.Basis (Fin m → Fin n) L (TensorPowerDetModel L n m) :=
  (_root_.Basis.piTensorProduct (fb L n m)).reindex (eqv n m)

def co {n m : ℕ} (I : Fin m → Fin n) : TensorPowerDetModel L n m →ₗ[L] L := (BB L n m).coord I

def act (n m k : ℕ) (g : GL (Fin n) L) : ∀ j : Fin m ⊕ Unit, TensorModelFactor L n m j →ₗ[L] TensorModelFactor L n m j
  | .inl _ => Matrix.toLin' g.val
  | .inr _ => Algebra.lsmul L L L (((Matrix.GeneralLinearGroup.det g) ^ (-(k : ℤ)) : Lˣ) : L)

theorem tensorPowerDetRep_tprod {n m k : ℕ} (g : GL (Fin n) L) (f : ∀ j, TensorModelFactor L n m j) :
    tensorPowerDetRep L n m k g (PiTensorProduct.tprod L f) = PiTensorProduct.tprod L (fun j => act n m k g j (f j)) := by
  show PiTensorProduct.map _ (PiTensorProduct.tprod L f) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  rcases j with q | u
  · rfl
  · rfl

theorem dz {n : ℕ} (g : GL (Fin n) L) (k : ℤ) : (((Matrix.GeneralLinearGroup.det g) ^ k : Lˣ) : L) = g.val.det ^ k := by
  rw [Units.val_zpow_eq_zpow_val]; rfl

theorem tensorBasis_eq_tprod {n m : ℕ} (I : Fin m → Fin n) :
    BB L n m I = PiTensorProduct.tprod L (fun j => fb L n m j ((eqv n m).symm I j)) := by
  simp [BB]

theorem co_apply {n m : ℕ} (J : Fin m → Fin n) (x : TensorPowerDetModel L n m) : co J x = (BB L n m).repr x J := rfl

theorem co_tprod {n m : ℕ} (J : Fin m → Fin n) (f : ∀ j, TensorModelFactor L n m j) :
    co J (PiTensorProduct.tprod L f) = ∏ j, (fb L n m j).repr (f j) ((eqv n m).symm J j) := by
  rw [co_apply, BB, Module.Basis.repr_reindex_apply, Basis.piTensorProduct_repr_tprod_apply]

theorem coord_tensorBasis {n m : ℕ} (J I : Fin m → Fin n) : co J (BB L n m I) = if I = J then 1 else 0 := by
  rw [co_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem co_tensorPowerDetRep_BB {n m k : ℕ} (g : GL (Fin n) L) (J I : Fin m → Fin n) :
    co J (tensorPowerDetRep L n m k g (BB L n m I)) = g.val.det ^ (-(k : ℤ)) * ∏ q, g.val (J q) (I q) := by
  rw [tensorBasis_eq_tprod, tensorPowerDetRep_tprod, co_tprod, Fintype.prod_sum_type, mul_comm _ (∏ q, g.val (J q) (I q))]
  congr 1
  · refine Finset.prod_congr rfl fun q _ => ?_
    show (Pi.basisFun L (Fin n)).repr (Matrix.toLin' g.val ((Pi.basisFun L (Fin n)) (I q))) (J q) = _
    rw [Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  · rw [Fintype.prod_unique]
    show (Module.Basis.singleton Unit L).repr (Algebra.lsmul L L L (((Matrix.GeneralLinearGroup.det g) ^ (-(k : ℤ)) : Lˣ) : L)
      ((Module.Basis.singleton Unit L) ())) () = _
    rw [Module.Basis.singleton_repr, Module.Basis.singleton_apply]
    show (((Matrix.GeneralLinearGroup.det g) ^ (-(k : ℤ)) : Lˣ) : L) • (1 : L) = _
    rw [smul_eq_mul, mul_one, dz]

theorem co_tensorPowerDetRep {n m k : ℕ} (g : GL (Fin n) L) (J : Fin m → Fin n) (x : TensorPowerDetModel L n m) :
    co J (tensorPowerDetRep L n m k g x) = ∑ I, co I x * (g.val.det ^ (-(k : ℤ)) * ∏ q, g.val (J q) (I q)) := by
  conv_lhs => rw [← (BB L n m).sum_repr x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, co_tensorPowerDetRep_BB, co_apply]

theorem ext_co {n m : ℕ} {x y : TensorPowerDetModel L n m} (h : ∀ J, co J x = co J y) : x = y :=
  (BB L n m).ext_elem h

theorem sum_co {n m : ℕ} (x : TensorPowerDetModel L n m) : ∑ I, co I x • BB L n m I = x := (BB L n m).sum_repr x

end ArtinGaloisProofs.WeylModuleTensorBasis
