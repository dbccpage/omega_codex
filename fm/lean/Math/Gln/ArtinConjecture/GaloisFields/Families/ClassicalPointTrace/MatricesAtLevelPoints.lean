import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.AssemblyStatement
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.PaddedMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_cl
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

theorem ind_apply (A : Set ℕ) (n : ℕ) : (ind A : bT D c) n = if n ∈ A then 1 else 0 := rfl

theorem ind_mul (A A' : Set ℕ) : (ind A : bT D c) * ind A' = ind (A ∩ A') := by
  funext n
  show (ind A : bT D c) n * (ind A' : bT D c) n = (ind (A ∩ A') : bT D c) n
  simp only [ind_apply, Set.mem_inter_iff]
  split_ifs <;> simp_all

theorem rankAtPoint_eq_of_indicator {L : Type} [Field L] (y : bT D c →+* L) (rk : ℕ → ℕ) (k : ℕ)
    (h : y (ind {n | rk n = k}) = 1) : rankAtPoint y rk = k := by
  have hex : ∃ r, y (ind {n | rk n = r}) = 1 := ⟨k, h⟩
  unfold rankAtPoint
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  by_contra hne
  have h0 : (ind {n | rk n = Nat.find hex} : bT D c) * ind {n | rk n = k} = 0 := by
    rw [ind_mul]
    funext n
    show (ind _ : bT D c) n = 0
    rw [ind_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact hne (h1.symm.trans h2)
  have := congrArg y h0
  rw [map_mul, hs, h, map_zero] at this
  rw [mul_one] at this
  exact one_ne_zero this

theorem comp_levelProj_indicator {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) (A : Set ℕ) :
    (f.comp (prT D c n)) (ind A) = if n ∈ A then 1 else 0 := by
  show f ((ind A : bT D c) n) = _
  rw [ind_apply]; split_ifs <;> simp

theorem rankAtPoint_comp_levelProj {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) (rk : ℕ → ℕ) :
    rankAtPoint (f.comp (prT D c n)) rk = rk n :=
  rankAtPoint_eq_of_indicator _ _ _ (by rw [comp_levelProj_indicator, if_pos (show n ∈ {n' | rk n' = rk n} from rfl)])

theorem matrixAtPoint_levelProj_cast {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint (f.comp (prT D c n)) M = ((M n).map (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))).submatrix
      (Fin.cast (rankAtPoint_comp_levelProj n f rk')) (Fin.cast (rankAtPoint_comp_levelProj n f rk)) := by
  ext a b
  have ha : a.val < rk' n := (rankAtPoint_comp_levelProj n f rk') ▸ a.2
  have hb : b.val < rk n := (rankAtPoint_comp_levelProj n f rk) ▸ b.2
  simp only [matrixFamilyAtPoint, Matrix.submatrix_apply, Matrix.map_apply, RingHom.coe_comp, Function.comp_apply]
  show f (dite _ _ _) = _
  rw [dif_pos ⟨ha, hb⟩]
  rfl

end ArtinGaloisProofs.F8t_cl
