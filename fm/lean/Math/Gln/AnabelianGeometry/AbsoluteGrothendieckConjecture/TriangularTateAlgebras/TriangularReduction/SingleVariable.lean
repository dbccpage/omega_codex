import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPolynomial

noncomputable section

def c_Psi (k : Type) [Field k] {σ : Type} [DecidableEq σ] (v : σ) :
    MvPolynomial σ k ≃ₐ[k] Polynomial (MvPolynomial {b // b ≠ v} k) :=
  (MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe v).symm).trans
    (MvPolynomial.optionEquivLeft k {b // b ≠ v})

variable {k : Type} [Field k] {σ : Type} [DecidableEq σ] (v : σ)

theorem c_Psi_apply (f : MvPolynomial σ k) : c_Psi k v f =
    MvPolynomial.optionEquivLeft k {b // b ≠ v} (rename (Equiv.optionSubtypeNe v).symm f) := rfl

theorem c_natDegree_Psi (f : MvPolynomial σ k) : (c_Psi k v f).natDegree = degreeOf v f :=
  (degreeOf_eq_natDegree v f).symm

@[simp] theorem c_Psi_X_self : c_Psi k v (X v) = Polynomial.X := by
  rw [c_Psi_apply, rename_X, Equiv.optionSubtypeNe_symm_apply, dif_pos rfl, optionEquivLeft_X_none]

@[simp] theorem c_Psi_X_ne (i : σ) (h : i ≠ v) :
    c_Psi k v (X i) = Polynomial.C (X ⟨i, h⟩) := by
  rw [c_Psi_apply, rename_X, Equiv.optionSubtypeNe_symm_apply, dif_neg h, optionEquivLeft_X_some]

@[simp] theorem c_Psi_C (a : k) : c_Psi k v (C a) = Polynomial.C (C a) := by
  rw [c_Psi_apply, rename_C, optionEquivLeft_C]

theorem c_Psi_rename_val (φ : MvPolynomial {b // b ≠ v} k) :
    c_Psi k v (rename Subtype.val φ) = Polynomial.C φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a w ha => simp [ha, c_Psi_X_ne v w.1 w.2]

theorem c_Psi_symm_C (φ : MvPolynomial {b // b ≠ v} k) :
    (c_Psi k v).symm (Polynomial.C φ) = rename Subtype.val φ := by
  apply (c_Psi k v).injective
  rw [AlgEquiv.apply_symm_apply, c_Psi_rename_val]

theorem c_coeff_Psi (f : MvPolynomial σ k) (m : ℕ) (d : {b // b ≠ v} →₀ ℕ) :
    coeff d ((c_Psi k v f).coeff m) =
      coeff ((d.optionElim m).mapDomain (Equiv.optionSubtypeNe v)) f := by
  rw [c_Psi_apply, CompatibilityTheory.MvPolynomial.optionEquivLeft_coeff_coeff]
  set e := Equiv.optionSubtypeNe v
  have hK : d.optionElim m = ((d.optionElim m).mapDomain e).mapDomain e.symm := by
    rw [← Finsupp.mapDomain_comp]; simp
  conv_lhs => rw [hK]
  exact CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ e.symm.injective _ _

theorem c_J_apply (m : ℕ) (d : {b // b ≠ v} →₀ ℕ) (i : σ) :
    (d.optionElim m).mapDomain (Equiv.optionSubtypeNe v) i =
      if h : i = v then m else d ⟨i, h⟩ := by
  set e := Equiv.optionSubtypeNe v
  have : i = e (e.symm i) := (e.apply_symm_apply i).symm
  rw [this, Finsupp.mapDomain_apply_of_injective e.injective, ← this, Equiv.optionSubtypeNe_symm_apply]
  split_ifs <;> simp

end

end AbsoluteGrothendieck.UltrametricPolydiscs
