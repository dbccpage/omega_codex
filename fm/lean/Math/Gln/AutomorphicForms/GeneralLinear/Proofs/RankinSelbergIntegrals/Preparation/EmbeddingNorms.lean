import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlacesAbove

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section pure
variable {R R' : Type} [CommRing R] [CommRing R'] {m n : ℕ}
theorem upperBlock_map_val_apply (hmat : St_mat) (h : m ≤ n) (f : R →+* R') (y : GL (Fin m) R) (a b : Fin n) :
    (up h (GeneralLinearGroup.map f y)).val a b =
      if e : a.val < m ∧ b.val < m then f (y.val ⟨a, e.1⟩ ⟨b, e.2⟩) else if a = b then 1 else 0 :=
  ((hmat R' n).up m h _).2.2.2.2 a b
theorem up_map_inv_eq_up_map_inv_val (h : m ≤ n) (f : R →+* R') (y : GL (Fin m) R) :
    (up h (GeneralLinearGroup.map f y)).inv = (up h (GeneralLinearGroup.map f y⁻¹)).val := by
  rw [map_inv, map_inv]; rfl
theorem up_map_entries_of_entries (hmat : St_mat) (h : m ≤ n) (f : R →+* R') (y : GL (Fin m) R) (P : R → Prop) (P' : R' → Prop)
    (h0 : P' 0) (h1 : P' 1) (hf : ∀ x, P x → P' (f x)) (hy : ∀ a b, P (y.val a b) ∧ P (y.inv a b)) (a b : Fin n) :
    P' ((up h (GeneralLinearGroup.map f y)).val a b) ∧ P' ((up h (GeneralLinearGroup.map f y)).inv a b) := by
  rw [up_map_inv_eq_up_map_inv_val, upperBlock_map_val_apply hmat, upperBlock_map_val_apply hmat]
  constructor
  · split_ifs
    · exact hf _ (hy _ _).1
    · exact h1
    · exact h0
  · split_ifs
    · exact hf _ (hy _ _).2
    · exact h1
    · exact h0
theorem upperBlock_map_val_sub_one_apply (hmat : St_mat) (h : m ≤ n) (f : R →+* R') (y : GL (Fin m) R) (a b : Fin n) :
    ((up h (GeneralLinearGroup.map f y)).val - 1) a b =
      if e : a.val < m ∧ b.val < m then f ((y.val - 1) ⟨a, e.1⟩ ⟨b, e.2⟩) else 0 := by
  rw [Matrix.sub_apply, upperBlock_map_val_apply hmat, Matrix.one_apply]
  split_ifs with e e' <;> simp_all [Fin.ext_iff]
theorem map_map (f : R →+* R') {R'' : Type} [CommRing R''] (f' : R' →+* R'') (f'' : R →+* R'') (hf : ∀ x, f' (f x) = f'' x)
    (y : GL (Fin m) R) : GeneralLinearGroup.map f' (GeneralLinearGroup.map f y) = GeneralLinearGroup.map f'' y := by
  ext a b; simp [hf]
theorem sum_pad (h : m ≤ n) (f : Fin m → NNReal) :
    ∑ b : Fin n, (if e : b.val < m then f ⟨b, e⟩ else 0) = ∑ b, f b := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun b hb => ?_) (fun b => ?_)
  · rw [dif_neg]; intro e; exact hb ⟨⟨b, e⟩, rfl⟩
  · simp
end pure

theorem norm_upperBlock_map_sub_one_le (hmat : St_mat) {E E' : Type} [NormedCommRing E] [NormedCommRing E'] {m n : ℕ} (h : m ≤ n) (f : E →+* E')
    (hf : ∀ x, ‖f x‖ = ‖x‖) (y : GL (Fin m) E) : ‖(up h (GeneralLinearGroup.map f y)).val - 1‖ ≤ ‖y.val - 1‖ := by
  rw [← coe_nnnorm, ← coe_nnnorm, NNReal.coe_le_coe, Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun a _ => ?_
  by_cases ha : a.val < m
  · have : ∀ b : Fin n, ‖((up h (GeneralLinearGroup.map f y)).val - 1) a b‖₊ =
        if e : b.val < m then ‖(y.val - 1) ⟨a, ha⟩ ⟨b, e⟩‖₊ else 0 := by
      intro b; rw [upperBlock_map_val_sub_one_apply hmat]
      by_cases hb : b.val < m
      · simp only [ha, hb, and_self, dite_true]; exact NNReal.eq (hf _)
      · simp [hb]
    simp_rw [this]
    rw [sum_pad h fun b => ‖(y.val - 1) ⟨a, ha⟩ b‖₊]
    exact Finset.le_sup (f := fun i => ∑ j, ‖(y.val - 1) i j‖₊) (Finset.mem_univ _)
  · have : ∀ b : Fin n, ‖((up h (GeneralLinearGroup.map f y)).val - 1) a b‖₊ = 0 := by
      intro b; rw [upperBlock_map_val_sub_one_apply hmat]; simp [ha]
    rw [Finset.sum_eq_zero fun b _ => this b]; exact zero_le

end GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension
