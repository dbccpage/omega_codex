import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a12_unimod
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem diag_mul {R : Type} [CommRing R] {A B : Matrix (Fin r) (Fin r) R} (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin r) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

variable (k r) in
def Uset : Subgroup (RamanujanSelberg.G k r) where
  carrier := {u | u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1}
  one_mem' := ⟨by rw [Units.val_one]; exact Matrix.blockTriangular_one, fun i => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1,
    fun i => by rw [Units.val_mul, diag_mul ha.1 hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' := fun {a} ha => by
    have hinv : (a⁻¹ : RamanujanSelberg.G k r).val = a.val⁻¹ := Matrix.coe_units_inv a
    have : Invertible a.val := Units.invertible a
    have ht : (a⁻¹ : RamanujanSelberg.G k r).val.BlockTriangular id := by
      rw [hinv]; exact Matrix.blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨ht, fun i => ?_⟩
    have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) => M i i)
      (congrArg Units.val (inv_mul_cancel a))
    simp only [Units.val_mul, Units.val_one] at h1
    rw [diag_mul ht ha.1, ha.2, mul_one, Matrix.one_apply_eq] at h1
    exact h1

theorem adelicUnitriangular_eq : AdelicUpperUnipotent k r = Uset k r :=
  le_antisymm ((Subgroup.closure_le _).2 fun _ hu => hu) fun _ hu => Subgroup.subset_closure hu

theorem U_closed : IsClosed (AdelicUpperUnipotent k r : Set (RamanujanSelberg.G k r)) := by
  have hc : ∀ i j, Continuous fun u : RamanujanSelberg.G k r => u.val i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  have e : (AdelicUpperUnipotent k r : Set (RamanujanSelberg.G k r)) = (⋂ i, ⋂ j, ⋂ (_ : j < i), {u : RamanujanSelberg.G k r | u.val i j = 0}) ∩
      ⋂ i, {u : RamanujanSelberg.G k r | u.val i i = 1} := by
    rw [adelicUnitriangular_eq]; ext u
    simp [Uset, Matrix.BlockTriangular]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (hc i j) continuous_const).inter (isClosed_iInter fun i => isClosed_eq (hc i i) continuous_const)

theorem lcU : LocallyCompactSpace (AdelicUpperUnipotent k r) := by
  have := lcG (k := k) (r := r)
  exact SymplecticTransfer.locallyCompactSpace_closed_subgroup U_closed

theorem countable_rational_unitriangular : Countable ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) := by
  have h1 : Countable (RationalGeneralLinear k r) := by
    have : ((RationalGeneralLinear k r : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)).Countable := by
      rw [RationalGeneralLinear, MonoidHom.coe_range]; exact Set.countable_range _
    exact this.to_subtype
  refine Function.Injective.countable (f := fun x : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r) => (⟨x.1.1, x.2⟩ : RationalGeneralLinear k r)) ?_
  intro x y h
  have h2 : x.1.1 = y.1.1 := by simpa using congrArg (fun z : RationalGeneralLinear k r => (z : RamanujanSelberg.G k r)) h
  exact Subtype.ext (Subtype.ext h2)

theorem u_right (Z : Fix k r) : Z.μU.IsMulRightInvariant := by
  have := Z.hU
  have := lcU (k := k) (r := r)
  have := scG (k := k) (r := r)
  have := countable_rational_unitriangular (k := k) (r := r)
  exact WhittakerFunctionals.right_of_lattice Z.μU Z.fdU (by rw [Z.one]; exact ENNReal.one_lt_top)

theorem u_inv (Z : Fix k r) : Z.μU.IsInvInvariant := by
  have := Z.hU
  have := lcU (k := k) (r := r)
  have := scG (k := k) (r := r)
  have := u_right Z
  exact SymplecticTransfer.haar_inv_of_right Z.μU

end ArtinGaloisProofs.a12_unimod
