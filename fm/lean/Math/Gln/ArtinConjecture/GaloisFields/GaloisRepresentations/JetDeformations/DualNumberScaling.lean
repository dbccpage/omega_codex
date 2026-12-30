import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.DecompositionGroupLimit
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Loc Filter IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

def dualNumberScalingEquiv (a : E) (ha : a ≠ 0) : DualNumber E ≃ₐ[E] DualNumber E where
  toFun := scale₃ a
  invFun := scale₃ a⁻¹
  left_inv x := by ext <;> simp [inv_mul_cancel_left₀ ha]
  right_inv x := by ext <;> simp [mul_inv_cancel_left₀ ha]
  map_mul' := map_mul (scale₃ a)
  map_add' := map_add (scale₃ a)
  commutes' x := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem sclE_apply_eq_scl (a : E) (ha : a ≠ 0) (x : DualNumber E) : dualNumberScalingEquiv a ha x = scale₃ a x := rfl

theorem leftMul_map {A : Type} [CommRing A] [Algebra E A] {m : ℕ} (b : Module.Basis (Fin m) E A)
    (α : A ≃ₐ[E] A) (x : A) :
    Algebra.leftMulMatrix (b.map α.toLinearEquiv) (α x) = Algebra.leftMulMatrix b x := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.map_repr,
    Module.Basis.map_apply]
  simp [← map_mul]

theorem crys_map {A : Type} [CommRing A] [Algebra E A] {n : ℕ} (α : A ≃ₐ[E] A) {k : Fld} {P : Ideal Zb}
    {ρ : AutomorphyLiftingStatement.Rep n A} (h : CrysAAt E A k P ρ) :
    CrysAAt E A k P (fun g => Matrix.GeneralLinearGroup.map (α : A →+* A) (ρ g)) := by
  intro j hj
  obtain ⟨m, b, σ, hc, hσ⟩ := h j hj
  refine ⟨m, b.map α.toLinearEquiv, σ, hc, fun g hg i j' a c => ?_⟩
  rw [hσ g hg i j' a c]
  show _ = ((Algebra.leftMulMatrix (b.map α.toLinearEquiv) (α ((ρ (DworkFamily.St.res j g)).val i j')) a c : E) : Ql p)
  rw [leftMul_map]

end ArtinGaloisProofs.JetCocycleConstruction
