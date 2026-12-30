import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.EigenvalueBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)
open Matrix

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

def InertiaInvariantFrobeniusRoots (U : WD x n) (Φ : x.W) : Multiset ℂ :=
  (LinearMap.charpoly ((U.ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN U Φ))).roots

theorem deg_inv_mul {Φ Φ' : x.W} (h : LocalCorrespondence.LF.deg Φ = -1) (h' : LocalCorrespondence.LF.deg Φ' = -1) : LocalCorrespondence.LF.deg (Φ⁻¹ * Φ') = 0 := by
  unfold LocalCorrespondence.LF.deg at *
  simp [h, h']

theorem frobenius_RF_eq_of_deg_eq_neg_one (U : WD x n) {Φ Φ' : x.W} (h : LocalCorrespondence.LF.deg Φ = -1) (h' : LocalCorrespondence.LF.deg Φ' = -1) : InertiaInvariantFrobeniusRoots U Φ = InertiaInvariantFrobeniusRoots U Φ' := by
  unfold InertiaInvariantFrobeniusRoots
  congr 2
  apply LinearMap.ext
  rintro ⟨y, hy⟩
  apply Subtype.ext
  have hi : y ∈ U.inv := (Submodule.mem_inf.1 hy).1
  have h0 : U.ρ (Φ⁻¹ * Φ') *ᵥ y = y := by
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hi (Φ⁻¹ * Φ')) (deg_inv_mul h h')
    have := LinearMap.mem_ker.1 this
    simpa [Matrix.sub_mulVec, sub_eq_zero] using this
  have e : Φ' = Φ * (Φ⁻¹ * Φ') := by group
  show U.ρ Φ *ᵥ y = U.ρ Φ' *ᵥ y
  rw [e, map_mul, ← Matrix.mulVec_mulVec, h0]

theorem RF_eq_of_iso {V U : WD x n} (h : V.Iso U) (Φ : x.W) : InertiaInvariantFrobeniusRoots V Φ = InertiaInvariantFrobeniusRoots U Φ := by
  obtain ⟨X, hXN, hXρ⟩ := h
  have hXi : X.val * (X⁻¹).val = 1 := by simp
  have hiX : (X⁻¹).val * X.val = 1 := by simp
  have fwd : ∀ y ∈ V.inertiaInvariantsKerMonodromy, X.val *ᵥ y ∈ U.inertiaInvariantsKerMonodromy := by
    intro y hy
    obtain ⟨hi, hk⟩ := Submodule.mem_inf.1 hy
    have hk' : V.N *ᵥ y = 0 := hk
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · refine (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
      have := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hi w) hw)
      have hv : V.ρ w *ᵥ y = y := by simpa [Matrix.sub_mulVec, sub_eq_zero] using this
      refine LinearMap.mem_ker.2 ?_
      show (U.ρ w - 1) *ᵥ (X.val *ᵥ y) = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hXρ, ← Matrix.mulVec_mulVec, hv, sub_self]
    · show U.N *ᵥ (X.val *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, hXN, ← Matrix.mulVec_mulVec, hk', Matrix.mulVec_zero]
  have bwd : ∀ z ∈ U.inertiaInvariantsKerMonodromy, (X⁻¹).val *ᵥ z ∈ V.inertiaInvariantsKerMonodromy := by
    intro z hz
    obtain ⟨hi, hk⟩ := Submodule.mem_inf.1 hz
    have hk' : U.N *ᵥ z = 0 := hk
    have hXN' : V.N * (X⁻¹).val = (X⁻¹).val * U.N := by
      calc V.N * (X⁻¹).val = (X⁻¹).val * X.val * V.N * (X⁻¹).val := by rw [hiX, Matrix.one_mul]
        _ = (X⁻¹).val * (U.N * X.val) * (X⁻¹).val := by rw [hXN]; simp [Matrix.mul_assoc]
        _ = (X⁻¹).val * U.N := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hXi, Matrix.mul_one]
    have hXρ' : ∀ w, V.ρ w * (X⁻¹).val = (X⁻¹).val * U.ρ w := fun w => by
      calc V.ρ w * (X⁻¹).val = (X⁻¹).val * X.val * V.ρ w * (X⁻¹).val := by rw [hiX, Matrix.one_mul]
        _ = (X⁻¹).val * (U.ρ w * X.val) * (X⁻¹).val := by rw [hXρ]; simp [Matrix.mul_assoc]
        _ = (X⁻¹).val * U.ρ w := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hXi, Matrix.mul_one]
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · refine (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
      have := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hi w) hw)
      have hv : U.ρ w *ᵥ z = z := by simpa [Matrix.sub_mulVec, sub_eq_zero] using this
      refine LinearMap.mem_ker.2 ?_
      show (V.ρ w - 1) *ᵥ ((X⁻¹).val *ᵥ z) = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hXρ', ← Matrix.mulVec_mulVec, hv, sub_self]
    · show V.N *ᵥ ((X⁻¹).val *ᵥ z) = 0
      rw [Matrix.mulVec_mulVec, hXN', ← Matrix.mulVec_mulVec, hk', Matrix.mulVec_zero]
  let e : V.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] U.inertiaInvariantsKerMonodromy :=
    { toFun := fun y => ⟨X.val *ᵥ y.1, fwd y.1 y.2⟩
      invFun := fun z => ⟨(X⁻¹).val *ᵥ z.1, bwd z.1 z.2⟩
      map_add' := fun a b => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c a => Subtype.ext (by simp [Matrix.mulVec_smul])
      left_inv := fun y => Subtype.ext (by simp [Matrix.mulVec_mulVec, hiX])
      right_inv := fun z => Subtype.ext (by simp [Matrix.mulVec_mulVec, hXi]) }
  unfold InertiaInvariantFrobeniusRoots
  rw [← LinearEquiv.charpoly_conj e]
  congr 2
  apply LinearMap.ext
  rintro ⟨z, hz⟩
  apply Subtype.ext
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  show X.val *ᵥ (V.ρ Φ *ᵥ ((X⁻¹).val *ᵥ z)) = U.ρ Φ *ᵥ z
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hXρ, Matrix.mul_assoc, hXi, Matrix.mul_one]

theorem iso_refl (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem charpoly_top {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (S : Submodule ℂ (Fin m → ℂ))
    (hS : ∀ y ∈ S, A.mulVecLin y ∈ S) (h : S = ⊤) : (A.mulVecLin.restrict hS).charpoly = A.charpoly := by
  subst h
  rw [← Matrix.charpoly_toLin', ← LinearEquiv.charpoly_conj (Submodule.topEquiv (R := ℂ) (M := Fin m → ℂ)).symm]
  congr 1

theorem RF_eq_charpoly_roots_of_unramified {U : WD x n} (hU : U.Unr) (Φ : x.W) : InertiaInvariantFrobeniusRoots U Φ = (U.ρ Φ).charpoly.roots := by
  have htop : U.inertiaInvariantsKerMonodromy = ⊤ := by
    unfold WD.inertiaInvariantsKerMonodromy
    rw [hU.2, hU.1]
    ext y; simp
  unfold InertiaInvariantFrobeniusRoots
  exact congrArg Polynomial.roots (charpoly_top _ _ _ htop)
end wd

end ArtinGaloisProofs.a12_b41
