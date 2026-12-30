import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.EpsilonShift
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open LocalCorrespondence
open scoped Matrix

section lin
variable {M : Type} [AddCommGroup M] [Module ℂ M]

lemma det_restrict_conj (e : M ≃ₗ[ℂ] M) (f g : M →ₗ[ℂ] M) (hfg : ∀ a, g (e a) = e (f a))
    (S : Submodule ℂ M) (hS : ∀ a ∈ S, f a ∈ S) (hS' : ∀ a ∈ S.map (e : M →ₗ[ℂ] M), g a ∈ S.map (e : M →ₗ[ℂ] M)) :
    LinearMap.det (g.restrict hS') = LinearMap.det (f.restrict hS) := by
  have key : g.restrict hS' = ((e.submoduleMap S : S ≃ₗ[ℂ] _) : S →ₗ[ℂ] _) ∘ₗ f.restrict hS ∘ₗ
      ((e.submoduleMap S).symm : _ →ₗ[ℂ] S) := by
    ext ⟨y, hy⟩
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hy
    have h1 : (e.submoduleMap S).symm ⟨e a, hy⟩ = ⟨a, ha⟩ := by
      apply (e.submoduleMap S).injective
      simp only [LinearEquiv.apply_symm_apply]
      rfl
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h1]
    simp [LinearMap.restrict_apply, hfg, LinearEquiv.submoduleMap]
    rfl
  rw [key, LinearMap.det_conj]
end lin

variable {x : LF} {n : ℕ}

def eX (X : GL (Fin n) ℂ) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofLinear X.val.mulVecLin (X⁻¹).val.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mulVecLin_one])

lemma eX_apply (X : GL (Fin n) ℂ) (a : Fin n → ℂ) : eX X a = X.val *ᵥ a := rfl

lemma conj_apply (X : GL (Fin n) ℂ) (A A' : Mat n) (h : A' * X.val = X.val * A) (a : Fin n → ℂ) :
    A' *ᵥ (X.val *ᵥ a) = X.val *ᵥ (A *ᵥ a) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]

lemma detOn_conj (X : GL (Fin n) ℂ) (A A' : Mat n) (h : A' * X.val = X.val * A) (S : Submodule ℂ (Fin n → ℂ)) :
    detOn A' (S.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))) = detOn A S := by
  unfold detOn
  by_cases hS : ∀ a ∈ S, A.mulVecLin a ∈ S
  · have hS' : ∀ a ∈ S.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
        A'.mulVecLin a ∈ S.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 ha
      refine Submodule.mem_map.2 ⟨A *ᵥ b, hS b hb, ?_⟩
      simp only [LinearEquiv.coe_coe, eX_apply, Matrix.mulVecLin_apply]
      exact (conj_apply X A A' h b).symm
    rw [dif_pos hS, dif_pos hS']
    exact det_restrict_conj (eX X) A.mulVecLin A'.mulVecLin (fun a => conj_apply X A A' h a) S hS hS'
  · have hS' : ¬ ∀ a ∈ S.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
        A'.mulVecLin a ∈ S.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
      intro H
      apply hS
      intro b hb
      have := H (X.val *ᵥ b) (Submodule.mem_map.2 ⟨b, hb, rfl⟩)
      simp only [Matrix.mulVecLin_apply, conj_apply X A A' h b] at this
      obtain ⟨c, hc, hce⟩ := Submodule.mem_map.1 this
      have : c = A *ᵥ b := (eX X).injective (by simpa [eX_apply] using hce)
      simpa [this] using hc
    rw [dif_neg hS, dif_neg hS']

lemma mem_map_eX (X : GL (Fin n) ℂ) (S : Submodule ℂ (Fin n → ℂ)) (a : Fin n → ℂ) :
    a ∈ S.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ↔ (X⁻¹).val *ᵥ a ∈ S :=
  Submodule.mem_map_equiv S

lemma inv_val_mul (X : GL (Fin n) ℂ) : (X⁻¹).val * X.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma val_mul_inv (X : GL (Fin n) ℂ) : X.val * (X⁻¹).val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

lemma conj_inv_apply (X : GL (Fin n) ℂ) (A A' : Mat n) (h : A' * X.val = X.val * A) (a : Fin n → ℂ) :
    A *ᵥ ((X⁻¹).val *ᵥ a) = (X⁻¹).val *ᵥ (A' *ᵥ a) := by
  have h2 : A * (X⁻¹).val = (X⁻¹).val * A' := by
    calc A * (X⁻¹).val = (X⁻¹).val * (X.val * A) * (X⁻¹).val := by
          rw [← Matrix.mul_assoc, inv_val_mul, Matrix.one_mul]
      _ = (X⁻¹).val * A' := by rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec]

lemma mulVec_inj (X : GL (Fin n) ℂ) {a b : Fin n → ℂ} (h : (X⁻¹).val *ᵥ a = (X⁻¹).val *ᵥ b) : a = b := by
  have := congrArg (fun c => X.val *ᵥ c) h
  simpa [Matrix.mulVec_mulVec, val_mul_inv] using this

lemma fix_map (X : GL (Fin n) ℂ) (A A' : Mat n) (h : A' * X.val = X.val * A) (a : Fin n → ℂ) :
    A' *ᵥ a = a ↔ A *ᵥ ((X⁻¹).val *ᵥ a) = (X⁻¹).val *ᵥ a := by
  rw [conj_inv_apply X A A' h]
  exact ⟨fun e => by rw [e], fun e => mulVec_inj X e⟩

lemma mem_inv (V : WD x n) (a : Fin n → ℂ) : a ∈ V.inv ↔ ∀ w : x.W, LF.deg w = 0 → V.ρ w *ᵥ a = a := by
  simp [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma iso_inv {V U : WD x n} (X : GL (Fin n) ℂ) (hρ : ∀ w, U.ρ w * X.val = X.val * V.ρ w) :
    U.inv = V.inv.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
  ext a
  rw [mem_map_eX, mem_inv, mem_inv]
  exact forall_congr' fun w => imp_congr_right fun _ => fix_map X _ _ (hρ w) a

lemma monodromyInvariants_eq_map_of_intertwiner {V U : WD x n} (X : GL (Fin n) ℂ) (hN : U.N * X.val = X.val * V.N)
    (hρ : ∀ w, U.ρ w * X.val = X.val * V.ρ w) :
    U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
  ext a
  rw [mem_map_eX]
  unfold WD.inertiaInvariantsKerMonodromy
  rw [Submodule.mem_inf, Submodule.mem_inf, iso_inv X hρ, mem_map_eX, LinearMap.mem_ker, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, conj_inv_apply X V.N U.N hN]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, Matrix.mulVec_zero]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, mulVec_inj X (by rw [h2, Matrix.mulVec_zero])⟩

lemma conj_affine (X : GL (Fin n) ℂ) (A A' : Mat n) (h : A' * X.val = X.val * A) (c d : ℂ) :
    (c • (1 : Mat n) + d • A') * X.val = X.val * (c • 1 + d • A) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, h,
    Matrix.one_mul, Matrix.mul_one]

lemma inverse_lFactor_eq_of_iso {V U : WD x n} (h : V.Iso U) (Φ : x.W) (s : ℂ) : U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s := by
  obtain ⟨X, hN, hρ⟩ := h
  unfold WD.WeilDeligneLFactorInv
  rw [monodromyInvariants_eq_map_of_intertwiner X hN hρ]
  have e : ∀ A : Mat n, (1 : Mat n) - (x.q : ℂ) ^ (-s) • A = (1 : ℂ) • (1 : Mat n) + (-(x.q : ℂ) ^ (-s)) • A := by
    intro A; rw [one_smul, neg_smul, sub_eq_add_neg]
  rw [e, e]
  exact detOn_conj X _ _ (conj_affine X _ _ (hρ Φ) _ _) _

lemma iso_tr {V U : WD x n} (h : V.Iso U) : U.tr = V.tr := by
  obtain ⟨X, -, hρ⟩ := h
  funext w
  have : U.ρ w = X.val * V.ρ w * (X⁻¹).val := by
    rw [← hρ w, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
  simp only [WD.tr, this, Matrix.trace_mul_cycle, inv_val_mul, Matrix.one_mul]

lemma iso_eps {V U : WD x n} (h : V.Iso U) (ε : EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    U.eps ε Φ ψ s = V.eps ε Φ ψ s := by
  have htr := iso_tr h
  obtain ⟨X, hN, hρ⟩ := h
  unfold WD.eps
  rw [htr, iso_inv X hρ, monodromyInvariants_eq_map_of_intertwiner X hN hρ]
  have e : ∀ A : Mat n, -(x.q : ℂ) ^ (-s) • A = (0 : ℂ) • (1 : Mat n) + (-(x.q : ℂ) ^ (-s)) • A := by
    intro A; rw [zero_smul, zero_add]
  rw [e (U.ρ Φ), e (V.ρ Φ), detOn_conj X _ _ (conj_affine X _ _ (hρ Φ) _ _),
    detOn_conj X _ _ (conj_affine X _ _ (hρ Φ) _ _)]

end ArtinGaloisProofs.LocalFactorComparisonTwist
