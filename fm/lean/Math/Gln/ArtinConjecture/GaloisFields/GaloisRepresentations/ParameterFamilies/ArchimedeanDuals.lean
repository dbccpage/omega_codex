import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ArchimedeanClasses
set_option autoImplicit false
open NumberField Complex
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.ParameterFamilyRepresentations
open ArtinGalois.Par (HasRealParameter₂ HasComplexParameter₂ RealParameter₄ ComplexParameter₅)
open ArchimedeanWeilGroup (Cls trR trC InC InJ)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis
open ArchimedeanLanglandsParameter (W IsOrderedWeightBasis complexQuasiCharacter)

section wd
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem iso_symm {V U : LocalCorrespondence.WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hr⟩ := h
  have k : ∀ A B : LocalCorrespondence.Mat n, B * X.val = X.val * A → A * (X⁻¹).val = (X⁻¹).val * B := fun A B e =>
    (Units.inv_mul_eq_iff_eq_mul X |>.2 (by rw [← mul_assoc, ← e, mul_assoc, Units.mul_inv, mul_one])).symm
  exact ⟨X⁻¹, k _ _ hN, fun w => k _ _ (hr w)⟩

theorem iso_trans {V U T : LocalCorrespondence.WD x n} (h : V.Iso U) (g : U.Iso T) : V.Iso T := by
  obtain ⟨X, hN, hr⟩ := h
  obtain ⟨Y, gN, gr⟩ := g
  have k : ∀ A B C : LocalCorrespondence.Mat n, B * X.val = X.val * A → C * Y.val = Y.val * B → C * (Y * X).val = (Y * X).val * A :=
    fun A B C e f => by rw [Units.val_mul, ← mul_assoc, f, mul_assoc, e, mul_assoc]
  exact ⟨Y * X, k _ _ _ hN gN, fun w => k _ _ _ (hr w) (gr w)⟩

theorem iso_refl (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem dual_iso {V V' U U' : LocalCorrespondence.WD x n} (hV : V.Iso V') (hU : U.Iso U') (h : V.IsDual U) : V'.IsDual U' := by
  obtain ⟨X, hN, hr⟩ := iso_symm hV
  obtain ⟨Y, gN, gr⟩ := iso_symm hU
  obtain ⟨B, bN, br⟩ := h
  let T : GL (Fin n) ℂ := ⟨X.val.transpose, (X⁻¹).val.transpose,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  refine ⟨T * B * Y, ?_, fun w => ?_⟩
  · simp only [Units.val_mul, T]
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, ← hN, Matrix.transpose_mul, mul_assoc _ V.N.transpose, bN,
      mul_assoc _ Y.val, ← gN]
    simp [mul_assoc]
  · simp only [Units.val_mul, T]
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, ← hr w, Matrix.transpose_mul, mul_assoc _ Y.val, ← gr w]
    conv_rhs => rw [← br w]
    simp [mul_assoc]

theorem isTensor_congr_iso {V V' : LocalCorrespondence.WD x n} {W₀ W₁ : LocalCorrespondence.WD x m} {U : LocalCorrespondence.WD x l} (hV : V.Iso V') (hW : W₀.Iso W₁)
    (h : V.IsTensorProductWD W₀ U) : V'.IsTensorProductWD W₁ U := by
  obtain ⟨X, hN, hr⟩ := iso_symm hV
  obtain ⟨Y, gN, gr⟩ := iso_symm hW
  obtain ⟨el, t, ht, ho⟩ := h
  refine ⟨el, t.compl₁₂ X.val.mulVecLin Y.val.mulVecLin, ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · refine (congrArg _ (Set.ext fun c => ⟨?_, ?_⟩)).trans ht
    · rintro ⟨a, b, rfl⟩
      exact ⟨X.val.mulVec a, Y.val.mulVec b, rfl⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨(X⁻¹).val.mulVec a, (Y⁻¹).val.mulVec b, ?_⟩
      simp [LinearMap.compl₁₂_apply]
  · simp only [LinearMap.compl₁₂_apply, Matrix.mulVecLin_apply, (ho _ _).1, Matrix.mulVec_mulVec, hN, gN]
  · simp only [LinearMap.compl₁₂_apply, Matrix.mulVecLin_apply, (ho _ _).2 w, Matrix.mulVec_mulVec, hr w, gr w]
end wd

theorem complexCharacter_inv₃ (l : ℤ) (u z : ℂ) : complexQuasiCharacter l u z⁻¹ = complexQuasiCharacter (-l) (-u) z := by
  unfold ArchimedeanLanglandsParameter.complexQuasiCharacter
  have e : z⁻¹ / ((‖z‖ : ℂ))⁻¹ = (z / (‖z‖ : ℂ))⁻¹ := by simp [div_eq_mul_inv, mul_comm]
  rw [norm_inv, ofReal_inv, e, zpow_neg, inv_zpow,
    Complex.inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_pos.ne), ← cpow_neg, mul_neg]

theorem inComplex_inv {x : ℍˣ} (h : InC x) : InC x⁻¹ := by
  obtain ⟨z, rfl, -⟩ := exists_eq_complexUnitToQuat_of_inC h
  rw [← map_inv]
  exact inC_complexUnitToQuat _

theorem traceComplex_inv_eq_dual (P : ComplexParameter₅) {x : ℍˣ} (h : InC x) : trC P x⁻¹ = trC (ArtinGalois.Par.dualComplex P) x := by
  obtain ⟨z, rfl, -⟩ := exists_eq_complexUnitToQuat_of_inC h
  have c : ∀ y : ℂˣ, trC P (complexUnitToQuat y) = (P.map fun a => complexQuasiCharacter a.1 a.2 y).sum := fun y => by
    simp only [trC, complexUnitToQuat_val]; simp
  rw [← map_inv, c]
  simp only [trC, ArtinGalois.Par.dualComplex, Multiset.map_map, complexUnitToQuat_val]
  simp [complexCharacter_inv₃]

theorem res_dual (P : RealParameter₄) : AutomorphicRepresentationsGL.restrictRealParameterToComplex (ArtinGalois.Par.dualReal P) = ArtinGalois.Par.dualComplex (AutomorphicRepresentationsGL.restrictRealParameterToComplex P) := by
  unfold ArtinGalois.Par.dualReal SymmetricPowerDeduction.Loc.dualP AutomorphicRepresentationsGL.restrictRealParameterToComplex ArtinGalois.Par.dualComplex
  rw [Multiset.map_bind]
  refine (Multiset.bind_map P _ _).trans (Multiset.bind_congr fun a _ => ?_)
  rcases a with ⟨⟨e, t⟩ | ⟨k, t⟩, y⟩
  · simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual]; ring
  · simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual]
    ring_nf
    exact Multiset.pair_comm _ _

theorem traceReal_inv_eq_dual (P : RealParameter₄) (x : ℍˣ) : trR P x⁻¹ = trR (ArtinGalois.Par.dualReal P) x := by
  by_cases h : InC x
  · rw [trR, trR, if_pos h, if_pos (inComplex_inv h), res_dual, traceComplex_inv_eq_dual _ h]
  · have h' : ¬ InC x⁻¹ := fun t => h (inv_inv x ▸ inComplex_inv t)
    rw [ArchimedeanWeilGroup.ParameterTraces₂.realTrace_of_not_inC h, ArchimedeanWeilGroup.ParameterTraces₂.realTrace_of_not_inC h', ArtinGalois.Par.dualReal]
    refine Eq.trans ?_ (congrArg Multiset.sum (Multiset.map_map (ArchimedeanWeilGroup.ParameterTraces₂.traceOnJCoset ‖x.val‖)
      (fun a : SymmetricPowerDeduction.RI × ℝ => ((WeilDeligneTheory.locR.dual a.1 : SymmetricPowerDeduction.RI), -a.2)) P)).symm
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    rcases a with ⟨⟨e, t⟩ | ⟨k, t⟩, y⟩
    · simp only [Function.comp, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual, ArchimedeanWeilGroup.ParameterTraces₂.gJ_inl_eq]
      rw [Units.val_inv_eq_inv_val, norm_inv, ofReal_inv,
        Complex.inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_pos.ne), ← cpow_neg]
      refine Eq.trans ?_ (ArchimedeanWeilGroup.ParameterTraces₂.gJ_inl_eq ‖x.val‖ e (-t) (-y)).symm
      push_cast
      ring_nf
    · simp [Function.comp, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual, ArchimedeanWeilGroup.ParameterTraces₂.traceOnJCoset]

theorem cls_dual {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} {a : Representation ℂ (W τ) (Fin n → ℂ)} {c c' : ℍˣ → ℂ}
    (h : Cls a c) (e : ∀ x ∈ W τ, c x⁻¹ = c' x) : Cls a.dual c' := by
  obtain ⟨ι, _, b, l, u, hb⟩ := h.1
  refine ⟨⟨ι, inferInstance, b.dualBasis, fun i => -l i, fun i => -u i, fun x z i hx => ?_⟩, fun x => ?_⟩
  · refine b.ext fun k => ?_
    have hv : (x⁻¹ : W τ).1.val = ((z⁻¹ : ℂ) : ℍ) := by
      rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, hx]
      exact (map_inv₀ Quaternion.ofComplex z).symm
    rw [Representation.dual_apply]
    simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, hb x⁻¹ _ k hv, map_smul, LinearMap.smul_apply,
      Module.Basis.dualBasis_apply_self, smul_eq_mul, complexCharacter_inv₃]
    split_ifs with q
    · subst q; rfl
    · simp
  · have := Module.Finite.of_basis b
    rw [Representation.dual_apply, LinearMap.trace_transpose']
    exact (h.2 x⁻¹).trans (e x.1 x.2)

end ArtinGaloisProofs.ParameterFamilyRepresentations
end
