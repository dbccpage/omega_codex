import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.RestrictionMaps

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem curveRestriction_ainfDerivation (n : ℕ) (x : S.Ainf) : D.k n (ainfDerivation S n x) = D.ds (D.k n x) := by
  let F : S.Ainf →+ S.PS := (levelRestrictionHom₂ D n).toAddMonoidHom.comp (ainfDerivation S n)
  let H : S.Ainf →+ S.PS := D.ds.toLinearMap.toAddMonoidHom.comp (levelRestrictionHom₂ D n).toAddMonoidHom
  have hFH := ainf_ext S F H (fun a f => ?_) x
  · simpa [F, H, levelRestriction_eq_levelRestrictionHom] using hFH
  show levelRestrictionHom₂ D n (ainfDerivation S n (S.mono a f)) = D.ds (levelRestrictionHom₂ D n (S.mono a f))
  rw [← levelRestriction_eq_levelRestrictionHom, ← levelRestriction_eq_levelRestrictionHom, ainfDerivation_mono, levelRestriction_eq_subst_primePowScaledLog, levelRestriction_eq_subst_primePowScaledLog,
    restriction_Psi_mono, restriction_Psi_mono, curveDerivation_subst D (constantCoeff_primePowScaledLog D n), Finset.sum_eq_single (0 : Fin S.g)]
  · rw [primePowScaledLog, curveDerivation_C_mul, curveDerivation_curveLog, if_pos rfl, mul_one,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_expLin]
    have hlin : S.lin a 0 = S.be a := by simp [W4Base.lin]
    have h2 : C ((p : Cp) ^ n) * (C (S.be a) * f + pderiv (R := Cp) 0 f) * S.expLin (S.lin a) =
        C ((p : Cp) ^ n) * (f * (C (S.lin a 0) * S.expLin (S.lin a)) +
          S.expLin (S.lin a) * pderiv (R := Cp) 0 f) := by
      rw [hlin]; ring
    rw [h2, subst_mul (hasSubst_primePowScaledLog D n), subst_C]
    ring
  · intro j _ hj
    rw [primePowScaledLog, curveDerivation_C_mul, curveDerivation_curveLog, if_neg hj, mul_zero, mul_zero]
  · simp

theorem lin_prime_pow_smul (n : ℕ) (b : padicRationalSpace p S.h) :
    S.lin (((p : ℚ_[p]) ^ n) • b) = fun i => (p : Cp) ^ n * S.lin b i := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, logCoordinates_lin_nsmul]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]

theorem sig_expLin (n : ℕ) (lam : Fin S.g → Cp) :
    subst (primePowScaledLog D n) (S.expLin lam) = subst D.l (S.expLin (fun i => (p : Cp) ^ n * lam i)) :=
  subst_smul_expLin D _ _

theorem curveRestriction_mono_eq_unitSeries (n : ℕ) (a : padicRationalSpace p S.h) :
    D.k n (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1) = D.ua a := by
  have hp : ((p : ℚ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hl := lin_prime_pow_smul (S := S) n (((p : ℚ_[p]) ^ n)⁻¹ • a)
  rw [smul_inv_smul₀ hp] at hl
  rw [levelRestriction_monomial, ← coe_substAlgHom (hasSubst_primePowScaledLog D n), map_one, one_mul, coe_substAlgHom,
    sig_expLin, ← hl]
  rfl

theorem ainfExpMap_eq_zero_of_levelRestriction_eq_zero (n : ℕ) (x : S.Ainf) (h : D.k n x = 0) : ainfExpMap S x = 0 := by
  have h1 : subst D.l (rescale (fun _ : Fin S.g => (p : Cp) ^ n) (ainfExpMap S x)) = 0 :=
    (subst_C_mul_log_eq_subst_rescale D _ _).symm.trans h
  have h2 := congrArg (subst D.li) h1
  rw [subst_curveLogInv_subst_curveLog, ← coe_substAlgHom (hasSubst_curveLogInv D), map_zero] at h2
  have h3 := congrArg (rescale (fun _ : Fin S.g => ((p : Cp) ^ n)⁻¹)) h2
  rw [rescale_rescale, map_zero] at h3
  have hp : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h4 : ((fun _ : Fin S.g => (p : Cp) ^ n) * fun _ : Fin S.g => ((p : Cp) ^ n)⁻¹) = 1 :=
    funext fun _ => mul_inv_cancel₀ hp
  rw [h4, rescale_one] at h3
  exact h3

theorem curveRestrictionProperties_holds : D.RestrictionMapIdentities₂ := fun n =>
  ⟨fun x y => by simp only [levelRestriction_eq_levelRestrictionHom, map_add], fun x y => by simp only [levelRestriction_eq_levelRestrictionHom, map_mul],
    levelRestriction_C D n, fun x => levelRestriction_succ D n x, curveRestriction_ainfDerivation D n, curveRestriction_mono_eq_unitSeries D n, levelRestriction_scaled_X_eq_log D n, constantCoeff_levelRestriction₂ D n,
    ainfExpMap_eq_zero_of_levelRestriction_eq_zero D n⟩

end

end AbsoluteGrothendieck.TiltCurvesLeaf
