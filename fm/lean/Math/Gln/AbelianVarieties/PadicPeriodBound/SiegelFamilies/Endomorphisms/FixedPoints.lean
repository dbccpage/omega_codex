import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace B
variable {g : ℕ} {Ω : Mat ℂ g}

theorem tr_neg (y : Vr g) (F) : tr (-y) (tr y F) = F := by
  rw [tr_tr, symplecticForm_neg_right, symplecticForm_self₄, neg_add_cancel, translate_zero₂]; simp [expTwoPiI_zero]

theorem int_of (y : Vr g) (h : ∀ l, ee (RealAlternatingForm y (zr l)) = 1) : ∃ l, y = zr l := by
  have : ∀ i, ∃ k : ℤ, y i = k := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨k, hk⟩ := exists_int_of_exp_two_pi_I_eq_one (h (Fin.append 0 (Pi.single j 1)))
      refine ⟨k, ?_⟩
      simpa [symplecticForm_eq_dotProduct_sub, fs, sn, zr, dotProduct, Pi.single_apply, -Fin.natAdd_eq_addNat] using hk
    · obtain ⟨k, hk⟩ := exists_int_of_exp_two_pi_I_eq_one (h (Fin.append (Pi.single j (-1)) 0))
      refine ⟨k, ?_⟩
      simpa [symplecticForm_eq_dotProduct_sub, fs, sn, zr, dotProduct, Pi.single_apply, -Fin.natAdd_eq_addNat] using hk
  choose l hl using this
  exact ⟨l, funext hl⟩

theorem free1 (hF : Facts g) (h : Sieg Ω) {y : Vr g} {k : ℂ} (e : tr y (thetaConstantWithChar Ω) = k • thetaConstantWithChar Ω) {u} (hu : Sieg u) :
    tr y (thetaConstantWithChar u) = k • thetaConstantWithChar u := by
  have n := theta_ne_zero_of_siegel hF h
  have k0 : k ≠ 0 := fun z => n (by rw [← tr_neg y (thetaConstantWithChar Ω), e, z, zero_smul, translate_zero_function])
  obtain ⟨l, rfl⟩ := int_of y fun l => by
    have := AH.translate_translate_comm (zr l) y (thetaConstantWithChar Ω)
    rw [hF.per Ω h, translate_smul₂, e, translate_smul₂, hF.per Ω h, smul_comm k] at this
    exact (smul_left_injective ℂ (smul_ne_zero (zpow_ne_zero _ (by norm_num)) (smul_ne_zero k0 n)) ((one_smul _ _).trans this)).symm
  rw [hF.per Ω h] at e
  rw [hF.per u hu, smul_left_injective ℂ n e]

theorem free2 (hF : Facts g) (h : Sieg Ω) {y z : Vr g} (e : tr y (thetaConstantWithChar Ω) = tr z (thetaConstantWithChar Ω)) {u} (hu : Sieg u) :
    tr y (thetaConstantWithChar u) = tr z (thetaConstantWithChar u) := by
  have a := congrArg (tr (-z)) e
  rw [tr_neg, tr_tr] at a
  have b := free1 hF h ((eq_inv_smul_iff₀ (exp_two_pi_I_ne_zero _)).2 a) hu
  rw [eq_inv_smul_iff₀ (exp_two_pi_I_ne_zero _), ← tr_tr] at b
  have c := tr_neg (-z) (tr y (thetaConstantWithChar u))
  rw [← c, b, neg_neg]
end B
open B

theorem fixRow_of (hS : Stk) : FixRow := by
  intro g U Ω u A a hU hA e Ω' u' A' hA'
  have hF := (hS.facts g).toFacts
  have s := AH.isSymplectic_intCast hU
  obtain ⟨h, hh⟩ := AH.theta_symplectic_eq_smul_half_translate hF hU
  obtain ⟨c, c0, ec⟩ := hh _ _ _ hA
  obtain ⟨c', c0', ec'⟩ := hh _ _ _ hA'
  have e1 : ∀ β, X0 u β = a • fun x => X0 Ω β (qr (zq U) *ᵥ x) := fun β => funext fun x => congrFun (e x) β
  have e0 := e1 0
  rw [thetaChar_zero_eq_theta, thetaChar_zero_eq_theta] at e0
  have a0 : a ≠ 0 := fun z => theta_ne_zero_of_siegel hF hA.2.1 (by rw [e0, z, zero_smul])
  have e2 : tr (rr 2 h) (thetaConstantWithChar u) = (a * c)⁻¹ • thetaConstantWithChar u := by
    rw [eq_inv_smul_iff₀ (mul_ne_zero a0 c0), mul_smul, ← ec, ← e0]
  rw [free1 hF hA.2.1 e2 hA'.2.1, smul_smul] at ec'
  refine ⟨(c' * (a * c)⁻¹)⁻¹, ?_⟩
  rw [eq_inv_smul_iff₀ (mul_ne_zero c0' (inv_ne_zero (mul_ne_zero a0 c0)))]
  funext β
  have e3 : tr (qr (zq U) *ᵥ ch β) (thetaConstantWithChar Ω) = tr (ch β) (thetaConstantWithChar Ω) := by
    have := e1 β
    rw [X0, e0, translate_smul₂, AH.translate_comp_symplectic_mulVec s] at this
    funext x
    simpa [AH.symplectic_mul_inv₂ s, X0] using congrFun (smul_right_injective _ a0 this) ((qr (zq U))⁻¹ *ᵥ x)
  have e4 := congrFun (free2 hF hA.1 e3 hA'.1) 0
  simp only [tr, symplecticForm_zero_right, zero_div, expTwoPiI_zero, one_mul, zero_add] at e4
  exact (congrFun ec' (ch β)).symm.trans e4

end MumfordTateTateForms.LG.LevelRing
