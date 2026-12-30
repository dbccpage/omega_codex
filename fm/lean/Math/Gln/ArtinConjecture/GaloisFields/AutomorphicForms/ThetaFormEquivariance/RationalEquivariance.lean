import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormEquivariance.PointwiseSum
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.AlternatingMapIntegrals
open ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma rho_false_eq_ten (g : GL (Fin N) K) : X.ρ false g = X.tensorRepMatrix fun σ => g.val.map σ := by simp [Setup.ρ]

def rhoContinuousLinearEquiv (g : GL (Fin N) K) : (X.δ → ℂ) ≃L[ℂ] (X.δ → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinear (Matrix.mulVecLin (X.ρ false g))
    (Matrix.mulVecLin (X.tensorRepMatrix fun σ => (g⁻¹).val.map σ))
    (by rw [← Matrix.mulVecLin_mul, rho_false_eq_ten, ten_map_mul_ten_map_inv, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, rho_false_eq_ten, ten_map_inv_mul_ten_map, Matrix.mulVecLin_one]))

lemma rhoContinuousLinearEquiv_apply (g : GL (Fin N) K) (v : X.δ → ℂ) : rhoContinuousLinearEquiv X g v = X.ρ false g *ᵥ v := rfl

lemma Fl_act_left {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) (g l : GL (Fin N) K)
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    ThetaTermMultilinear X (X.act g x) y (g * l) β (fun j => (X.act g (w j).1, (w j).2)) = X.ρ false g *ᵥ ThetaTermMultilinear X x y l β w := by
  have hdet := det_right X (fun i σ => X.du x y l (w (.inl i)) σ) (fun σ => (g⁻¹).val.map σ.1)
  have hps : (∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ N) * ∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ (-(N : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (det_map_ne g⁻¹ σ.1))]
  rw [Fl_eq_det_smul_mulVec, Fl_eq_det_smul_mulVec]
  simp only [du_act_left, hdet, Q_mv1 X hx hy, rho_false_eq_ten]
  rw [Matrix.smul_mulVec, smul_smul, mul_assoc, hps, mul_one, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

lemma Al_act_left {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) (g l : GL (Fin N) K)
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    ThetaTermAlternation X (X.act g x) y (g * l) β (fun j => (X.act g (w j).1, (w j).2)) = X.ρ false g *ᵥ ThetaTermAlternation X x y l β w := by
  rw [Al_eq_sum_sign_smul_Fl, Al_eq_sum_sign_smul_Fl, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.mulVec_smul, ← Fl_act_left X hx hy g l β]

lemma act_zero (g : GL (Fin N) K) : X.act g 0 = 0 := (ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g).map_zero

lemma gv_act (g : GL (Fin N) K) (v : Fin X.q → X.H) :
    gv X (fun i => X.act g (v i)) = fun j => (X.act g (gv X v j).1, (gv X v j).2) := by
  funext j
  cases j with
  | inl i => simp [gv, act_zero]
  | inr i => simp [gv]

lemma sc_mv1 (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x y : X.H) (g l : GL (Fin N) K) :
    sc X φ (iK K N g * a) a' (X.act g x) y (g * l) = sc X φ a a' x y l := by
  have hφ' : (iK K N g * a)⁻¹ * iK K N (g * l) * a' = a⁻¹ * iK K N l * a' := by
    simp only [map_mul]; group
  have htr : ∀ σ : X.Φ, (X.u (X.act g x) y (g * l) σ * (g * l).val.map σ.1).trace =
      (X.u x y l σ * l.val.map σ.1).trace := fun σ => by
    rw [u_mv1, map_mul', Matrix.mul_assoc, hii]
  simp only [sc, hφ', htr]

lemma omI_mv (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) {x : X.H} (hx : x ∈ X.cone) (g : GL (Fin N) K)
    (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) {z : X.Z} (hz : z.1 ∈ X.cone) :
    omI X φ η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) z = X.ρ false g *ᵥ omI X φ η x a v z := by
  rw [omI_eq, omI_eq, ← (Equiv.mulLeft g).tsum_eq]
  simp only [Equiv.coe_mulLeft, sc_mv1, gv_act, Al_act_left X hx hz]
  simp only [← rhoContinuousLinearEquiv_apply, ← (rhoContinuousLinearEquiv X g).map_smul]
  rw [← (rhoContinuousLinearEquiv X g).map_tsum, ← (rhoContinuousLinearEquiv X g).map_smul]

theorem omegaIntegral_equivariant (D : Set X.Z) (hD : X.IsStrictFundamentalDomain D) (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (g : GL (Fin N) K)
    {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) :
    ∫ z in D, omI X φ η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) z ∂X.μ =
      X.ρ false g *ᵥ ∫ z in D, omI X φ η x a v z ∂X.μ := by
  rw [setIntegral_congr_fun hD.1 fun z hz => omI_mv X φ η hx g a v (hD.2.1 z hz)]
  exact (rhoContinuousLinearEquiv X g).integral_comp_comm _

end ArtinGaloisProofs.AlternatingMapIntegrals
