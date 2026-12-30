import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.KernelFormLinear
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def congruenceActionLinear (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ a c
    simp only [Setup.act, Pi.add_apply, hmR_add, Matrix.mul_add, Matrix.add_mul, un, Matrix.add_apply,
      Complex.add_re, Complex.add_im]
    ring
  map_smul' r x := by
    funext σ a c
    simp only [Setup.act, Pi.smul_apply, hmR_smul, Matrix.mul_smul, Matrix.smul_mul, un, Matrix.smul_apply,
      RingHom.id_apply, smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

lemma congruenceActionLinear_apply (g : GL (Fin N) K) (x : X.H) : congruenceActionLinear X g x = X.act g x := rfl

lemma act_zero' (g : GL (Fin N) K) : X.act g 0 = 0 := by
  rw [← congruenceActionLinear_apply, map_zero]

section ker
variable (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (h1a : T1a) (h1b : ThetaDecayAtZero) (hP : PullbackHasSum)
  {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
  {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ)

include hφ in
lemma Kt_equivariant (a a' : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K) {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) {x y : X.H}
    (hx : x ∈ X.cone) (hy : y ∈ X.cone) (v' v : X.δ → ℂ) (w : X.ι → X.H × X.H) (l : GL (Fin N) K) :
    KernelSummand₂ X φ (iK K N g * a * u0) a' v' v (X.act g x) y (fun i => (X.act g (w i).1, (w i).2)) (g * l) =
      KernelSummand₂ X φ a a' ((X.tensorRepMatrix fun σ => g.val.map σ)ᵀ *ᵥ v') v x y w l := by
  have hφ' : φ ((iK K N g * a * u0)⁻¹ * iK K N (g * l) * a').val = φ (a⁻¹ * iK K N l * a').val := by
    have e : (iK K N g * a * u0)⁻¹ * iK K N (g * l) * a' = u0⁻¹ * (a⁻¹ * iK K N l * a') := by
      simp only [map_mul]; group
    rw [e, Units.val_mul]; exact (hφ.2.2 u0⁻¹ (X.U.inv_mem hu0) _).2
  have htr : ∀ σ : X.Φ, (X.u (X.act g x) y (g * l) σ * (g * l).val.map σ.1).trace =
      (X.u x y l σ * l.val.map σ.1).trace := fun σ => by
    rw [ArtinGaloisProofs.ThetaIntegralHolomorphy.u_mv1, ArtinGaloisProofs.ThetaIntegralHolomorphy.map_mul', Matrix.mul_assoc, ArtinGaloisProofs.ThetaIntegralHolomorphy.hii]
  have hdet := ArtinGaloisProofs.ThetaIntegralHolomorphy.det_right X (fun i σ => X.du x y l (w i) σ) (fun σ => (g⁻¹).val.map σ.1)
  have hps : (∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ N) * ∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ (-(N : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (ArtinGaloisProofs.ThetaIntegralHolomorphy.det_map_ne g⁻¹ σ.1))]
  simp only [KernelSummand₂, hφ', htr, ArtinGaloisProofs.ThetaIntegralHolomorphy.du_act_left, hdet, ArtinGaloisProofs.ThetaIntegralHolomorphy.Q_mv1 X hx hy]
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, smul_eq_mul]
  linear_combination (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x y l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x y l (w i) j.1 j.2.1 j.2.2).det *
    (((X.tensorRepMatrix fun σ => g.val.map σ)ᵀ *ᵥ v') ⬝ᵥ X.Q x y l *ᵥ v)) * hps

lemma Om_equivariant (a a' : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K) {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) {x0 x : X.H}
    (hx0 : x0 ∈ X.cone) (hx : x ∈ X.cone) (v' v : X.δ → ℂ) (W : Fin (X.q + X.q') → X.H × X.H) :
    PulledBackRayForm X b h1a h1b hP hPol hφ (iK K N g * a * u0) a' v' v (X.act g x0, x) (fun k => (X.act g (W k).1, (W k).2)) =
      PulledBackRayForm X b h1a h1b hP hPol hφ a a' ((X.tensorRepMatrix fun σ => g.val.map σ)ᵀ *ᵥ v') v (x0, x) W := by
  have hgx := ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx0
  rw [Om_eq_integral_tsum_Kt X b h1a h1b hP hPol hφ _ a' v' v hgx hx, Om_eq_integral_tsum_Kt X b h1a h1b hP hPol hφ a a' _ v hx0 hx]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hwr : wr X b (fun k => (X.act g (W k).1, (W k).2)) x r =
      fun i => (X.act g (wr X b W x r i).1, (wr X b W x r i).2) := by
    funext i
    by_cases h : i = radialIndex X b
    · simp only [wr, h, dif_pos, act_zero']
    · simp only [wr, h, dif_neg, not_false_eq_true]
  rw [hwr, ← (Equiv.mulLeft g).tsum_eq]
  congr 1; funext l
  exact Kt_equivariant X hφ a a' g hu0 hx0 (ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hr hx) v' v _ l

end ker
end ArtinGaloisProofs.RayFormClosedness
