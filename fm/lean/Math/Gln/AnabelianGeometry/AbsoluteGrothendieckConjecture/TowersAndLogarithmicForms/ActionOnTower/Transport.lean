import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Defs

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem galoisComponent_mul₂ (f g : ArithSemidirectProduct₂ A) : galoisComponent₂ (f * g) = galoisComponent₂ f * galoisComponent₂ g := by
  simp [galoisComponent₂]

theorem galoisComponent_inv₄ (f : ArithSemidirectProduct₂ A) : galoisComponent₂ f⁻¹ = (galoisComponent₂ f)⁻¹ := by
  simp [galoisComponent₂]

theorem galoisComponent_one₂ : galoisComponent₂ (1 : ArithSemidirectProduct₂ A) = 1 := by
  simp [galoisComponent₂]

theorem e3_smul_mul (σ τ : padicAbsGaloisGroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • τ • x :=
  @mul_smul (padicAbsGaloisGroup p) ℂ_[p] _ (instMulSemiringActionAbsGaloisPadicComplex (p := p)).toMulAction.toSemigroupAction σ τ x

theorem e3_smul_one (x : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • x = x :=
  @one_smul (padicAbsGaloisGroup p) ℂ_[p] _ (instMulSemiringActionAbsGaloisPadicComplex (p := p)).toMulAction x

theorem galois_smul_mul_padicComplex (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  @smul_mul' (padicAbsGaloisGroup p) ℂ_[p] _ _ (instMulSemiringActionAbsGaloisPadicComplex (p := p)).toMulDistribMulAction σ x y

theorem e3_chi_mul (σ τ : padicAbsGaloisGroup p) : chi p (σ * τ) = chi p σ * chi p τ := by
  simp [chi, map_mul]

theorem e3_chi_one : chi p (1 : padicAbsGaloisGroup p) = 1 := by
  simp [chi]

theorem e3_smul_chi (σ τ : padicAbsGaloisGroup p) : σ • chi p τ = chi p τ := by
  unfold chi GaussFieldAbelConverse.zc
  simp only [RingHom.coe_comp, Function.comp_apply]
  exact padicAbsGalois_smul_algebraMap σ _

theorem e3_tr_mul (f g : ArithSemidirectProduct₂ A) (w : X.F → ℂ_[p]) : e3_tr (f * g) w = e3_tr f (e3_tr g w) := by
  funext v
  simp only [e3_tr, mul_inv_rev, kernelConj_mul, galoisComponent_mul₂, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (galoisComponent₂ f) (chi p (galoisComponent₂ g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one (w : X.F → ℂ_[p]) : e3_tr (1 : ArithSemidirectProduct₂ A) w = w := by
  funext v
  simp only [e3_tr, inv_one, kernelConj_one, galoisComponent_one₂, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv (f : ArithSemidirectProduct₂ A) (w : X.F → ℂ_[p]) : e3_tr f⁻¹ (e3_tr f w) = w := by
  rw [← e3_tr_mul, inv_mul_cancel, e3_tr_one]

theorem transport_transport_inv (f : ArithSemidirectProduct₂ A) (w : X.F → ℂ_[p]) : e3_tr f (e3_tr f⁻¹ w) = w := by
  rw [← e3_tr_mul, mul_inv_cancel, e3_tr_one]

theorem conjugateSubgroup_inv_conjugateSubgroup₂ (f : ArithSemidirectProduct₂ A) (V : Subgroup X.F) : conjugateSubgroup₄ f⁻¹ (conjugateSubgroup₄ f V) = V := by
  rw [← conjugateSubgroup_mul₂, inv_mul_cancel, conjugateSubgroup_one₂]

theorem conjugateSubgroup_conjugateSubgroup_inv₂ (f : ArithSemidirectProduct₂ A) (V : Subgroup X.F) : conjugateSubgroup₄ f (conjugateSubgroup₄ f⁻¹ V) = V := by
  rw [← conjugateSubgroup_mul₂, mul_inv_cancel, conjugateSubgroup_one₂]

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
