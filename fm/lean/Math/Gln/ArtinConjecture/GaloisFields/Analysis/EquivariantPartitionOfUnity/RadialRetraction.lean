import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WhitneyForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.FundamentalChainIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
set_option autoImplicit false
open NumberField Matrix Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.EquivariantPartitionOfUnity
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def Gam (a : FiniteAdelicGeneralLinear₂ K N) : Set (GL (Fin N) K) := {g | a⁻¹ * iK K N g * a ∈ X.U}

theorem one_mem (a : FiniteAdelicGeneralLinear₂ K N) : (1 : GL (Fin N) K) ∈ Gam X a := by
  simp [Gam, X.U.one_mem]

theorem mul_mem {a : FiniteAdelicGeneralLinear₂ K N} {g h : GL (Fin N) K} (hg : g ∈ Gam X a) (hh : h ∈ Gam X a) : g * h ∈ Gam X a := by
  have e : a⁻¹ * iK K N (g * h) * a = (a⁻¹ * iK K N g * a) * (a⁻¹ * iK K N h * a) := by
    rw [map_mul]; group
  show _ ∈ X.U
  rw [e]; exact X.U.mul_mem hg hh

theorem inv_mem {a : FiniteAdelicGeneralLinear₂ K N} {g : GL (Fin N) K} (hg : g ∈ Gam X a) : g⁻¹ ∈ Gam X a := by
  have e : a⁻¹ * iK K N g⁻¹ * a = (a⁻¹ * iK K N g * a)⁻¹ := by
    rw [map_inv]; group
  show _ ∈ X.U
  rw [e]; exact X.U.inv_mem hg

theorem inv_mem_iff {a : FiniteAdelicGeneralLinear₂ K N} {g : GL (Fin N) K} : g⁻¹ ∈ Gam X a ↔ g ∈ Gam X a :=
  ⟨fun h => by simpa using inv_mem X h, inv_mem X⟩

theorem mul_mem_iff {a : FiniteAdelicGeneralLinear₂ K N} {g h : GL (Fin N) K} (hg : g ∈ Gam X a) : g * h ∈ Gam X a ↔ h ∈ Gam X a :=
  ⟨fun h' => by simpa [← mul_assoc] using mul_mem X (inv_mem X hg) h', mul_mem X hg⟩

theorem dete_act_of_mem_component_group {a : FiniteAdelicGeneralLinear₂ K N} {g : GL (Fin N) K} (hg : g ∈ Gam X a) (x : X.H) :
    X.detProduct₂ (X.act g x) = X.detProduct₂ x := by
  have h1 := ArtinGaloisProofs.z6quo.adet_eq_one_of_mem X hg
  rw [ArtinGaloisProofs.z6quo.adelicDet_mul₄, ArtinGaloisProofs.z6quo.adelicDet_mul₄] at h1
  have h2 : Setup.adet a⁻¹ * Setup.adet a = 1 := by
    rw [← ArtinGaloisProofs.z6quo.adelicDet_mul₄, inv_mul_cancel, ArtinGaloisProofs.z6quo.adet_eq_one_of_mem X X.U.one_mem]
  have h3 : Setup.adet (iK K N g) = 1 := by
    have := ArtinGaloisProofs.z6quo.adelicDet_pos₃ (iK K N g)
    calc Setup.adet (iK K N g) = Setup.adet a⁻¹ * Setup.adet (iK K N g) * Setup.adet a := by
          rw [mul_comm (Setup.adet a⁻¹), mul_assoc, h2, mul_one]
      _ = 1 := h1
  rw [ArtinGaloisProofs.z6quo.adet_iK_eq_inv_abs_norm_det, inv_eq_one] at h3
  rw [ArtinGaloisProofs.CupFundamentalIntegral.detProduct_act, h3, one_mul]

theorem hermitianMatrix_smul_eq_ofReal_smul (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = (r : ℂ) • hm x := by
  ext a b
  simp only [hm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  push_cast; ring

theorem hermitianMatrix_add_eq_add (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b
  simp only [hm, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
  push_cast; ring

theorem hermitianCoords_ofReal_smul (r : ℝ) (m : Matrix (Fin N) (Fin N) ℂ) : un ((r : ℂ) • m) = r • un m := by
  funext a b
  simp [un]; ring

theorem hermitianCoords_map_add (m m' : Matrix (Fin N) (Fin N) ℂ) : un (m + m') = un m + un m' := by
  funext a b
  simp [un]; ring

theorem act_smul (g : GL (Fin N) K) (r : ℝ) (x : X.H) : X.act g (r • x) = r • X.act g x := by
  funext σ
  simp only [Setup.act, Pi.smul_apply]
  rw [hermitianMatrix_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.smul_mul, hermitianCoords_ofReal_smul]

theorem act_add (g : GL (Fin N) K) (x y : X.H) : X.act g (x + y) = X.act g x + X.act g y := by
  funext σ
  simp only [Setup.act, Pi.add_apply]
  rw [hermitianMatrix_add_eq_add, Matrix.mul_add, Matrix.add_mul, hermitianCoords_map_add]

def actContinuousLinear (g : GL (Fin N) K) : X.H →L[ℝ] X.H :=
  LinearMap.toContinuousLinearMap
    { toFun := X.act g, map_add' := act_add X g, map_smul' := fun r x => act_smul X g r x }

theorem actContinuousLinear_apply (g : GL (Fin N) K) (x : X.H) : actContinuousLinear X g x = X.act g x := rfl

theorem act_contDiff (g : GL (Fin N) K) : ContDiff ℝ ∞ (X.act g) := (actContinuousLinear X g).contDiff


theorem contDiff_hermitianMatrix_entry₂ (σ : X.Φ) (a b : Fin N) : ContDiff ℝ ∞ fun x : X.H => hm (x σ) a b := by
  simp only [hm, Matrix.of_apply]
  have h1 : ContDiff ℝ ∞ fun x : X.H => x σ a b := by fun_prop
  have h2 : ContDiff ℝ ∞ fun x : X.H => x σ b a := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp ((h1.add h2).div_const 2)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((h1.sub h2).div_const 2)))

theorem contDiff_detProduct : ContDiff ℝ ∞ fun x : X.H => X.detProduct₂ x := by
  simp only [Setup.detProduct₂]
  refine contDiff_prod fun σ _ => ?_
  refine Complex.reCLM.contDiff.comp ?_
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun τ _ => ?_
  refine ContDiff.const_smul _ ?_
  exact contDiff_prod fun i _ => contDiff_hermitianMatrix_entry₂ X σ _ _

theorem card_Phi_pos : 0 < X.Φ.card := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  by_cases h : σ ∈ X.Φ
  · exact Finset.card_pos.2 ⟨σ, h⟩
  · have hcc : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by ext x; simp
    exact Finset.card_pos.2 ⟨_, (X.typ ((starRingEnd ℂ).comp σ)).2 (by rw [hcc]; exact h)⟩


def kk : ℕ := N * X.Φ.card

theorem radialConstant_pos : 0 < kk X := Nat.mul_pos X.pos (card_Phi_pos X)

def rho (x : X.H) : X.H := (X.detProduct₂ x ^ (-(1 / (kk X : ℝ)))) • x

theorem cone_smul {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) : r • x ∈ X.cone := fun σ => by
  show (hm ((r • x) σ)).PosDef
  rw [Pi.smul_apply, hermitianMatrix_smul_eq_ofReal_smul]
  exact (hx σ).smul (by exact_mod_cast hr)

theorem rho_cone {x : X.H} (hx : x ∈ X.cone) : rho X x ∈ X.cone :=
  cone_smul X (Real.rpow_pos_of_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx) _) hx

theorem rho_smul {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) : rho X (r • x) = rho X x := by
  have hd := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx
  have hk : (kk X : ℝ) ≠ 0 := by exact_mod_cast (radialConstant_pos X).ne'
  simp only [rho, smul_smul]
  congr 1
  rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, Real.mul_rpow (pow_nonneg hr.le _) hd.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le]
  have e : ((N * X.Φ.card : ℕ) : ℝ) * -(1 / (kk X : ℝ)) = -1 := by
    rw [show ((N * X.Φ.card : ℕ) : ℝ) = kk X from rfl]; field_simp
  rw [e, Real.rpow_neg_one, mul_comm (r⁻¹), mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

theorem rho_act {a : FiniteAdelicGeneralLinear₂ K N} {g : GL (Fin N) K} (hg : g ∈ Gam X a) (x : X.H) :
    rho X (X.act g x) = X.act g (rho X x) := by
  simp only [rho, act_smul, dete_act_of_mem_component_group X hg]

theorem contDiffOn_radialRetraction : ContDiffOn ℝ ∞ (rho X) X.cone := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fun y : X.H => X.detProduct₂ y ^ (-(1 / (kk X : ℝ)))) x :=
    (Real.contDiffAt_rpow_const_of_ne (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx).ne').comp x (contDiff_detProduct X).contDiffAt
  exact (h1.smul contDiffAt_id).contDiffWithinAt

theorem rho_cont {x : X.H} (hx : x ∈ X.cone) : ContinuousAt (rho X) x :=
  ((contDiffOn_radialRetraction X).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)).continuousAt

end ArtinGaloisProofs.EquivariantPartitionOfUnity
