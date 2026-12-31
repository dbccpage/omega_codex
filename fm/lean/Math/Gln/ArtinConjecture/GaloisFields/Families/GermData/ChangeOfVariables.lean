import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
import Mathlib.RingTheory.MvPowerSeries.Substitution
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence
open ArtinGalois.Fam ArtinGaloisProofs.F9_germ ArtinSoluble ArtinSoluble.Iwasawa

variable {B : Base} {D : Datum B} {c : Coef B}

theorem mul_units_cont (u : Fin D.r → ℤ_[B.p]) :
    Continuous fun d : Dg D => Multiplicative.ofAdd fun i => u i * (Multiplicative.toAdd d) i := by
  exact continuous_ofAdd.comp (continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_toAdd))

def scale (u : Fin D.r → ℤ_[B.p]ˣ) : Dg D ≃ₜ* Multiplicative (Fin D.r → ℤ_[B.p]) where
  toFun d := Multiplicative.ofAdd fun i => ((u i)⁻¹ : ℤ_[B.p]ˣ) * (Multiplicative.toAdd d) i
  invFun d := Multiplicative.ofAdd fun i => (u i : ℤ_[B.p]) * (Multiplicative.toAdd d) i
  left_inv d := by simp [← mul_assoc]
  right_inv d := by simp [← mul_assoc]
  map_mul' d d' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [mul_add]
  continuous_toFun := mul_units_cont _
  continuous_invFun := mul_units_cont _

theorem scale_symm_single (u : Fin D.r → ℤ_[B.p]ˣ) (i : Fin D.r) :
    (scale u).symm (Multiplicative.ofAdd (Pi.single i 1)) = Multiplicative.ofAdd (Pi.single i (u i : ℤ_[B.p])) := by
  apply Multiplicative.toAdd.injective
  funext k
  show (u k : ℤ_[B.p]) * (Pi.single i 1 : Fin D.r → ℤ_[B.p]) k = _
  rcases eq_or_ne k i with rfl | h
  · simp
  · simp [h]

variable [PComplete B.p c.O]

theorem exists_sub (u : Fin D.r → ℤ_[B.p]ˣ) : ∃ θ : Germ D c →+* Germ D c,
    (∀ a, θ (MvPowerSeries.C a) = MvPowerSeries.C a) ∧
      (∀ f, MvPowerSeries.constantCoeff (θ f) = MvPowerSeries.constantCoeff f) ∧
      ∀ i, θ (sig D c (of c.O (1, Multiplicative.ofAdd (Pi.single i (u i : ℤ_[B.p]))))) = 1 + MvPowerSeries.X i := by
  let F : Iwasawa c.O (Dg D) →+* Germ D c :=
    (MvPowerSeries.map (oEp c)).comp (coords c.O (scale u)).toAlgHom.toRingHom
  let a : Fin D.r → Germ D c := fun i => F (of c.O (Multiplicative.ofAdd (Pi.single i 1))) - 1
  have hcc : ∀ i, MvPowerSeries.constantCoeff (a i) = 0 := fun i => by
    simp [a, F, constantCoeff_coords]
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero hcc
  let θ : Germ D c →+* Germ D c := (MvPowerSeries.substAlgHom ha : Germ D c →ₐ[c.Ep] Germ D c).toRingHom
  have hC : ∀ b, θ (MvPowerSeries.C b) = MvPowerSeries.C b := fun b =>
    (MvPowerSeries.substAlgHom ha).commutes b
  have hX : ∀ i, θ (MvPowerSeries.X i) = a i := fun i => by
    show MvPowerSeries.substAlgHom ha (MvPowerSeries.X i) = a i
    rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha]
  have h0 : ∀ f, MvPowerSeries.constantCoeff (θ f) = MvPowerSeries.constantCoeff f := by
    intro f
    have hk : PowerSeriesVariableIdeal D.r c.Ep ≤ RingHom.ker (MvPowerSeries.constantCoeff.comp θ) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      simpa [hX] using hcc i
    have := hk ((mem_powerSeriesVariableIdeal (f := f - MvPowerSeries.C (MvPowerSeries.constantCoeff f))).2 (by simp))
    simpa [hC, sub_eq_zero] using this
  have hcomp : θ.comp (iwasawaToGerm D c) = F := by
    refine ringHom_ext_basis (ContinuousMulEquiv.refl (Dg D)) (PowerSeriesVariableIdeal D.r c.Ep) (fun i => ?_) (fun o => ?_) (fun i => ?_)
    · rw [mem_powerSeriesVariableIdeal, RingHom.comp_apply, map_sub, h0]
      simp [iwasawaToGerm, coords_of_basis]
    · simp [iwasawaToGerm, F, MvPowerSeries.algebraMap_apply, hC]
    · simp [iwasawaToGerm, hX, a, F]
      rfl
  refine ⟨θ, hC, h0, fun i => ?_⟩
  simp only [sig, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of]
  rw [show (ContinuousMonoidHom.snd (WeightGroup D) (Dg D)) (1, Multiplicative.ofAdd (Pi.single i (u i : ℤ_[B.p]))) =
    Multiplicative.ofAdd (Pi.single i (u i : ℤ_[B.p])) from rfl, ← RingHom.comp_apply, hcomp, ← scale_symm_single]
  simp [F]

end ArtinGaloisProofs.GermDataExistence
