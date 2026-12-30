import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisStability
import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.EmbeddingRestriction
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CoefficientSystems.ZariskiDensity
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField
open scoped Classical
open MvPolynomial

namespace ArtinGaloisProofs.rhogam
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison

theorem thGL_involutive {N : ℕ} {R : Type} [CommRing R] (x : GL (Fin N) R) : inverseTransposeHom₄ (inverseTransposeHom₄ x) = x :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem th_val {N : ℕ} {R : Type} [CommRing R] (x : GL (Fin N) R) (a b : Fin N) :
    ((inverseTransposeHom₄ x : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) a b =
      ((x⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) b a := rfl

theorem th_inv_val {N : ℕ} {R : Type} [CommRing R] (x : GL (Fin N) R) (a b : Fin N) :
    (((inverseTransposeHom₄ x)⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) a b = (x : Matrix (Fin N) (Fin N) R) b a := rfl

theorem th_map {N : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : GL (Fin N) R) :
    Matrix.GeneralLinearGroup.map f (inverseTransposeHom₄ y) = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map f y) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [th_val, ← map_inv]; rfl

theorem map_comp' {N : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (g : S →+* T) (y : GL (Fin N) R) : Matrix.GeneralLinearGroup.map (g.comp f) y =
      Matrix.GeneralLinearGroup.map g (Matrix.GeneralLinearGroup.map f y) :=
  Units.ext (Matrix.ext fun _ _ => rfl)

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def TwistOutsideType (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ :=
  fun ι => if Phi D j ι then k ι else inverseTransposeHom₄ (k ι)

theorem Th_Th (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : TwistOutsideType D j (TwistOutsideType D j k) = k := by
  funext ι
  simp only [TwistOutsideType]
  split_ifs
  · rfl
  · exact thGL_involutive _

theorem isRegularOnGLProduct_twistOutsideType (s : (D.K →+* ℂ) → (D.K →+* ℂ)) (x : MatrixCoordinateIndex D.K D.N) :
    IsRegularOnGLProduct (fun k => ent (fun ι => TwistOutsideType D j k (s ι)) x) := by
  by_cases h : Phi D j (s x.1)
  · exact isRegularOnGLProduct_congr (isRegularOnGLProduct_entry (s x.1, x.2.1, x.2.2)) fun k => by simp only [ent, TwistOutsideType, if_pos h]
  · exact isRegularOnGLProduct_congr (isRegularOnGLProduct_inv_entry (s x.1, x.2.2, x.2.1)) fun k => by simp only [ent, TwistOutsideType, if_neg h]; rfl

theorem isRegularOnGLProduct_twistOutsideType_inv (s : (D.K →+* ℂ) → (D.K →+* ℂ)) (x : MatrixCoordinateIndex D.K D.N) :
    IsRegularOnGLProduct (fun k => ent (fun ι => TwistOutsideType D j k (s ι))⁻¹ x) := by
  by_cases h : Phi D j (s x.1)
  · exact isRegularOnGLProduct_congr (isRegularOnGLProduct_inv_entry (s x.1, x.2.1, x.2.2)) fun k => by simp only [ent, TwistOutsideType, Pi.inv_apply, if_pos h]
  · exact isRegularOnGLProduct_congr (isRegularOnGLProduct_entry (s x.1, x.2.2, x.2.1)) fun k => by
      simp only [ent, TwistOutsideType, Pi.inv_apply, if_neg h]; rfl

end ArtinGaloisProofs.rhogam

open ArtinGaloisProofs.rhogam in
theorem ArtinGalois.HarmonicFormComparison.rhoGam_holds : ArtinGalois.HarmonicFormComparison.RhoGam := by
  unfold ArtinGalois.HarmonicFormComparison.RhoGam
  intro B D j U V _ _ σ ρi hext g α Ah J ψ hdat gK a hA k v
  have hgK := hA.1
  have hGal : ArtinGalois.Fam.GalK D g := hdat.1.1
  have hphi := fun ι => ArtinGalois.HarmonicFormComparison.phiGam_holds D j g gK hGal hgK ι
  have hα : ∀ γ, α γ = if g ∈ DworkFamily.St.Gal B.E then Matrix.GeneralLinearGroup.map gK γ
      else ArtinGalois.Fam.inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map gK γ) := by
    intro γ
    split_ifs with hg
    · refine Units.ext (Matrix.ext fun a b => Subtype.ext ?_)
      have h1 := hdat.1.2 γ a b
      rw [if_pos hg] at h1
      rw [h1]; exact (hgK _).symm
    · apply inv_injective
      refine Units.ext (Matrix.ext fun a b => Subtype.ext ?_)
      have h1 := hdat.1.2 γ b a
      rw [if_neg hg] at h1
      rw [th_inv_val, h1]; exact (hgK _).symm
  have htw : ∀ γ : GL (Fin D.N) D.K,
      (fun ι : D.K →+* ℂ => TwistOutsideType D j (fun ι' => Matrix.GeneralLinearGroup.map ι' γ) (ι.comp gK)) =
        TwistOutsideType D j (fun ι' => Matrix.GeneralLinearGroup.map ι' (α γ)) := by
    intro γ
    funext ι
    simp only [TwistOutsideType]
    rw [hα γ, map_comp']
    have hp := hphi ι
    by_cases hg : g ∈ DworkFamily.St.Gal B.E
    · have hp' : ArtinGalois.HarmonicFormComparison.Phi D j (ι.comp gK) ↔ ArtinGalois.HarmonicFormComparison.Phi D j ι := by simpa [hg] using hp
      rw [if_pos hg]
      by_cases hι : ArtinGalois.HarmonicFormComparison.Phi D j ι
      · rw [if_pos (hp'.2 hι), if_pos hι]
      · rw [if_neg (mt hp'.1 hι), if_neg hι]
    · have hp' : ArtinGalois.HarmonicFormComparison.Phi D j (ι.comp gK) ↔ ¬ ArtinGalois.HarmonicFormComparison.Phi D j ι := by simpa [hg] using hp
      rw [if_neg hg]
      by_cases hι : ArtinGalois.HarmonicFormComparison.Phi D j ι
      · rw [if_neg (fun h => hp'.1 h hι), if_pos hι, th_map]
      · rw [if_pos (hp'.2 hι), if_neg hι, th_map, thGL_involutive]
  have hK : ∀ γ : GL (Fin D.N) D.K,
      J (ρi (fun ι => TwistOutsideType D j (fun ι' => Matrix.GeneralLinearGroup.map ι' γ) (ι.comp gK)) v) =
        ρi (TwistOutsideType D j (fun ι' => Matrix.GeneralLinearGroup.map ι' γ)) (J v) := by
    intro γ
    rw [htw γ]
    have e1 : σ (α γ) = ρi (TwistOutsideType D j (fun ι' => Matrix.GeneralLinearGroup.map ι' (α γ))) := hext.1 (α γ)
    have e2 : σ γ = ρi (TwistOutsideType D j (fun ι' => Matrix.GeneralLinearGroup.map ι' γ)) := hext.1 γ
    have e3 := hdat.2.2.2.2.2.1 γ v
    rw [← e1, ← e2, e3]
  have hall : ∀ ℓ : Module.Dual ℂ V,
      ℓ (J (ρi (fun ι => k (ι.comp gK)) v)) = ℓ (ρi k (J v)) := by
    intro ℓ
    obtain ⟨P1, m1, hP1⟩ := hext.2 v (ℓ ∘ₗ J)
    obtain ⟨P2, m2, hP2⟩ := hext.2 (J v) ℓ
    let F : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ := fun k' =>
      ℓ (J (ρi (fun ι => TwistOutsideType D j k' (ι.comp gK)) v)) - ℓ (ρi (TwistOutsideType D j k') (J v))
    have hF : IsRegularOnGLProduct F := by
      refine isRegularOnGLProduct_congr (isRegularOnGLProduct_sub
        (isRegularOnGLProduct_comp_eval_div_detProduct_pow (fun k' ι => TwistOutsideType D j k' (ι.comp gK)) (isRegularOnGLProduct_twistOutsideType D j _) (isRegularOnGLProduct_twistOutsideType_inv D j _) P1 m1)
        (isRegularOnGLProduct_comp_eval_div_detProduct_pow (fun k' => TwistOutsideType D j k') (isRegularOnGLProduct_twistOutsideType D j id) (isRegularOnGLProduct_twistOutsideType_inv D j id) P2 m2)) fun k' => ?_
      simp only [F]
      rw [← LinearMap.comp_apply ℓ J, hP1, hP2]
      simp only [DetProduct₃, Finset.prod_pow]
      rfl
    have h0 := dens F hF (fun γ => by simp only [F]; rw [hK γ, sub_self]) (TwistOutsideType D j k)
    simp only [F, Th_Th] at h0
    exact sub_eq_zero.1 h0
  have h9 := (Module.forall_dual_apply_eq_zero_iff ℂ (J (ρi (fun ι => k (ι.comp gK)) v) - ρi k (J v))).1
    (fun ℓ => by rw [map_sub, hall ℓ, sub_self])
  exact sub_eq_zero.1 h9
