import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.FiniteTraces
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.ArchimedeanClasses
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.ArchimedeanParameters
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false
variable {F : DworkFamily.St.Fld} [NumberField F] {ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ}

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun _ => by simp⟩

theorem im_zero {τ : F →+* ℂ} (hw : (InfinitePlace.mk τ).IsReal) (y : F) : (τ y).im = 0 :=
  Complex.conj_eq_iff_im.1 (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 hw)) y)

theorem roots_one (M : GL (Fin 1) ℂ) : M.val.charpoly.roots = {M.val.trace} := by
  have e : M.val.charpoly = Polynomial.X - Polynomial.C (M.val 0 0) := by
    simp [Matrix.charpoly, Matrix.charmatrix]
  rw [e, Polynomial.roots_X_sub_C, Matrix.trace_fin_one]

theorem core (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) {a0 : LocalCorrespondence.ArtinMapFamily} {ε0 : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a0 ε0 rec)
    (hρ : ArtinGalois.Aut.ArtinRep F ρ) {η : AutomorphicRepresentationsGL.Hecke F} (ha : AutomorphicRepresentationsGL.IsArt (chi ρ hρ) η) (ρX : AutomorphicRepresentation.Rep F 1)
    (hk : AutomorphicRepComparison.IsRepresentationOfModelCuspForm rec (RingEquiv.refl F) ρX η.cusp) (hsat : ∀ᶠ v in cofinite, ∃ b, ρX.HasSatakeParameters v b) :
    ∃ A : ArtinGalois.Par.Fam F, ArtinGalois.Par.OfArtin F ρ A ∧ ∃ (h : 1 = A.n) (ψ : AutomorphicRepresentation.Fam F 1), ρX.Rec rec ψ ∧
      ArtinGalois.Par.IsSameParameterFamily A (h ▸ ψ) := by
  obtain ⟨ψ, hψ⟩ := hk.ex
  have hrec := (hk.rc ψ).2 hψ
  have hU : ∀ᶠ v in cofinite, (ψ.fin v).Unr := hsat.mono fun v hv =>
    ((hLent.ck.2.1.2.2.1 a0 ε0 rec hL F 1 ρX ψ hrec.1 v).1).2 hv
  refine ⟨⟨1, fun v => ψ.fin v, fun w hw => η.cusp.parR ⟨w, hw⟩, fun _ _ => Multiset.replicate 1 (0, 0),
    fun w hw => ?_, fun _ _ => by simp, hU⟩, ⟨rfl, fun v i hi => ?_, fun w hw c j hc hj hw' => ?_, fun _ _ => rfl⟩,
    rfl, ψ, hrec, fun v => iso_refl _, fun τ hw => ?_, fun τ hw => ?_⟩
  · obtain ⟨e, he, -⟩ := parR_eq hρ ha ⟨w, hw⟩
    show ((η.cusp.parR ⟨w, hw⟩).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 1
    rw [he]; simp [SymmetricPowerDeduction.RI.dim]
  · exact ⟨nil_one (ψ.fin v).nil, fun w g hg => fin_tr hρ ha v (ψ.fin v) (hψ.1 v) i hi w g hg⟩
  · obtain ⟨e, he, hall⟩ := parR_eq hρ ha ⟨w, hw⟩
    show η.cusp.parR ⟨w, hw⟩ = _
    have hc1 := hall ⟨c, hc⟩ ⟨j, hw'.symm, hj⟩
    rw [chi_val] at hc1
    rw [he, roots_one, hc1]
    cases e <;> norm_num
  · have et : τ.comp (RingEquiv.refl F).toRingHom = τ := RingHom.ext fun _ => rfl
    have hp := (hψ.2 τ).1
    rw [et] at hp
    obtain ⟨e, he, -⟩ := parR_eq hρ ha ⟨_, hw⟩
    have h1 := hp hw
    show ArtinGalois.Par.HasRealParameter₂ (ψ.inf τ) (η.cusp.parR ⟨_, hw⟩)
    change ArchimedeanWeilGroup.Cls (ψ.inf τ) (ArchimedeanWeilGroup.trR (η.cusp.parR ⟨_, hw⟩)) at h1
    rw [he] at h1 ⊢
    exact isR_sign_of_class (im_zero hw) (ψ.inf τ) e h1
  · have et : τ.comp (RingEquiv.refl F).toRingHom = τ := RingHom.ext fun _ => rfl
    have hp := (hψ.2 τ).2
    rw [et] at hp
    have hnr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hw
    have h1 := hp hnr
    have e0 : AdmissibleField.In.atEm (AutomorphicRepComparison.famC η.cusp) τ = {((0 : ℤ), (0 : ℂ))} := by
      unfold AdmissibleField.In.atEm
      rw [dif_neg hnr]
      split_ifs
      · exact parC_eq_trivial_of_isArtin hρ ha _
      · show AdmissibleField.In.cjC (η.cusp.parC _) = _
        rw [parC_eq_trivial_of_isArtin hρ ha]; simp [AdmissibleField.In.cjC]
    rw [e0] at h1
    have e1 : (if τ = (InfinitePlace.mk τ).embedding then (Multiset.replicate 1 ((0 : ℤ), (0 : ℂ)))
        else (Multiset.replicate 1 ((0 : ℤ), (0 : ℂ))).map fun c => (-c.1, c.2)) = {((0 : ℤ), (0 : ℂ))} := by
      split_ifs <;> simp
    show ArtinGalois.Par.HasComplexParameter₂ (ψ.inf τ) (if τ = (InfinitePlace.mk τ).embedding then (Multiset.replicate 1 ((0 : ℤ), (0 : ℂ)))
        else (Multiset.replicate 1 ((0 : ℤ), (0 : ℂ))).map fun c => (-c.1, c.2))
    rw [e1]
    exact isC_trivial_of_class (ψ.inf τ) h1

end ArtinGaloisProofs.ClassFieldTheoryCharacters
