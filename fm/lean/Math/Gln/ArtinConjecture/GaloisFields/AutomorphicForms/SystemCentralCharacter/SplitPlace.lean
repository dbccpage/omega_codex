import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.SplitPlaceLemmas
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

theorem eq_of_dia_succ_eq {A : Type} [CommRing A] {m : ℕ} {a b : Aˣ}
    (h : (RamanujanSelberg.blockScalarDiagonal (m + 1) a : GL (Fin (m + 1)) A) = RamanujanSelberg.blockScalarDiagonal (m + 1) b) : a = b := by
  apply Units.ext
  have := congrArg (fun g : GL (Fin (m + 1)) A => g.val 0 0) h
  simpa [scalar_val_eq_matrix_scalar] using this

def scalarGLHom {A : Type} [CommRing A] (n : ℕ) : Aˣ →* GL (Fin n) A where
  toFun z := RamanujanSelberg.blockScalarDiagonal n z
  map_one' := scalarGL_one₃ n
  map_mul' := scalarGL_mul₄ n

theorem centralCharacter_local_law_split : SplitCentralLawOnS := by
  intro hSp k _ _ G Q m ωv Φ E htest hdual hphi φ ω hφ hω hloc hsm hΦ y
  haveI := E.prob
  obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure E.μ
  obtain ⟨χ₁, hχ₁⟩ := ArtinGalois.EllipticWhittakerLocal.cC_holds Q.x (m + 1) (E.τ₁ o)
  obtain ⟨χ₂, hχ₂⟩ := ArtinGalois.EllipticWhittakerLocal.cC_holds Q.x (m + 1) (E.τ₂ o)
  have h1 : (ωv y : ℂ) = χ₂ y := by
    obtain ⟨M, hM⟩ := hΦ
    have e1 := htest.2.2 y M
    rw [hphi o, whittakerPairFunction_smul Q _ _ (E.τ₂ o) χ₂ hχ₂ (E.wh o).2 y M, ← hphi o] at e1
    exact (mul_right_cancel₀ hM e1).symm
  have h3 : (χ₁ y : ℂ) = ω (finitePlaceIdele Q.w y) := by
    obtain ⟨φ', hsp, hne', hopen⟩ := hsm
    let θ : GL (Fin (m + 1)) Q.x.K → ℂ := fun g =>
      if h : ∃ z : Q.x.Kˣ, g = RamanujanSelberg.blockScalarDiagonal (m + 1) z then ω (finitePlaceIdele Q.w h.choose) else 0
    have hθ : ∀ z : Q.x.Kˣ, θ (RamanujanSelberg.blockScalarDiagonal (m + 1) z) = ω (finitePlaceIdele Q.w z) := by
      intro z
      have h : ∃ z' : Q.x.Kˣ, (RamanujanSelberg.blockScalarDiagonal (m + 1) z : GL (Fin (m + 1)) Q.x.K) = RamanujanSelberg.blockScalarDiagonal (m + 1) z' := ⟨z, rfl⟩
      simp only [θ, dif_pos h]
      rw [← eq_of_dia_succ_eq h.choose_spec]
    have hsph : ArtinGalois.Aut.Sph φ := (hloc o).1
    have hequiv : ∀ g ∈ (scalarGLHom (A := Q.x.K) (m + 1)).range, ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding Q.w g) = θ g * φ' h := by
      rintro g ⟨z, rfl⟩ h
      show φ' (h * RamanujanSelberg.finitePlaceEmbedding Q.w (RamanujanSelberg.blockScalarDiagonal (m + 1) z)) = θ (RamanujanSelberg.blockScalarDiagonal (m + 1) z) * φ' h
      rw [hθ, finiteInclusion_scalarGL]
      obtain ⟨s, c, rfl⟩ := hsp
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [← scalar_comm_generalLinear, mul_assoc, hω]
      ring
    obtain ⟨a, ha0, ha⟩ := hSp k ⟨m + 1, Nat.succ_pos m, φ, hφ⟩ Q.w (E.τ₁ o) (scalarGLHom (m + 1)).range θ φ' (hloc o)
      (inSpan_mem hφ hsph hsp) hne' hopen hequiv
    have e := ha (RamanujanSelberg.blockScalarDiagonal (m + 1) y) ⟨y, rfl⟩
    rw [hχ₁, hθ] at e
    exact smul_left_injective ℂ ha0 e
  have h2 := dual_cc (E.τ₁ o) (E.τ₂ o) (hdual o) χ₁ χ₂ hχ₁ hχ₂ y
  rw [h1, ← h3, mul_comm]
  exact h2

end ArtinGaloisProofs.SystemCentralCharacter
