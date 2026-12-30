import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.ComplexCharacters
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterComplexPlace

theorem complexExpUnit_add (x y : ℂ) : CyclicBaseChange.CentralCharacterForm.eu (x + y) = CyclicBaseChange.CentralCharacterForm.eu x * CyclicBaseChange.CentralCharacterForm.eu y := by
  refine Units.ext ?_
  simp only [Units.val_mul, CyclicBaseChange.CentralCharacterForm.val_expUnit, ← Complex.exp_eq_exp_ℂ, Complex.exp_add]

theorem complexPlaceIdele_mul {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (e : w.Completion ≃+* ℂ) (x y : ℂˣ) :
    CyclicBaseChange.CentralCharacterForm.uI w e (x * y) = CyclicBaseChange.CentralCharacterForm.uI w e x * CyclicBaseChange.CentralCharacterForm.uI w e y := by
  simp only [CyclicBaseChange.CentralCharacterForm.uI, CyclicBaseChange.CentralCharacterForm.scalarDiagonal_mul, map_mul]

theorem sum_of {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} (hs : ArtinGalois.Aut.Sph f.φ) {g0 : RamanujanSelberg.G F f.n}
    (h0 : f.φ g0 ≠ 0) {w : InfinitePlace F} (e : w.Completion ≃+* ℂ) {ψ : RamanujanSelberg.G F f.n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ)
    (hne : ψ ≠ 0) {l : Multiset ℂ} (hI : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) ψ l) :
    ∃ a b : ℂ, HasDerivAt (fun t : ℝ => ArtinGaloisProofs.F8B_cen.cc f.φ g0 (CyclicBaseChange.CentralCharacterForm.uI w e (CyclicBaseChange.CentralCharacterForm.eu ((t : ℂ) * 1)))) a 0 ∧
      HasDerivAt (fun t : ℝ => ArtinGaloisProofs.F8B_cen.cc f.φ g0 (CyclicBaseChange.CentralCharacterForm.uI w e (CyclicBaseChange.CentralCharacterForm.eu ((t : ℂ) * Complex.I)))) b 0 ∧
      l.sum = (a - Complex.I * b) / 2 :=
  inf_der f.pos e hI hne _ fun x g => by
    rw [CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, (ArtinGaloisProofs.F8B_cen.good_of_mem f.cusp hs h0 hψ).cen]

theorem main (hCD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat) : ArtinGalois.BaseChangeLemmaOfInputs.CenInf := by
  intro F _ _ _ f hs w x g
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 f.cusp.ne
  set χ : ℂ → ℂ := fun x => ArtinGaloisProofs.F8B_cen.cc f.φ g0 (CyclicBaseChange.CentralCharacterForm.uI w (CyclicBaseChange.CentralCharacterForm.eE hw) (CyclicBaseChange.CentralCharacterForm.eu x)) with hχ
  have hm : ∀ x y, χ (x + y) = χ x * χ y := fun x y => by
    simp only [hχ, complexExpUnit_add, complexPlaceIdele_mul, ArtinGaloisProofs.F8B_cen.cc_mul f.cusp h0]
  have h0' : χ 0 = 1 := by
    simp only [hχ, CyclicBaseChange.CentralCharacterForm.expUnit_zero₂, CyclicBaseChange.CentralCharacterForm.uI_map_one, ArtinGaloisProofs.F8B_cen.cc_one h0]
  have hHasFormInfinitesimalCharacter : ∀ τ, ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ) := fun τ => by
    have hex : ∃ l, ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ l := ((hCD F f hs).2.1 τ).exists
    simp only [ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter, dif_pos hex]
    exact hex.choose_spec
  obtain ⟨ψ, hψ, hne, hI⟩ := hHasFormInfinitesimalCharacter w.embedding
  have hI' := CyclicBaseChange.CentralCharacterForm.inf_at_c hI (InfinitePlace.mk_embedding w) (CyclicBaseChange.CentralCharacterForm.eE hw) (CyclicBaseChange.CentralCharacterForm.continuous_complexCompletionEquiv hw)
    (CyclicBaseChange.CentralCharacterForm.complexCompletionEquiv_algebraMap hw)
  obtain ⟨a, b, ha, hb, hl⟩ := sum_of hs h0 (CyclicBaseChange.CentralCharacterForm.eE hw) hψ hne hI'
  obtain ⟨ψ', hψ', hne', hJ⟩ := hHasFormInfinitesimalCharacter (ComplexEmbedding.conjugate w.embedding)
  have hJ' := CyclicBaseChange.CentralCharacterForm.inf_at_c hJ ((InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding w))
    (CyclicBaseChange.CentralCharacterForm.eB hw) (CyclicBaseChange.CentralCharacterForm.continuous_eB hw) (CyclicBaseChange.CentralCharacterForm.eB_algebraMap_eq_conjugate hw)
  obtain ⟨a', b', ha', hb', hl'⟩ := sum_of hs h0 (CyclicBaseChange.CentralCharacterForm.eB hw) hψ' hne' hJ'
  have hB : ∀ y : ℂ, ArtinGaloisProofs.F8B_cen.cc f.φ g0 (CyclicBaseChange.CentralCharacterForm.uI w (CyclicBaseChange.CentralCharacterForm.eB hw) (CyclicBaseChange.CentralCharacterForm.eu y)) =
      χ ((starRingEnd ℂ) y) := fun y => by
    rw [CyclicBaseChange.CentralCharacterForm.uI_eB_eq_uI_eE_conj, CyclicBaseChange.CentralCharacterForm.expUnit_conj]
  simp only [hB] at ha' hb'
  have ea : a' = a := by
    have e1 : (fun t : ℝ => χ ((starRingEnd ℂ) ((t : ℂ) * 1))) = fun t : ℝ => χ ((t : ℂ) * 1) :=
      funext fun t => by simp
    rw [e1] at ha'
    exact ha'.unique ha
  have eb : b' = -b := by
    have e1 : (fun t : ℝ => χ ((starRingEnd ℂ) ((t : ℂ) * Complex.I))) =
        fun t : ℝ => χ (((-t : ℝ) : ℂ) * Complex.I) := funext fun t => by simp
    rw [e1] at hb'
    have h1 : HasDerivAt (fun t : ℝ => χ ((t : ℂ) * Complex.I)) b (-0) := by rw [neg_zero]; exact hb
    have h2 := h1.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [neg_one_smul] at h2
    exact hb'.unique h2
  have hL : f.φ (g * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w (RamanujanSelberg.blockScalarDiagonal f.n (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)))) =
      χ x * f.φ g := by
    have eu_eq : Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x) = CyclicBaseChange.CentralCharacterForm.eu x :=
      Units.ext (by simp [CyclicBaseChange.CentralCharacterForm.val_expUnit, Complex.exp_eq_exp_ℂ])
    rw [eu_eq]
    show f.φ (g * RamanujanSelberg.infinitePlaceEmbedding w (CyclicBaseChange.CentralCharacterForm.eE hw) (RamanujanSelberg.blockScalarDiagonal f.n (CyclicBaseChange.CentralCharacterForm.eu x))) = _
    rw [CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, ArtinGaloisProofs.F8B_cen.cc_spec f.cusp h0]
  rw [hL, character_eq_exp_of_hasDerivAt hm h0' ha hb x, hl, hl', ea, eb]
  congr 2
  rw [show a - Complex.I * -b = a + Complex.I * b by ring]
  exact (exp_arg x a b).symm

end ArtinGaloisProofs.CentralCharacterComplexPlace

theorem ArtinGalois.BaseChangeLemmaOfInputs.nCenInf_holds : ArtinGalois.BaseChangeLemmaOfInputs.NCenInf := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.NCenInf
  exact ArtinGaloisProofs.CentralCharacterComplexPlace.main
