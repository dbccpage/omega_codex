import Gln.ArtinConjecture.GaloisFields.Statements.Periods.UnfoldedFubini
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerRightTranslates₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo
variable {k : Fld} [NumberField k] [IsCMField k]


theorem archimedeanComponent_mul {N : ℕ} (w : InfinitePlace k) (x y : RamanujanSelberg.G k N) : cI w (x * y) = cI w x * cI w y := by
  let f : RamanujanSelberg.Ad k →+* ℂ := (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex w)).toRingHom.comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))
  show (x * y).val.map f = x.val.map f * y.val.map f
  rw [Units.val_mul, Matrix.map_mul]

omit [IsCMField k] in
theorem Wc_rightTranslate {N : ℕ} (Z : Fix k N) (φ : RamanujanSelberg.G k N → ℂ) (y x : RamanujanSelberg.G k N) : Z.WhittakerCoefficientAt (rt φ y) x = Z.WhittakerCoefficientAt φ (x * y) := by
  simp only [Fix.WhittakerCoefficientAt, rt, mul_assoc]

theorem whittakerFactorisation_rightTranslate {g : GlobalChoices k} {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} {Wi : ArF k N}
    {Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ} (h : WhittakerFactorsOverFinitePlaces g φ Wi Wf) (y : RamanujanSelberg.G k N) :
    WhittakerFactorsOverFinitePlaces g (rt φ y) (shI Wi y) (shF Wf y) := by
  intro x
  rw [Wc_rightTranslate, h (x * y)]
  simp only [shI, shF, archimedeanComponent_mul, map_mul]

theorem sphericalOff_rightTranslate {N : ℕ} {Sg : Finset (places k).V} {Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ}
    (h : SphOff Sg Wf) {y : RamanujanSelberg.G k N}
    (hy : ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ Sg, w ≠ v.1 ∧ w ≠ conjOf v.1) → cpt w y ∈ RamanujanSelberg.KO w N) : SphOff Sg (shF Wf y) := by
  intro w hw
  obtain ⟨h1, h2⟩ := h w hw
  have hk := hy w hw
  refine ⟨?_, fun x hx z => ?_⟩
  · simp only [shF, one_mul]
    rw [← one_mul (cpt w y), h2 _ hk 1]; exact h1
  · simp only [shF]
    have e : z * x * cpt w y = (z * cpt w y) * ((cpt w y)⁻¹ * x * cpt w y) := by group
    rw [e, h2 _ ((RamanujanSelberg.KO w N).mul_mem ((RamanujanSelberg.KO w N).mul_mem ((RamanujanSelberg.KO w N).inv_mem hk) hx) hk)]

theorem whittaker_rightTranslate_mem₃ {x : LocalCorrespondence.LF} {N : ℕ} (σ : LocalCorrespondence.Irr x N) (ψ : AddChar x.K Circle) (W : x.G N → ℂ) (t : x.G N)
    (h : W ∈ σ.Wh ψ) : (fun a => W (a * t)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := h
  exact ⟨Λ, σ.π t a, hΛ, funext fun b => by simp [map_mul, Module.End.mul_apply]⟩

theorem map_symm_map {A B : Type} [CommRing A] [CommRing B] {N : ℕ} (e : A ≃+* B) (z : GL (Fin N) A) :
    Matrix.GeneralLinearGroup.map e.symm.toRingHom (Matrix.GeneralLinearGroup.map e.toRingHom z) = z := by
  ext i j
  simp

theorem reducedSubspace_shF {N : ℕ} (w : RamanujanSelberg.Pl k) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) (y : RamanujanSelberg.G k N) :
    ∃ t : GL (Fin N) (w.adicCompletion k), ConjugateWhittakerFunction w (shF Wf y) = fun a => ConjugateWhittakerFunction w Wf (a * t) := by
  unfold ConjugateWhittakerFunction
  cases h : cjE w (conjOf w) with
  | none => exact ⟨1, rfl⟩
  | some e =>
    refine ⟨Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf w) y), funext fun a => ?_⟩
    show Wf (conjOf w) (Matrix.GeneralLinearGroup.map e.symm.toRingHom a * cpt (conjOf w) y) =
      Wf (conjOf w) (Matrix.GeneralLinearGroup.map e.symm.toRingHom
        (a * Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf w) y)))
    rw [map_mul (Matrix.GeneralLinearGroup.map e.symm.toRingHom), map_symm_map]

theorem mem_localModel_rightTranslate {g : GlobalChoices k} {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {E : Finset (places k).V}
    {τ : ArtinGalois.PW.Mem Tw i} {Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ}
    (h : InMod g E τ Wf) {y : RamanujanSelberg.G k (2 * n + 1)}
    (hy : ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1) → cpt w y ∈ RamanujanSelberg.KO w (2 * n + 1)) :
    InMod g E τ (shF Wf y) := by
  refine ⟨sphericalOff_rightTranslate h.1 hy, fun v hv => ⟨fun hs φ σ₁ σ₂ hm hl hd => ?_, fun hi φ σ hm hl => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (h.2 v hv).1 hs φ σ₁ σ₂ hm hl hd
    obtain ⟨t, ht⟩ := reducedSubspace_shF (g.Qs v hs).w Wf y
    refine ⟨whittaker_rightTranslate_mem₃ _ _ _ _ h1, ?_⟩
    have h3 := whittaker_rightTranslate_mem₃ σ₂ (g.Qs v hs).D.ψ⁻¹ (ConjugateWhittakerFunction (g.Qs v hs).w Wf) t h2
    rw [ht]; exact h3
  · exact whittaker_rightTranslate_mem₃ _ _ _ _ ((h.2 v hv).2 hi φ σ hm hl)

theorem inSp_rightTranslate (hSp : SphericalCuspFormTranslate) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i}
    {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} (h : IsVectorOfMember τ φ) (y : RamanujanSelberg.G k (2 * n + 1)) : IsVectorOfMember τ (rt φ y) := by
  obtain ⟨f, hf, hφ⟩ := h
  refine ⟨f, hf, ?_⟩
  have key : ArtinGalois.Aut.SatakeSpan f ≤ (ArtinGalois.Aut.SatakeSpan f).comap (LinearMap.funLeft ℂ ℂ (fun x : RamanujanSelberg.G k (2 * n + 1) => x * y)) := by
    conv_lhs => unfold ArtinGalois.Aut.SatakeSpan
    rw [Submodule.span_le]
    rintro ψ ⟨hSf, hψc, hψS⟩
    have hSphψ : ArtinGalois.Aut.Sph ψ := (hSf.and hψS).mono fun u ⟨⟨a, ha⟩, hh⟩ => ⟨a, hh a ha⟩
    have h1 := hSp k (2 * n + 1) ψ y hSphψ hψc
    have h2 : ArtinGalois.Aut.SatakeSpan ψ ≤ ArtinGalois.Aut.SatakeSpan f := by
      conv_lhs => unfold ArtinGalois.Aut.SatakeSpan
      rw [Submodule.span_le]
      rintro χ ⟨-, hχc, hχS⟩
      unfold ArtinGalois.Aut.SatakeSpan
      exact Submodule.subset_span ⟨hSf, hχc, (hψS.and hχS).mono fun u ⟨h1, h2⟩ a ha => h2 a (h1 a ha)⟩
    exact h2 h1
  exact key hφ

theorem translateOfKFinite_rightTranslate {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i}
    {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} (h : IsVectorOfMember τ φ) (hK : IsArchimedeanKFinite φ) (y : RamanujanSelberg.G k (2 * n + 1)) : TrK τ (rt φ y) :=
  ⟨φ, y, h, hK, rfl⟩
end ArtinGaloisProofs.WhittakerRightTranslates₂
