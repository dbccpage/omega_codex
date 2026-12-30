import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
set_option autoImplicit false
open IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.rk5_c

variable {O : Type} [CommRing O] [IsLocalRing O]

abbrev ConstantCoeffMaximalIdeal (ι : Type) : Ideal (MvPowerSeries ι O) := (maximalIdeal O).comap (constantCoeff (σ := ι))

theorem cc_mem {m m' : ℕ} (χ : MvPowerSeries (Fin m) O ≃ₐ[O] MvPowerSeries (Fin m') O) (j : Fin m) :
    constantCoeff (χ (X j)) ∈ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (χ (X j)) := isUnit_iff_constantCoeff.2 hu
  have h2 : IsUnit (X j : MvPowerSeries (Fin m) O) := by simpa using h1.map χ.symm
  have h3 := h2.map (constantCoeff (σ := Fin m) (R := O))
  simp at h3

variable [IsAdicComplete (maximalIdeal O) O]

theorem ext_alg {ι κ : Type} [Finite ι] [Finite κ] (F F' : MvPowerSeries ι O →ₐ[O] MvPowerSeries κ O)
    (hF : ∀ i, constantCoeff (F' (X i)) ∈ maximalIdeal O) (h : ∀ i, F (X i) = F' (X i)) : F = F' := by
  have := ArtinSoluble.Iwasawa.Adic.series_ext (ConstantCoeffMaximalIdeal (O := O) κ) (F := F.toRingHom) (F' := F'.toRingHom)
    (fun i => by simpa [h i] using hF i) (fun a => by simp) (fun i => by simpa using h i)
  exact AlgHom.ext fun x => by simpa using congrArg (fun G => G x) this

theorem lift_ex {m m' f : ℕ} [NeZero f] (χ : MvPowerSeries (Fin m) O →ₐ[O] MvPowerSeries (Fin m') O)
    (hχ : ∀ j, constantCoeff (χ (X j)) ∈ maximalIdeal O) :
    ∃ Ψ : ArtinGalois.FA.B0 O m f →ₐ[O] ArtinGalois.FA.B0 O m' f,
      ∀ j g, Ψ (X (j, g)) = rename (fun i : Fin m' => (i, g)) (χ (X j)) := by
  obtain ⟨Ψ, hΨ⟩ := ArtinSoluble.Iwasawa.Adic.exists_eval (A := O) (ConstantCoeffMaximalIdeal (O := O) (Fin m' × ZMod f))
    (fun q : Fin m × ZMod f => rename (fun i : Fin m' => (i, q.2)) (χ (X q.1)))
    (fun q => by simpa using hχ q.1)
  exact ⟨Ψ, fun j g => hΨ (j, g)⟩

theorem lift {m m' f : ℕ} [NeZero f] (χ : MvPowerSeries (Fin m) O ≃ₐ[O] MvPowerSeries (Fin m') O) :
    ∃ Ψ : ArtinGalois.FA.B0 O m f ≃ₐ[O] ArtinGalois.FA.B0 O m' f,
      (∀ x, ArtinGalois.FA.diag O m' f (Ψ x) = χ (ArtinGalois.FA.diag O m f x)) ∧
      ∀ x, Ψ (ArtinGalois.FA.cyclicVariableShift O m f x) = ArtinGalois.FA.cyclicVariableShift O m' f (Ψ x) := by
  obtain ⟨Ψ1, h1⟩ := lift_ex (f := f) χ.toAlgHom (cc_mem χ)
  obtain ⟨Ψ2, h2⟩ := lift_ex (f := f) χ.symm.toAlgHom (cc_mem χ.symm)
  have i2 : ∀ g : ZMod f, Ψ2.comp (rename (fun i : Fin m' => (i, g))) =
      (rename (fun i : Fin m => (i, g))).comp χ.symm.toAlgHom := by
    intro g
    refine ext_alg _ _ (fun j => by simpa using cc_mem χ.symm j) (fun j => ?_)
    simp [h2]
  have i1 : ∀ g : ZMod f, Ψ1.comp (rename (fun i : Fin m => (i, g))) =
      (rename (fun i : Fin m' => (i, g))).comp χ.toAlgHom := by
    intro g
    refine ext_alg _ _ (fun j => by simpa using cc_mem χ j) (fun j => ?_)
    simp [h1]
  have c21 : Ψ2.comp Ψ1 = AlgHom.id O _ := by
    refine ext_alg _ _ (fun q => by simp) (fun q => ?_)
    obtain ⟨j, g⟩ := q
    have := congrArg (fun G => G (χ (X j))) (i2 g)
    simp only [AlgHom.comp_apply] at this
    simp [h1, this]
  have c12 : Ψ1.comp Ψ2 = AlgHom.id O _ := by
    refine ext_alg _ _ (fun q => by simp) (fun q => ?_)
    obtain ⟨j, g⟩ := q
    have := congrArg (fun G => G (χ.symm (X j))) (i1 g)
    simp only [AlgHom.comp_apply] at this
    simp [h2, this]
  refine ⟨AlgEquiv.ofAlgHom Ψ1 Ψ2 c12 c21, fun x => ?_, fun x => ?_⟩
  · have : (ArtinGalois.FA.diag O m' f).comp Ψ1 = χ.toAlgHom.comp (ArtinGalois.FA.diag O m f) := by
      refine ext_alg _ _ (fun q => by simpa [ArtinGalois.FA.diag] using cc_mem χ q.1) (fun q => ?_)
      obtain ⟨j, g⟩ := q
      simp only [AlgHom.comp_apply, h1, ArtinGalois.FA.diag, rename_rename, rename_X]
      exact rename_id_apply _
    exact congrArg (fun G => G x) this
  · have : (ArtinGalois.FA.cyclicVariableShift O m' f).toAlgHom.comp Ψ1 = Ψ1.comp (ArtinGalois.FA.cyclicVariableShift O m f).toAlgHom := by
      refine ext_alg _ _ (fun q => ?_) (fun q => ?_)
      · obtain ⟨j, g⟩ := q
        simpa [ArtinGalois.FA.cyclicVariableShift, h1] using cc_mem χ j
      obtain ⟨j, g⟩ := q
      show ArtinGalois.FA.cyclicVariableShift O m' f (Ψ1 (X (j, g))) = Ψ1 (ArtinGalois.FA.cyclicVariableShift O m f (X (j, g)))
      have hg : ∀ (k : ℕ) (y : ArtinGalois.FA.B0 O k f),
          ArtinGalois.FA.cyclicVariableShift O k f y = rename (fun q : Fin k × ZMod f => (q.1, q.2 + 1)) y := fun _ _ => rfl
      rw [hg, hg, h1, rename_X, h1, rename_rename]
      rfl
    exact (congrArg (fun G => G x) this).symm

end ArtinGaloisProofs.rk5_c
