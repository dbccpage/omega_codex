import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ElementsAtInfinity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TranslationBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.InducedSpaceStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.TorusUnits
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.SchwartzSection

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanModelLinearExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays

theorem ext_lin {V : Type} [AddCommGroup V] [Module ℂ V] (D : Set V) (hD : ∀ f ∈ D, ∀ f' ∈ D, ∀ c : ℂ, c • f + f' ∈ D) (hne : D.Nonempty)
    (T : V → ℂ) (hT : ∀ w ∈ D, ∀ w' ∈ D, ∀ a : ℂ, T (a • w + w') = a * T w + T w') : ∃ ℓ : V →ₗ[ℂ] ℂ, ∀ w ∈ D, ℓ w = T w := by
  obtain ⟨w0, hw0⟩ := hne
  have h0 : (0 : V) ∈ D := by simpa using hD w0 hw0 w0 hw0 (-1)
  have hT0 : T 0 = 0 := by
    have := hT 0 h0 0 h0 1
    simp only [smul_zero, add_zero, one_mul] at this
    simpa using this
  let S : Submodule ℂ V :=
    { carrier := D
      zero_mem' := h0
      add_mem' := fun {a b} ha hb => by simpa using hD a ha b hb 1
      smul_mem' := fun c a ha => by simpa using hD a ha 0 h0 c }
  let ℓ0 : S →ₗ[ℂ] ℂ :=
    { toFun := fun w => T w.val
      map_add' := fun a b => by simpa using hT a.val a.property b.val b.property 1
      map_smul' := fun c a => by simpa [hT0] using hT a.val a.property 0 h0 c }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend ℓ0
  exact ⟨ℓ, fun w hw => LinearMap.congr_fun hℓ (⟨w, hw⟩ : S)⟩

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem Zs_jA_of_Uni (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {u : GL (Fin n) 𝕜} (hu : Uni u) : IsUnipotentTrivialColumns₂ (0 + 1) (jA A i u : G k n) := by
  have h : Uni (jA A i u : G k n) := GeneralLinearForms.Proofs₂.MirabolicFactorization.emb_uni infiniteInclusion _ (GeneralLinearForms.Proofs₂.MirabolicFactorization.emb_uni (A.s i) u hu)
  refine ⟨h, fun a b hb hab => ?_⟩
  have := h a b (Fin.le_def.2 (by omega))
  rw [if_neg hab] at this
  exact this

theorem psi_intCast_mul_superdiagonal_placeEmbedding (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (c : ℤ) (u : GL (Fin n) 𝕜) :
    psi (algebraMap k (Ad k) (c : k) * SymmetricFunctions.sup 0 (jA A i u : G k n)) = ek ((c : 𝕜) * SymmetricFunctions.sup 0 u) := by
  have e : SymmetricFunctions.sup 0 (jA A i u : G k n) = infiniteInclusion (A.s i (SymmetricFunctions.sup 0 u)) := by
    show SymmetricFunctions.sup 0 (emb infiniteInclusion (emb (A.s i) u)) = _
    rw [GeneralLinearForms.Proofs₂.MirabolicFactorization.emb_sup, GeneralLinearForms.Proofs₂.MirabolicFactorization.emb_sup]
  rw [e, map_intCast, ← zsmul_eq_mul, ← map_zsmul, A.psi, Finset.prod_eq_single i]
  · have : A.E (A.s i (SymmetricFunctions.sup 0 u)) = Pi.single i (SymmetricFunctions.sup 0 u) := A.E.apply_symm_apply _
    rw [map_zsmul, this, Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul]
  · intro j _ hj
    have : A.E (A.s i (SymmetricFunctions.sup 0 u)) = Pi.single i (SymmetricFunctions.sup 0 u) := A.E.apply_symm_apply _
    rw [map_zsmul, this, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion.addChar_zero₃]
  · simp

end GeneralLinearForms.Proofs₂.ArchimedeanModelLinearExtension
