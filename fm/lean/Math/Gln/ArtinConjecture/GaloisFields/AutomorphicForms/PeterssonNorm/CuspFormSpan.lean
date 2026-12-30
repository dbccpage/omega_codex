import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Positivity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.CentralCharacter
set_option autoImplicit false
open NumberField MeasureTheory Filter
open scoped Classical ComplexConjugate Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.PeterssonPositivity
open DworkFamily.St ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.IdeleNormCharacters₂ Matrix

set_option linter.unusedSectionVars false

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

structure Good (φ : RamanujanSelberg.G k N → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : GL (Fin N) k) x, φ (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ * x) = φ x
  bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C

theorem good_of_mem {f φ : RamanujanSelberg.G k N → ℂ} (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) : Good φ := by
  unfold ArtinGalois.Aut.SatakeSpan at h
  induction h using Submodule.span_induction with
  | mem ψ hψ => exact ⟨hψ.2.1.cont, hψ.2.1.inv, hψ.2.1.bdd⟩
  | zero => exact ⟨continuous_const, fun _ _ => rfl, ⟨0, fun _ => by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.cont.add hy.cont, fun γ g => by simp only [Pi.add_apply, hx.inv, hy.inv], ?_⟩
    obtain ⟨C, hC⟩ := hx.bdd
    obtain ⟨D, hD⟩ := hy.bdd
    exact ⟨C + D, fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hD g))⟩
  | smul c x _ hx =>
    refine ⟨hx.cont.const_smul c, fun γ g => by simp only [Pi.smul_apply, smul_eq_mul, hx.inv], ?_⟩
    obtain ⟨C, hC⟩ := hx.bdd
    exact ⟨‖c‖ * C, fun g => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)⟩

theorem sph_of_mem {f φ : RamanujanSelberg.G k N → ℂ} (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) (h0 : φ ≠ 0) : ArtinGalois.Aut.Sph f := by
  by_contra hs
  have e : {ψ : RamanujanSelberg.G k N → ℂ | ArtinGalois.Aut.Sph f ∧ RamanujanSelberg.IsCuspForm ψ ∧
      ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u f a → RamanujanSelberg.Sat u ψ a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun ψ hψ => hs hψ.1
  unfold ArtinGalois.Aut.SatakeSpan at h
  rw [e, Submodule.span_empty, Submodule.mem_bot] at h
  exact h0 h

theorem cen_of_mem {f φ : RamanujanSelberg.G k N → ℂ} (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) (h0 : φ ≠ 0) (z : (RamanujanSelberg.Ad k)ˣ) :
    ∃ c : ℂ, ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x := by
  have hs := sph_of_mem h h0
  have hc : ∀ᶠ u in cofinite, ∃ a, RamanujanSelberg.Sat u f a ∧ RamanujanSelberg.Sat u f a :=
    hs.mono fun u hu => hu.elim fun a ha => ⟨a, ha, ha⟩
  obtain ⟨c, -, hc'⟩ := ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter.unitaryCentralCharacterOfSatake_holds k N f f hc z
  exact ⟨c, hc' φ (Submodule.mem_sup_left h)⟩

end ArtinGaloisProofs.PeterssonPositivity
