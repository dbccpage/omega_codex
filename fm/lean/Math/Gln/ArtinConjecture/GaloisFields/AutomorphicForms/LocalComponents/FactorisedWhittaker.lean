import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalReplacement
import Gln.ArtinConjecture.GaloisFields.Adeles.MatrixComponents.LocalInclusion
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.TranslatesSpan
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.CutoffFunctions
import Gln.ArtinConjecture.GaloisFields.Adeles.MatrixComponents.AlmostEverywhereIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainModel.HeckeStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalReplacementOfFactors
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.Lo

variable {k : Fld} [NumberField k] [IsCMField k]

theorem fp_split {F : RamanujanSelberg.Pl k → ℂ} (hF : (Function.mulSupport F).Finite) (w : RamanujanSelberg.Pl k) :
    ∏ᶠ u, F u = F w * ∏ᶠ (u) (_ : u ≠ w), F u := (mul_finprod_cond_ne w hF).symm

theorem fin_supp {N : ℕ} {E₀ : Finset (places k).V} {Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ}
    (hS : SphOff E₀ Wf) (x : RamanujanSelberg.G k N) : (Function.mulSupport fun u => Wf u (cpt u x)).Finite := by
  have h1 : {u : RamanujanSelberg.Pl k | ¬ (cpt u x ∈ RamanujanSelberg.KO u N)}.Finite := ArtinGaloisProofs.PureTensorDecomposition.eventually_cofinite_component_mem_glIntegers x
  refine (h1.union (ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation.FinitePlacesOver E₀).finite_toSet).subset ?_
  intro u hu
  by_contra hc
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe] at hc
  apply hu
  have hoff : ∀ v ∈ E₀, u ≠ v.1 ∧ u ≠ conjOf v.1 := by
    intro v hv
    refine ⟨fun e => hc.2 ?_, fun e => hc.2 ?_⟩
    · rw [e]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
    · rw [e]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun v : (places k).V => conjOf v.1) hv)
  obtain ⟨h1u, h2u⟩ := hS u hoff
  have := h2u _ hc.1 1
  rw [one_mul] at this
  show Wf u (cpt u x) = 1
  rw [this, h1u]

theorem sphOff_update {N : ℕ} {E₀ : Finset (places k).V} {Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ}
    (hS : SphOff E₀ Wf) {w : RamanujanSelberg.Pl k} (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation.FinitePlacesOver E₀) (W' : GL (Fin N) (w.adicCompletion k) → ℂ) :
    SphOff E₀ (Function.update Wf w W') := by
  intro u hu
  have hne : u ≠ w := by
    obtain ⟨v, hv, hv'⟩ := ArtinGaloisProofs.OnePlaceWhittakerTranslate.exists_eq_or_eq_conjOf_of_mem_placesAbove hw
    rcases hv' with e | e
    · rw [e]; exact (hu v hv).1
    · rw [e]; exact (hu v hv).2
  rw [Function.update_of_ne hne]
  exact hS u hu

theorem gen {N : ℕ} (Z : Fix k N) (E₀ : Finset (places k).V) (f φ : RamanujanSelberg.G k N → ℂ) (hφsp : φ ∈ ArtinGalois.Aut.SatakeSpan f)
    (Wi : ArF k N) (Wf : ∀ u : RamanujanSelberg.Pl k, GL (Fin N) (u.adicCompletion k) → ℂ) (w : RamanujanSelberg.Pl k)
    (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation.FinitePlacesOver E₀) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (hψc : Continuous ψ)
    (hψ1 : ψ ≠ 1) (hGE : IsKFiniteUnramifiedOff E₀ φ) (hS : SphOff E₀ Wf)
    (hFac : ∀ x, Z.WhittakerCoefficientAt φ x = Wi (fun u => cI u x) * ∏ᶠ u, Wf u (cpt u x))
    (hx₀ : ∃ x₀, Z.WhittakerCoefficientAt φ x₀ ≠ 0) (hWf : Wf w ∈ σ.Wh ψ) (W' : GL (Fin N) (w.adicCompletion k) → ℂ)
    (hW' : W' ∈ σ.Wh ψ) :
    ∃ φ', φ' ∈ ArtinGalois.Aut.SatakeSpan f ∧ IsKFiniteUnramifiedOff E₀ φ' ∧
      ∀ x, Z.WhittakerCoefficientAt φ' x = Wi (fun u => cI u x) * ∏ᶠ u, Function.update Wf w W' u (cpt u x) := by
  obtain ⟨Λ₁, a₁, hΛ₁, hWf1⟩ := hWf
  obtain ⟨Λ₂, a', hΛ₂, rfl⟩ := hW'
  have hWf2 : ∀ gg, Wf w gg = Λ₁ (σ.π gg a₁) := fun gg => by rw [hWf1]
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hne0 : Wf w (cpt w x₀) ≠ 0 := by
    intro h0; apply hx₀; rw [hFac, fp_split (fin_supp hS x₀) w, h0]; simp
  have hΛ₁ne : Λ₁ ≠ 0 := by
    intro e; apply hne0; rw [hWf2, e]; rfl
  have ha₁ : a₁ ≠ 0 := by
    intro e; apply hne0; rw [hWf2, e, map_zero, map_zero]
  obtain ⟨c, hc⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds (LocalCorrespondence.lf w) ψ hψc hψ1 N σ Λ₁ Λ₂ hΛ₁ hΛ₂ hΛ₁ne
  have hspan := ArtinGaloisProofs.WhittakerModelCyclic.span_orbit σ ha₁ a'
  obtain ⟨m, d, b, hb⟩ := Submodule.mem_span_set'.1 hspan
  have hyex : ∀ l, ∃ y, σ.π y a₁ = (b l : σ.V) := fun l => (b l).2
  choose y hy using hyex
  have hW'eq : ∀ gg, Λ₂ (σ.π gg a') = ∑ l, (c * d l) * Wf w (gg * y l) := by
    intro gg
    rw [hc, ← hb, LinearMap.smul_apply, map_sum, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← hy l, hWf2, smul_eq_mul, map_mul, Module.End.mul_apply]
    ring
  have hφg := ArtinGaloisProofs.OnePlaceWhittakerTranslate.continuous_and_rational_invariant_of_mem_span hφsp
  refine ⟨fun x => ∑ l, (c * d l) * φ (x * RamanujanSelberg.finitePlaceEmbedding w (y l)), ?_, ?_, ?_⟩
  · have e : (fun x => ∑ l, (c * d l) * φ (x * RamanujanSelberg.finitePlaceEmbedding w (y l))) =
        ∑ l, (c * d l) • (fun x => φ (x * RamanujanSelberg.finitePlaceEmbedding w (y l))) := by
      funext x; simp [Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ArtinGaloisProofs.CochainModelHeckeStable₂.rightTranslate_mem_span₂ hφsp _)
  · exact ArtinGaloisProofs.OnePlaceWhittakerTranslate.good_sum_local_rightTranslate E₀ φ hGE w hw (fun l => c * d l) y
  · intro x
    rw [ArtinGaloisProofs.OnePlaceWhittakerTranslate.whittakerCoefficient_sum Z Finset.univ (fun l => c * d l) (fun l z => φ (z * RamanujanSelberg.finitePlaceEmbedding w (y l)))
      (fun l => hφg.1.comp (continuous_id.mul continuous_const))
      (fun l a' z => by simp only [mul_assoc]; exact hφg.2 a' _) x]
    simp only [ArtinGaloisProofs.OnePlaceWhittakerTranslate.whittakerCoefficient_comp_mul_right]
    have hU := fin_supp (sphOff_update hS hw (fun gg => Λ₂ (σ.π gg a'))) x
    rw [fp_split hU w, Function.update_self, hW'eq]
    have hR : (∏ᶠ (u) (_ : u ≠ w), Function.update Wf w (fun gg => Λ₂ (σ.π gg a')) u (cpt u x)) =
        ∏ᶠ (u) (_ : u ≠ w), Wf u (cpt u x) :=
      finprod_congr fun u => finprod_congr fun hu => by rw [Function.update_of_ne hu]
    rw [hR, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hFac, fp_split (fin_supp hS _) w]
    have hI : (fun u => cI u (x * RamanujanSelberg.finitePlaceEmbedding w (y l))) = fun u => cI u x := by
      funext u; rw [ArtinGaloisProofs.SlicePoincareMembership.complexComponent_mul_eq, ArtinGaloisProofs.SlicePoincareMembership.complexComponent_localEmbedding, mul_one]
    have hC : (∏ᶠ (u) (_ : u ≠ w), Wf u (cpt u (x * RamanujanSelberg.finitePlaceEmbedding w (y l)))) = ∏ᶠ (u) (_ : u ≠ w), Wf u (cpt u x) :=
      finprod_congr fun u => finprod_congr fun hu => by
        rw [map_mul, ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_ne hu, mul_one]
    rw [hI, hC, map_mul, ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_same]
    ring

end ArtinGaloisProofs.LocalReplacementOfFactors
