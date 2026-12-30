import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.FactorisationDefs
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.IsometricFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalFormalSeries
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocallyConstantSlicePairing
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.ProductFormulaCover
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Clopen
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocalEmbedding
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section adl
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem localAbsDet_jFin_self (w : RamanujanSelberg.Pl k) (y : GL (Fin r) (w.adicCompletion k)) : localAbsDet (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) w = ‖y.val.det‖ := by
  unfold localAbsDet; rw [ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_same]

theorem localAbsDet_jFin_of_ne (w x : RamanujanSelberg.Pl k) (hx : x ≠ w) (y : GL (Fin r) (w.adicCompletion k)) :
    localAbsDet (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) x = 1 := by
  unfold localAbsDet; rw [ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_ne w x hx]; simp

theorem infiniteComponent_jFin (w : RamanujanSelberg.Pl k) (y : GL (Fin r) (w.adicCompletion k)) (v : InfinitePlace k) :
    cI v (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) = 1 := by
  ext i j
  unfold cI
  rw [Matrix.map_apply, ArtinGaloisProofs.SpectralMeasureRelations.jFin_entry]
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply_eq]
    show (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex _) ((1 : RamanujanSelberg.Ad k).1 v + 0) = 1
    rw [show (1 : RamanujanSelberg.Ad k).1 v = 1 from rfl, add_zero, map_one]
  · simp only [Matrix.one_apply_ne h]
    show (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex _) ((0 : RamanujanSelberg.Ad k).1 v + 0) = 0
    rw [show (0 : RamanujanSelberg.Ad k).1 v = 0 from rfl, add_zero, map_zero]

theorem abD_mul {d₁ d₂ : RamanujanSelberg.Ad k} (h₁ : IsUnit d₁) (h₂ : IsUnit d₂) :
    ArtinGaloisProofs.SliceSumConvergence.abD (d₁ * d₂) = ArtinGaloisProofs.SliceSumConvergence.abD d₁ * ArtinGaloisProofs.SliceSumConvergence.abD d₂ := by
  unfold ArtinGaloisProofs.SliceSumConvergence.abD
  have f1 : (∏ᶠ w : RamanujanSelberg.Pl k, ‖(d₁ * d₂).2 w‖) = (∏ᶠ w : RamanujanSelberg.Pl k, ‖d₁.2 w‖) * ∏ᶠ w : RamanujanSelberg.Pl k, ‖d₂.2 w‖ := by
    have e : (fun w : RamanujanSelberg.Pl k => ‖(d₁ * d₂).2 w‖) = fun w => ‖d₁.2 w‖ * ‖d₂.2 w‖ := by
      funext w; rw [← norm_mul]; rfl
    rw [e]
    refine finprod_mul_distrib ?_ ?_
    · exact (ArtinGaloisProofs.SliceSumConvergence.unit_fin h₁).subset fun w hw => hw
    · exact (ArtinGaloisProofs.SliceSumConvergence.unit_fin h₂).subset fun w hw => hw
  rw [f1, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 2
  funext w
  rw [← mul_pow, ← norm_mul, ← map_mul]
  rfl

theorem ab_mul' (x y : RamanujanSelberg.G k r) : ab (x * y) = ab x * ab y := by
  rw [ArtinGaloisProofs.SliceSumConvergence.ab_eq, ArtinGaloisProofs.SliceSumConvergence.ab_eq, ArtinGaloisProofs.SliceSumConvergence.ab_eq]
  rw [Units.val_mul, Matrix.det_mul]
  exact abD_mul (x.isUnit.map Matrix.detMonoidHom) (y.isUnit.map Matrix.detMonoidHom)
end adl

section adl2
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem ab_jFin (w : RamanujanSelberg.Pl k) (y : GL (Fin r) (w.adicCompletion k)) : ab (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) = ‖y.val.det‖ := by
  unfold ab
  have h1 : (∏ᶠ x, localAbsDet (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) x) = ‖y.val.det‖ := by
    rw [finprod_eq_single _ w (fun x hx => localAbsDet_jFin_of_ne w x hx y), localAbsDet_jFin_self]
  rw [h1]
  simp [infiniteComponent_jFin]

theorem localAbsDet_jFin_of_eq (w x : RamanujanSelberg.Pl k) (hx : x = w) (y : GL (Fin r) (w.adicCompletion k)) :
    localAbsDet (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) x = ‖y.val.det‖ := by
  subst hx; exact localAbsDet_jFin_self x y

theorem eq_or_eq_conjOf_of_mem_placesAbove (g : GlobalChoices k) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) :
    w = v.1 ∨ w = conjOf v.1 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ at hw
  split_ifs at hw with h
  · rcases Finset.mem_insert.mp hw with e | e
    · left; rw [e, (g.hs v h).1]
    · right; rw [Finset.mem_singleton.mp e, (g.hs v h).1]
  · left; rw [Finset.mem_singleton.mp hw, (g.hi v h).1]

theorem other_ne (v v' : (places k).V) (hv : v' ≠ v) (w : RamanujanSelberg.Pl k) (hw : w = v.1 ∨ w = conjOf v.1) :
    v'.1 ≠ w ∧ conjOf v'.1 ≠ w := by
  have hc : ∀ a b : (places k).V, a.1 = conjOf b.1 → a = b := by
    intro a b hab
    have ha : Chosen a.1 := a.2
    have hb : Chosen b.1 := b.2
    have hb' : Chosen (conjOf b.1) := hab ▸ ha
    have := ArtinGaloisProofs.g1true.conjOf_of_chosen hb hb'
    exact Subtype.ext (hab.trans this)
  constructor
  · rintro e
    rcases hw with rfl | rfl
    · exact hv (Subtype.ext e)
    · exact hv (hc v' v e)
  · rintro e
    rcases hw with rfl | rfl
    · exact hv (hc v' v (by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf]) |>.symm.symm)
    · have : v'.1 = v.1 := by rw [← ArtinGaloisProofs.g1true.conjOf_conjOf v'.1, e, ArtinGaloisProofs.g1true.conjOf_conjOf]
      exact hv (Subtype.ext this)

theorem placeAbsDet_jFin_of_ne (g : GlobalChoices k) (v v' : (places k).V) (hv : v' ≠ v) (w : RamanujanSelberg.Pl k) (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v)
    (y : GL (Fin r) (w.adicCompletion k)) : avF (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) v' = 1 := by
  obtain ⟨h1, h2⟩ := other_ne v v' hv w (eq_or_eq_conjOf_of_mem_placesAbove g v w hw)
  unfold avF
  split_ifs
  · rw [localAbsDet_jFin_of_ne w _ h1, localAbsDet_jFin_of_ne w _ h2, mul_one]
  · rw [localAbsDet_jFin_of_ne w _ h1]

theorem placeAbsDet_jFin_of_mem_placesAbove (g : GlobalChoices k) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v)
    (y : GL (Fin r) (w.adicCompletion k)) : avF (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) v = ‖y.val.det‖ := by
  unfold avF
  split_ifs with h
  · have hs : conjOf v.1 ≠ v.1 := h
    rcases eq_or_eq_conjOf_of_mem_placesAbove g v w hw with rfl | rfl
    · rw [localAbsDet_jFin_self, localAbsDet_jFin_of_ne _ _ hs, mul_one]
    · rw [localAbsDet_jFin_of_ne _ _ (Ne.symm hs), localAbsDet_jFin_self, one_mul]
  · have hs : ¬ conjOf v.1 ≠ v.1 := h
    push_neg at hs
    rcases eq_or_eq_conjOf_of_mem_placesAbove g v w hw with rfl | rfl
    · rw [localAbsDet_jFin_self]
    · exact localAbsDet_jFin_of_eq _ _ hs.symm y
end adl2

end ArtinGaloisProofs.SliceClassKernel
