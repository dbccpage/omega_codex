import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.HeightAndSiegelSets
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.AdelicFramePairing
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Module IsDedekindDomain
open ArtinGalois.UGrp CyclicBaseChange.E.TorusFrameConstruction
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)

namespace ArtinGaloisProofs.QuadraticAdeleIso
variable (F : Type) [Field F] [NumberField F]

def psi : AdeleRing (𝓞 F) F ≃+* AdeleRingProduct F :=
  RingEquiv.prodCongr (InfiniteAdeleRing.ringEquiv_mixedSpace F) (RingEquiv.refl (AutomorphicRepresentationsGL.FiniteAdeles₄ F))

theorem psi_cont : Continuous (psi F) := (GT.San.Xi (K := F)).continuous

theorem psi_symm_cont : Continuous (psi F).symm := by
  have h : ⇑(psi F).symm = ⇑(GT.San.Xi (K := F)).symm := funext fun y =>
    (psi F).symm_apply_eq.2 ((GT.San.Xi (K := F)).apply_symm_apply y).symm
  rw [h]
  exact (GT.San.Xi (K := F)).symm.continuous

theorem psi_alg (x : F) : psi F (algebraMap F (AdeleRing (𝓞 F) F) x) = φK F x := by
  refine Prod.ext ?_ rfl
  refine ((InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp F).symm).trans ?_
  rfl

section
variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ} {D : Datum Kp (Fin N)} {K : Type} [Field K] [NumberField K]
  [Algebra Kp K] (E : Ext D K)

theorem δ_ne : E.δ ≠ 0 := fun h => by
  have e := E.sq
  rw [h, mul_zero] at e
  refine D.nonsq 0 ?_
  rw [mul_zero]
  exact ((algebraMap Kp K).injective (e.symm.trans (map_zero _).symm)).symm

theorem li : LinearIndependent Kp ![(1 : K), E.δ] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  simp only [Algebra.smul_def, mul_one] at h
  have h' := congrArg E.c h
  rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, E.cδ, map_zero] at h'
  have ht : (2 : K) * (algebraMap Kp K t * E.δ) = 0 := by linear_combination h - h'
  have ht' : algebraMap Kp K t = 0 := by
    rcases mul_eq_zero.1 ht with h2 | h2
    · norm_num at h2
    · exact (mul_eq_zero.1 h2).resolve_right (δ_ne E)
  rw [ht', zero_mul, add_zero] at h
  exact ⟨(algebraMap Kp K).injective (h.trans (map_zero _).symm),
    (algebraMap Kp K).injective (ht'.trans (map_zero _).symm)⟩

def bas : Basis (Fin 2) Kp K :=
  basisOfLinearIndependentOfCardEqFinrank (li E) (by rw [Fintype.card_fin, E.deg])

theorem quadraticBasis_zero : bas E 0 = 1 := by simp [bas]
theorem quadraticBasis_one : bas E 1 = E.δ := by simp [bas]

def hom : ArtinGalois.QuasiSplitUnitaryReduction.AKd D.d →+* AdeleRingProduct K where
  toFun z := iA Kp K (psi Kp z.re) + iA Kp K (psi Kp z.im) * φK K E.δ
  map_one' := by
    show iA Kp K (psi Kp 1) + iA Kp K (psi Kp 0) * φK K E.δ = 1
    rw [map_one, map_one, map_zero, map_zero, zero_mul, add_zero]
  map_zero' := by
    show iA Kp K (psi Kp 0) + iA Kp K (psi Kp 0) * φK K E.δ = 0
    rw [map_zero, map_zero, zero_mul, add_zero]
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' z w := by
    have e : φK K E.δ * φK K E.δ = iA Kp K (psi Kp (algebraMap Kp (A Kp) D.d)) := by
      rw [← map_mul, E.sq, psi_alg, adeleMap_algebraMap₄]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero]
    linear_combination (-(iA Kp K (psi Kp z.im) * iA Kp K (psi Kp w.im))) * e

theorem hom_eq (z : ArtinGalois.QuasiSplitUnitaryReduction.AKd D.d) : hom E z = AdelicFrameEquiv (bas E) ![psi Kp z.re, psi Kp z.im] := by
  rw [adelicFrameEquiv_apply, Rb_apply_eq_sum, Fin.sum_univ_two, quadraticBasis_zero, quadraticBasis_one]
  simp [hom]

theorem hom_bij : Function.Bijective (hom E) := by
  have h : ⇑(hom E) = fun z => AdelicFrameEquiv (bas E) ![psi Kp z.re, psi Kp z.im] := funext (hom_eq E)
  rw [h]
  refine (AdelicFrameEquiv (bas E)).bijective.comp ⟨fun z w e => ?_, fun x => ?_⟩
  · exact QuadraticAlgebra.ext ((psi Kp).injective (congrFun e 0)) ((psi Kp).injective (congrFun e 1))
  · exact ⟨⟨(psi Kp).symm (x 0), (psi Kp).symm (x 1)⟩, funext fun i => by fin_cases i <;> simp⟩

def iso : ArtinGalois.QuasiSplitUnitaryReduction.AKd D.d ≃+* AdeleRing (𝓞 K) K :=
  (RingEquiv.ofBijective (hom E) (hom_bij E)).trans (psi K).symm

theorem iso_cont : Continuous (iso E) := by
  refine (psi_symm_cont K).comp ?_
  show Continuous (hom E)
  rw [show ⇑(hom E) = fun z => AdelicFrameEquiv (bas E) ![psi Kp z.re, psi Kp z.im] from funext (hom_eq E)]
  refine (AdelicFrameEquiv (bas E)).continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (psi_cont Kp).comp continuous_re
  · exact (psi_cont Kp).comp continuous_im

theorem iso_symm_cont : Continuous (iso E).symm := by
  have e : ∀ y, ((iso E).symm y).re = (psi Kp).symm ((AdelicFrameEquiv (bas E)).symm (psi K y) 0) ∧
      ((iso E).symm y).im = (psi Kp).symm ((AdelicFrameEquiv (bas E)).symm (psi K y) 1) := fun y => by
    obtain ⟨z, rfl⟩ := (iso E).surjective y
    rw [RingEquiv.symm_apply_apply, show psi K (iso E z) = hom E z from (psi K).apply_symm_apply _, hom_eq,
      ContinuousAddEquiv.symm_apply_apply]
    simp
  refine continuous_induced_rng.2 ?_
  show Continuous fun y => (((iso E).symm y).re, ((iso E).symm y).im)
  simp only [fun y => (e y).1, fun y => (e y).2]
  have c := (AdelicFrameEquiv (bas E)).symm.continuous.comp (psi_cont K)
  exact ((psi_symm_cont Kp).comp ((continuous_apply 0).comp c)).prodMk
    ((psi_symm_cont Kp).comp ((continuous_apply 1).comp c))

theorem iso_rat (z : Q Kp D.d) :
    iso E (ArtinGalois.QuasiSplitUnitaryReduction.φd D.d z) = algebraMap K (AdeleRing (𝓞 K) K) (Ext.toK D E z) := by
  refine (psi K).symm_apply_eq.2 ?_
  rw [psi_alg]
  show iA Kp K (psi Kp (algebraMap Kp (A Kp) z.re)) + iA Kp K (psi Kp (algebraMap Kp (A Kp) z.im)) * φK K E.δ = _
  rw [psi_alg, psi_alg, adeleMap_algebraMap₄, adeleMap_algebraMap₄, ← map_mul, ← map_add]
  rfl
end
end ArtinGaloisProofs.QuadraticAdeleIso

theorem ArtinGalois.QuasiSplitUnitaryReduction.adIso_holds : ArtinGalois.QuasiSplitUnitaryReduction.AdIso := by
  unfold ArtinGalois.QuasiSplitUnitaryReduction.AdIso
  intro Kp _ _ N D K _ _ _ E
  exact ⟨ArtinGaloisProofs.QuadraticAdeleIso.iso E, ArtinGaloisProofs.QuadraticAdeleIso.iso_cont E, ArtinGaloisProofs.QuadraticAdeleIso.iso_symm_cont E, ArtinGaloisProofs.QuadraticAdeleIso.iso_rat E⟩
