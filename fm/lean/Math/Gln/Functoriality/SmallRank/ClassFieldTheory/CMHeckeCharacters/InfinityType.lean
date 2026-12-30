import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.UnramifiedExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC Hecke Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CMHeckeCharacter
open UnitaryTraceFormula.UnramifiedReciprocity
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem finiteAdeleConj_eq_map (y : FiniteAdeles₄ E) : cM E y = AutomorphicRepresentationsGL.afH (AutomorphicRepresentationsGL.cc0 E) y :=
  congrFun (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (DefiniteUnitaryGroup.cont_c (UnitaryLift.cA E)) AutomorphicRepresentationsGL.continuous_finiteAdeleTransport (funext fun a => by
    show (UnitaryLift.cA E).c (algebraMap E (FiniteAdeles₄ E) a) = AutomorphicRepresentationsGL.afH (AutomorphicRepresentationsGL.cc0 E) (algebraMap E (FiniteAdeles₄ E) a)
    rw [AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap]
    exact (UnitaryLift.cA E).ext a)) y
theorem ideleConj_eq_transport (x : IdeleGroup₃ E) : cI E x = AutomorphicRepresentationsGL.cjI (AutomorphicRepresentationsGL.cc0 E) x :=
  Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun i => (AutomorphicRepresentationsGL.ideleConj_complexConj_complex x i).symm)) (Units.ext (finiteAdeleConj_eq_map _))
def hk (ψ : IdeleGroup₃ E →* ℂˣ) (hc : Continuous ψ) (h : ∀ q, ψ (fI E (principalIdele₂ E q)) = 1) : Hecke E :=
  ⟨ψ.comp (fI E), hc.comp continuous_divIdeleConj, h⟩
theorem csd_hk_cusp (ψ : IdeleGroup₃ E →* ℂˣ) (hc h) : UnitaryBaseChange.IsConjugateSelfDual₂ (hk ψ hc h).cusp := by
  show (hk ψ hc h).cusp.cj (AutomorphicRepresentationsGL.cc0 E) = _
  rw [LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp, LocalCoefficients.Lift.cusp_dual]
  refine congrArg Hecke.cusp (Hecke.ext' fun x => ?_)
  rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.heckeConj_apply, ← ideleConj_eq_transport]
  show ((ψ (fI E (cI E x)) : ℂˣ) : ℂ) = (((ψ (fI E x)) ^ (-1 : ℤ) : ℂˣ) : ℂ)
  rw [fI_cI_eq_inv, map_inv, zpow_neg_one]
theorem sI_div_uC (z : ℂˣ) : sI (z / uC z) = uC z / z := by
  refine Units.ext ?_
  rw [val_normDivSelf]
  have z0 := z.ne_zero
  have c0 : (starRingEnd ℂ) (z : ℂ) ≠ 0 := (map_ne_zero _).2 z0
  simp only [Units.val_div_eq_div_val, AutomorphicRepresentationsGL.unitsConj_val, norm_div, Complex.norm_conj]
  rw [div_self (norm_ne_zero_iff.2 z0)]
  field_simp
  simp
def tH (b : CP E → ℤ) : IdeleGroup₃ E →* ℂˣ := MonoidHom.mk' (fun x => ∏ i, sI (x.1.2 i) ^ b i) fun x y => by
  simp [mul_zpow, Finset.prod_mul_distrib]
theorem tH_apply (b : CP E → ℤ) (x : IdeleGroup₃ E) : tH b x = ∏ i, sI (x.1.2 i) ^ b i := rfl
theorem tH_cont (b : CP E → ℤ) : Continuous (tH b) := continuous_finsetProd _ fun i _ =>
  (continuous_sI.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))).zpow _
theorem norm_tH (b : CP E → ℤ) (x : IdeleGroup₃ E) : ‖(tH b x : ℂ)‖ = 1 := by
  rw [tH_apply, Units.coe_prod, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_normDivSelf, one_zpow]
theorem tH_fin (b : CP E → ℤ) (i : CP E) (z : ℂˣ) : tH b (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ b i := by
  have e : ∀ j, (fI E ((1, Pi.mulSingle i z), 1)).1.2 j = (Pi.mulSingle i (z / uC z) : CP E → ℂˣ) j := fun j => by
    by_cases h : j = i
    · subst h
      simp [divIdeleConj_apply, cI]
    · simp [divIdeleConj_apply, cI, Pi.mulSingle_eq_of_ne h]
  rw [tH_apply, Finset.prod_eq_single i (fun j _ h => by rw [e, Pi.mulSingle_eq_of_ne h, map_one, one_zpow]) (by simp), e,
    Pi.mulSingle_eq_same, sI_div_uC]
theorem wt_z (χ : Hecke E) (a : (E →+* ℂ) → ℤ)
    (h : ∀ (φ : E →+* ℂ) (z : ℂˣ), χ.χ (AutomorphicRepresentationsGL.iE φ z) = z ^ (-a φ) * uC z ^ (-a (AutomorphicRepresentationsGL.conjugation₂ φ))) : χ.cusp.Wt fun τ _ => a τ := fun φ =>
  ⟨antitone_const, by
    rw [LocalCoefficients.Lift.inf_eq_pz_parE, χ.embeddingParam_cusp_eq LocalCoefficients.locInf φ (-a φ - -a (AutomorphicRepresentationsGL.conjugation₂ φ)) ((((-a φ : ℤ) : ℂ) + (-a (AutomorphicRepresentationsGL.conjugation₂ φ) : ℤ)) / 2) fun z => ?_]
    rotate_left
    · rw [← LocalCoefficients.Lift.zpow_mul_uC_zpow_eq_chC (-a φ) (-a (AutomorphicRepresentationsGL.conjugation₂ φ)), h φ z]
    · simp [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.rhoB]; ring⟩
theorem coh (ψ : IdeleGroup₃ E →* ℂˣ) (hc h) (a : (E →+* ℂ) → ℤ) (ha : ∀ τ, a (AutomorphicRepresentationsGL.conjugation₂ τ) = -a τ) (hn : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hi : ∀ (i : CP E) (z : ℂˣ), ψ (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ a i.1.embedding) :
    (hk ψ hc h).cusp.Unitary ∧ UnitaryBaseChange.IsConjugateSelfDual₂ (hk ψ hc h).cusp ∧ (hk ψ hc h).cusp.Wt fun τ _ => a τ := by
  refine ⟨(Hecke.unitary_iff _).2 fun x => hn _, csd_hk_cusp ψ hc h, wt_z _ a fun φ z => ?_⟩
  have e0 : ∀ (i : CP E) (z : ℂˣ), (hk ψ hc h).χ (AutomorphicRepresentationsGL.iC i z) = (uC z / z) ^ a i.1.embedding := fun i z => hi i z
  rcases AutomorphicRepresentationsGL.emb_tri φ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact isEmptyElim w
  · rw [AutomorphicRepresentationsGL.iE, AutomorphicRepresentationsGL.embeddingCases_complex, e0, ha, neg_neg, div_zpow, zpow_neg, div_eq_mul_inv, mul_comm]
  · rw [AutomorphicRepresentationsGL.iE, AutomorphicRepresentationsGL.embeddingCases_conj, e0, AutomorphicRepresentationsGL.embeddingConj_embeddingConj, ha, neg_neg, AutomorphicRepresentationsGL.uC_involutive, div_zpow, zpow_neg, div_eq_mul_inv]
theorem infinityTypeChar_divIdeleConj_localIdele (b : CP E → ℤ) {w : Pl E} (x : (Fv E w)ˣ) : tH b (fI E (localIdeleEmbedding₂ w x)) = 1 := by
  rw [tH_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  have : (fI E (localIdeleEmbedding₂ w x)).1.2 i = 1 := by simp [divIdeleConj_apply, cI, AutomorphicRepresentationsGL.localIdeleEmbedding₂]
  rw [this, map_one, one_zpow]
theorem loc_eq_one_of_divIdeleConj_localIdele (ψ : IdeleGroup₃ E →* ℂˣ) (hc h) {w : Pl E} (x : (Fv E w)ˣ) (e : ψ (fI E (localIdeleEmbedding₂ w x)) = 1) : (hk ψ hc h).loc w x = 1 := by
  rw [Hecke.loc_apply]; exact e
end UnitaryTraceFormula.CMHeckeCharacter
