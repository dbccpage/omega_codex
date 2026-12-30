import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.HeckeEigenfunction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.CuspidalOrthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.IsobaricData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FrameCalculus
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ReproducedFormModerateGrowth
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.ArchimedeanStandardDatum (GiN ιN SymmetricSpaceGL₂ GeneralLinearDatum₂ fN δN loI)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel Form IsEquivariantForm Frm SqI formSmoothing heckeActionForm IsOrthogonalToCuspForms)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
variable [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem mem_prod' {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {y : GfN E n} :
    eN E n y ∈ prodGL J ↔ ∀ w, SimpleTraceFormula.cp w (e0 E (n + 1) y) ∈ J w := by
  rw [prodGL, Subgroup.mem_iInf]
  rfl
theorem zLev (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) :
    OpenLev (pulledBackGeneralLinearLevel (E := E) (n := n) L) :=
  (ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n l u L S hL).1
theorem lvlMin {J J' : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {S : Finset (Pl E)} (h : IsLev J) (h' : IsLev J')
    (e : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (e' : ∀ w ∉ S, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) :
    TwistedTraceFormula.IsLevel fun w => J w ⊓ J' w := by
  refine ⟨fun w => ⟨(h.1 w).1.inter (h'.1 w).1, inf_le_left.trans (h.1 w).2⟩, S.finite_toSet.subset fun w hw => ?_⟩
  by_contra q
  exact hw (by simp only [e w q, e' w q, inf_idem])
theorem lin (u : GeneralLinearDatum₂ l) {L : ArithmeticGroupCohomology.Level ℂ (GfN E n)} {ψ} (h : IsEquivariantForm u.w u.Γ L ψ) (p) {γ : AutomorphicRepresentationsGL.GA E (Fin (n + 1))} (hγ : γ ∈ u.d.g.Γ) (a) :
    FormEntryFunction₂ u ψ p (γ * a) = FormEntryFunction₂ u ψ p a := by
  have h1 : u.d.g.e γ ∈ u.Γ := ⟨γ, hγ, rfl⟩
  show ψ (u.d.g.e (γ * a)) p = _
  rw [map_mul]
  exact congrFun (h.inv _ h1 _) p
open Classical in
theorem gelfand_eigenvalue_degree_one₂ {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {lam : (E →+* ℂ) → Multiset ℂ} (h : ∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues F τ (lam τ)) (i : AutomorphicRepresentationsGL.CP E) (b : Bool) :
    ∃ c : ℂ, TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (if b then -Complex.I else Complex.I) (AutomorphicRepresentationsGL.jC i)) 1 F = c • F := by
  have hi : (i.1).IsComplex := i.2
  have key : ∀ τ : E →+* ℂ, InfinitePlace.mk τ = i.1 → (b = true ↔ τ = (InfinitePlace.mk τ).embedding) →
      ∃ c : ℂ, TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (if b then -Complex.I else Complex.I) (AutomorphicRepresentationsGL.jC i)) 1 F = c • F := by
    intro τ h1 h2
    have h3 := h τ
    have nr : ¬ (InfinitePlace.mk τ).IsReal := by rw [h1]; exact InfinitePlace.not_isReal_iff_isComplex.2 hi
    rw [TwistedTraceFormula.S.HasGelfandEigenvalues, dif_neg nr] at h3
    obtain ⟨a, -, f, -, -, c, -, h4⟩ := h3 1
    have e1 : (⟨InfinitePlace.mk τ, InfinitePlace.not_isReal_iff_isComplex.1 nr⟩ : AutomorphicRepresentationsGL.CP E) = i := Subtype.ext h1
    rw [e1] at h4
    refine ⟨c, ?_⟩
    by_cases hb : b = true
    · rw [if_pos hb]; rw [if_pos (h2.1 hb)] at h4; exact h4
    · rw [if_neg hb]; rw [if_neg (fun q => hb (h2.2 q))] at h4; exact h4
  cases b
  · refine key (ComplexEmbedding.conjugate (i.1).embedding) ?_ ?_
    · rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
    · simp only [Bool.false_eq_true, false_iff]
      intro q
      rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding] at q
      exact (InfinitePlace.isComplex_iff.1 hi) (ComplexEmbedding.isReal_iff.2 q)
  · refine key (i.1).embedding (InfinitePlace.mk_embedding _) ?_
    simp [InfinitePlace.mk_embedding]
theorem hyp (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} {ψ p}
    {J : ∀ v : Pl E, Subgroup (GLv (Fin (n + 1)) v)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) (hJ : ∀ h : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (∀ v, Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ J v) → ∃ hm : (eN E n ((e0 E (n + 1)).symm h)) ∈ L.K, L.χ ⟨_, hm⟩ = 1)
    (hF : Form u.w u.Γ (pulledBackGeneralLinearLevel L) ψ) (hc : Continuous (FormEntryFunction₂ u ψ p)) (hne : ∃ a, FormEntryFunction₂ u ψ p a ≠ 0)
    (hm : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) (FormEntryFunction₂ u ψ p)) (hs : TwistedTraceFormula.S.HUm (FormEntryFunction₂ u ψ p)) (hk : AutomorphicRepresentationsGL.IsRightTranslationFinite (TwistedTraceFormula.S.ArchimedeanMaximalCompactSet E (n + 1)) (FormEntryFunction₂ u ψ p))
    {lam : (E →+* ℂ) → Multiset ℂ} (hA : ∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues (FormEntryFunction₂ u ψ p) τ (lam τ)) (hP : IsOrthogonalToCuspForms u.d.g ψ) : TwistedTraceFormula.S.Hyp J (FormEntryFunction₂ u ψ p) := by
  have hsm : ∀ (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => FormEntryFunction₂ u ψ p (a * AutomorphicRepresentationsGL.jC w g) := fun w a => TwistedTraceFormula.S.BorelEquivariantFunctions.smoothG_complexPlace_of_uniform_moderate_growth w hs a
  obtain ⟨κ, hκ⟩ := exists_splitCentre_exponent (FormEntryFunction₂ u ψ p) hsm fun i b => gelfand_eigenvalue_degree_one₂ hA i b
  refine ⟨hc, hne, hm, fun γ a => lin u hF.1 p (Subgroup.mem_sup_left ⟨γ, rfl⟩) a, fun h hh a => ?_, hk,
    fun w => ((noRealT (E := E)).false w).elim, hsm, ?_⟩
  · obtain ⟨hm1, hm2⟩ := hJ h hh
    have e : u.d.g.e ((1, h) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) = (1, (e0 E (n + 1)).symm h) :=
      Prod.ext (by simp [eH_fst_eq_eI]) (by simp [eH_snd_eq_symm_snd])
    have e2 : u.d.g.e (a * ((1, h) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))) = ((u.d.g.e a).1, (u.d.g.e a).2 * (e0 E (n + 1)).symm h) := by
      rw [map_mul, e]
      exact Prod.ext (mul_one _) rfl
    have l1 := hF.1.lev ⟨(e0 E (n + 1)).symm h, hm1⟩ (u.d.g.e a)
    have l2 : (pulledBackGeneralLinearLevel L).χ ⟨(e0 E (n + 1)).symm h, hm1⟩ = 1 := hm2
    rw [l2] at l1
    show ψ _ p = _
    rw [e2]
    exact congrFun (l1.trans (by simp)) p
  · intro μ₁ D₁ m1 m2 φ f1 f2 f3 f4
    exact integral_mul_conj_cuspForm_eq_zero u.d (FormEntryFunction₂ u ψ p) κ hc hne (fun γ hγ a => lin u hF.1 p hγ a) hκ (fun φ a b => hP p φ ⟨a.1, a.2.1, a.2.2.1, b⟩) μ₁ D₁ m1 m2 φ f1 f3 f4 f2
theorem fzCont (u : GeneralLinearDatum₂ l) {L : ArithmeticGroupCohomology.Level ℂ (GfN E n)} {ψ} (ho : OpenLev L) (hF : Form u.w u.Γ L ψ) (p) : Continuous (FormEntryFunction₂ u ψ p) := by
  have c := AutomorphicCohomology.FormSmoothnessContinuity.cont0 u.w (Γ := u.Γ) (L := L) ho ⟨hF.1, fun y => (hF.2 y).cont⟩
  exact (continuous_apply p).comp (c.comp (ArtinGalois.ArchimedeanStandardDatum.eH E n).continuous)
theorem psiN_main : ArtinGalois.ArchimedeanStandardDatum.NoncuspidalHarmonicEigenformStatement := by
  intro hT hD hW hEP hC hS E _ _ n _ _ l u L S ψ c hL hF h1 h2 hq hp hΦ hne hk
  have ho : OpenLev (pulledBackGeneralLinearLevel (E := E) (n := n) L) := zLev u hL
  obtain ⟨Φ, eΦ, sΦ⟩ := id hΦ
  have hne' : ∃ p a, FormEntryFunction₂ u ψ p a ≠ 0 := by
    by_contra q
    simp only [not_exists, not_not] at q
    refine hne (funext fun x => funext fun p => ?_)
    have := q p ((ArtinGalois.ArchimedeanStandardDatum.eH E n).symm x)
    simpa [FormEntryFunction₂] using this
  obtain ⟨p, a0, ha0⟩ := hne'
  obtain ⟨hm, hs⟩ := zGrowM u ho hF hq eΦ sΦ p
  obtain ⟨dg, hdg⟩ := zKt u
  obtain ⟨hkt, hfu⟩ := hdg _ ψ hF.1 p
  have hA := hW hEP hC hS E n l u (pulledBackGeneralLinearLevel L) ψ ho hF h1 h2 hq hΦ p
  obtain ⟨J1, l1, e1, m1⟩ := hL.prod
  obtain ⟨J2, l2, m2, c2⟩ := hL.ker
  have lv := lvlMin l1 l2 m1 m2
  have hJS : ∀ v ∉ S, J1 v ⊓ J2 v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)) := fun v hv => by simp only [m1 v hv, m2 v hv, inf_idem]
  refine zData hT hD l (fun v => J1 v ⊓ J2 v) S (FormEntryFunction₂ u ψ p) c dg lv hJS ?_ hs hkt hA fun v hv k hk' a =>
    zHk u L S ψ v k (c v k) (hk v hv k hk') p a
  refine hyp u hL (fun h hh => ?_) hF (fzCont u ho hF p) ⟨a0, ha0⟩ hm hs hfu hA hp
  have hm1 : eN E n ((e0 E (n + 1)).symm h) ∈ prodGL J1 := mem_prod'.2 (fun w => by
    simp only [ContinuousMulEquiv.apply_symm_apply]
    exact (hh w).1)
  have hm2 : eN E n ((e0 E (n + 1)).symm h) ∈ prodGL J2 := mem_prod'.2 (fun w => by
    simp only [ContinuousMulEquiv.apply_symm_apply]
    exact (hh w).2)
  have hmK : eN E n ((e0 E (n + 1)).symm h) ∈ L.K := e1 ▸ hm1
  exact ⟨hmK, c2 ⟨_, hmK⟩ hm2⟩
end ArtinGaloisProofs.ReproducedFormModerateGrowth
