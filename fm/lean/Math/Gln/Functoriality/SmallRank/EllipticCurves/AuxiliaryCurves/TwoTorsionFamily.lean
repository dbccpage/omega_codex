import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.BasisCover
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.AuxiliaryCurve
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GoodReductionTorsion
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnramifiedApproximation
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.Curves.MoretBailly.LocalFields
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.PerfectQuotients
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.QuadraticFields
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FieldChoice
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Descent
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedInductionDatum
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.CongruentSumCuspidal
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FieldExtensionData
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.CurveExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.UnramifiedCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.GaloisClosure
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FiniteLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.HilbertIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CyclotomicDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.ResidueDegrees
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.UnramifiedCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.UnramifiedCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CrystallineAutomorphy
section
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.TwoTorsionCurveFamily
open MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.SimpleRootsOfFibre MoretBaillyTheory.PlaneModelOfCover MoretBaillyTheory.AbsoluteGaloisTransfer ModularityOverCMFields.Y ModularityOverCMFields.TorsionCoverOpenness
open TotallyRealModularity.P (cv)

def wf {R : Type} [CommRing R] (t : R) : WeierstrassCurve R := ⟨0, t, 0, t ^ 2 - 1, t ^ 3 - t⟩

lemma wf_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R) : (wf t).map f = wf (f t) := by
  ext <;> simp [wf]

lemma wf_disc {R : Type} [CommRing R] (t : R) : (wf t).Δ = 64 * (2 * t ^ 2 - 1) ^ 2 * (1 - t ^ 2) := by
  simp only [wf, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma wf_fam {F : Type} [Field F] [CharZero F] : Fam (wf (X : F[X])) where
  a₁ := rfl
  a₃ := rfl
  s₂ := by simp [wf]
  s₄ := by simp [wf]
  s₆ := by simp [wf, Odd.neg_pow (by decide : Odd 3)]; ring
  z₄ := by simp [wf]
  n₂ := by simp [wf]
  n₄ := by simp [wf]
  n₆ := by simp [wf]
  d₆ := by simp [wf]

def rationalParameterCurve (a : ℚ) : WeierstrassCurve Qb := cv ((-2 * a : ℚ) : Qb) ((2 * a ^ 2 - 1 : ℚ) : Qb)

lemma twoTorsionCurve_discriminant (a : ℚ) : (rationalParameterCurve a).Δ = 64 * (2 * (a : Qb) ^ 2 - 1) ^ 2 * (1 - (a : Qb) ^ 2) := by
  unfold rationalParameterCurve TotallyRealModularity.P.cv
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

def tv (a : Qb) : WeierstrassCurve.VariableChange Qb := ⟨1, -a, 0, 0⟩

lemma twoTorsionCurve_eq_smul (a : ℚ) : rationalParameterCurve a = tv (a : Qb) • wf (a : Qb) := by
  unfold rationalParameterCurve TotallyRealModularity.P.cv
  ext <;> simp [tv, wf, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;> ring

lemma tr_iso (a : ℚ) (V : WeierstrassCurve Qb) (hV : V = wf (a : Qb)) :
    ∃ e : Pt (rationalParameterCurve a) ≃+ Pt V, ∀ (σ : G) P, e (pm _ _ σ P) = pm _ _ σ (e P) := by
  subst hV
  obtain ⟨e, -, h⟩ := (EllipticTateModule.pointMap_additivity_holds Qb Qb (wf (a : Qb))).2 (tv a) (rationalParameterCurve a) (twoTorsionCurve_eq_smul a)
  refine ⟨e, fun σ P => h (σ : Qb →+* Qb) ?_ ?_ P⟩
  · rw [wf_map, map_ratCast]
  · ext <;> simp [tv, WeierstrassCurve.VariableChange.map]

lemma isTorsionBasis_comp_addEquiv {V V' : WeierstrassCurve Qb} (e : Pt V ≃+ Pt V') {n : ℕ} {β : (Fin 2 → ZMod n) →+ Pt V} (h : IsTorsionBasis₂ V n β) :
    IsTorsionBasis₂ V' n (e.toAddMonoidHom.comp β) := by
  refine ⟨e.injective.comp h.1, fun P hP => ?_⟩
  obtain ⟨m, hm⟩ := h.2 (e.symm P) (by rw [← map_nsmul, hP, map_zero])
  exact ⟨m, by simp [hm]⟩

lemma bot_sq : ¬ IsSquare (-1 : (⊥ : Fld)) := by
  rintro ⟨x, hx⟩
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 x.2
  have h : ((-1 : ℚ) : Qb) = ((q * q : ℚ) : Qb) := by
    have := congrArg (Subtype.val) hx
    simp only [IntermediateField.coe_neg, IntermediateField.coe_one, IntermediateField.coe_mul] at this
    push_cast
    rw [this, ← hq]
    simp
  have h2 : (-1 : ℚ) = q * q := by exact_mod_cast h
  nlinarith [mul_self_nonneg q]

end ModularityOverCMFields.TwoTorsionCurveFamily
end
end
section
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.TwoTorsionCurveFamily
open MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.SimpleRootsOfFibre MoretBaillyTheory.PlaneModelOfCover MoretBaillyTheory.AbsoluteGaloisTransfer ModularityOverCMFields.Y ModularityOverCMFields.TorsionCoverOpenness
open TotallyRealModularity.P (cv)

def r1 (l : Fin 2 → ℕ) : ∀ i, Rep 2 (ZMod (l i)) := fun _ _ => 1

lemma r1_fz (l : Fin 2 → ℕ) (i : Fin 2) (H : Subgroup G) : IsOpenKernelHom H (r1 l i) :=
  ⟨fun _ _ _ _ => by simp [r1], ⊥, inferInstance, fun _ _ => rfl⟩

section act
variable {F : Fld} (W : WeierstrassCurve F[X]) {l : Fin 2 → ℕ}
  (hl : ∀ i, (l i).Prime) (hΔ : (gen Qb W).Δ ≠ 0) (hr : ∀ i, IsHom (Gal F) (r1 l i))

lemma act_val (g : ArithmeticGaloisGroup F Qb) (α : Tp (gen Qb W) l) (i : Fin 2) (m : Fin 2 → ZMod (l i)) :
    (twistedAction₂ W (r1 l) EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hl hΔ hr g α).1 i m = pm _ _ g.1 (α.1 i m) := by
  have h := twistedMap_spec W (r1 l) EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hl hΔ g α i m
  rw [twistedAction_apply]
  simpa [r1, Units.val_one, one_mulVec] using h

def sgH : ArithmeticGaloisGroup F Qb →* G where
  toFun := constantFieldAction
  map_one' := constantFieldAction_one
  map_mul' := constantFieldAction_mul

lemma sign_eq_one_of_geometric (g : ArithmeticGaloisGroup F Qb) (hg : Geo g.1) : constantFieldAction g = 1 :=
  constantFieldAction_eq_of_induces fun q => by
    rw [hg q]
    congr 1
    exact (Polynomial.map_id (R := Qb)).symm

variable (Y : Fld) [Normal ℚ Y]

def ph : ArithmeticGaloisGroup F Qb →* Equiv.Perm (Tp (gen Qb W) l) × (Y ≃ₐ[ℚ] Y) :=
  (twistedAction₂ W (r1 l) EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hl hΔ hr).prod ((AlgEquiv.restrictNormalHom Y).comp sgH)

omit [Normal ℚ Y] in
lemma exists_normal_finiteDimensional_ge [FiniteDimensional ℚ Y] : ∃ Y' : Fld, Normal ℚ Y' ∧ FiniteDimensional ℚ Y' ∧ Y ≤ Y' := by
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  exact ⟨IntermediateField.normalClosure ℚ Y Qb, _root_.normalClosure.normal ℚ Y Qb, inferInstance,
    IntermediateField.le_normalClosure Y⟩

lemma fix_Y {σ : G} (h : AlgEquiv.restrictNormalHom Y σ = 1) : σ ∈ Gal Y :=
  AbsoluteGaloisTransfer.mem_Gal.2 fun z hz => by
    have e := AlgEquiv.restrictNormal_commutes σ Y ⟨z, hz⟩
    rw [show σ.restrictNormal Y = 1 from h] at e
    exact e.symm

lemma exists_finset_ph_eq_one [FiniteDimensional ℚ Y] [Finite (Tp (gen Qb W) l)] [∀ i, NeZero (l i)] (hL : TwoOddPrimesLevelData F l (r1 l)) :
    ∃ T : Finset (AlgClosureRatFunc Qb), ∀ g : ArithmeticGaloisGroup F Qb, (∀ z ∈ T, g.1 z = z) → ph W hl hΔ hr Y g = 1 := by
  obtain ⟨T₁, h₁⟩ := open_action_of_cover hL (cov_act W (r1 l) EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hl hΔ hr)
  obtain ⟨S, hS⟩ := ex_gen Y inferInstance
  refine ⟨T₁ ∪ S.image (cH Qb), fun g hg => Prod.ext (h₁ g fun z hz => hg z (Finset.mem_union_left _ hz)) ?_⟩
  have hm : constantFieldAction g ∈ Gal Y := hS _ fun z hz => cH_injective _ _ (by
    rw [show constantFieldAction g z = ind g z from rfl, ← ind_spec]
    exact hg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  have e := AlgEquiv.restrictNormal_commutes (constantFieldAction g) Y x
  exact e.trans (AbsoluteGaloisTransfer.mem_Gal.1 hm _ x.2)
end act

variable {W : WeierstrassCurve (⊥ : Fld)[X]}

lemma ex_h (hf : Fam W) {l : Fin 2 → ℕ} (hl : ∀ i, (l i).Prime ∧ l i ≠ 2) (hne : l 0 ≠ l 1) (α : Tp (gen Qb W) l)
    (S : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i))) (hS : ∀ i, (S i).det = 1) :
    ∃ h : ArithmeticGaloisGroup (⊥ : Fld) Qb, Geo h.1 ∧ ∀ i m, pm _ _ h.1 (α.1 i m) = α.1 i (S i *ᵥ m) := by
  obtain ⟨h₀, g₀, e₀, t₀⟩ := mon' (⊥ : Fld) Qb W bot_sq hf (l 0) (l 1) (hl 0).1 (hl 1).1 (hl 0).2 (hl 1).2 hne
    (α.1 0) (α.2 0) (S 0) (hS 0)
  obtain ⟨h₁, g₁, e₁, t₁⟩ := mon' (⊥ : Fld) Qb W bot_sq hf (l 1) (l 0) (hl 1).1 (hl 0).1 (hl 1).2 (hl 0).2 hne.symm
    (α.1 1) (α.2 1) (S 1) (hS 1)
  let a₀ : ArithmeticGaloisGroup (⊥ : Fld) Qb := ⟨h₀, fun p => g₀ _⟩
  let a₁ : ArithmeticGaloisGroup (⊥ : Fld) Qb := ⟨h₁, fun p => g₁ _⟩
  refine ⟨a₀ * a₁, fun p => ?_, ?_⟩
  · show h₀ (h₁ _) = _
    rw [g₁, g₀]
  · have hc : ∀ P, pm _ _ (a₀ * a₁).1 P = pm _ _ h₀ (pm _ _ h₁ P) := fun P =>
      pointMap_comp₃ EllipticTateModule.pointMap_additivity_holds (generic_ok_of_arithmeticAut W a₀) (generic_ok_of_arithmeticAut W a₁) P
    refine Fin.forall_fin_two.2 ⟨fun m => ?_, fun m => ?_⟩
    · have e := e₀ m
      simp only [one_mulVec] at e
      rw [hc, t₁ _ (tors _ _), e]
    · have e := e₁ m
      simp only [one_mulVec] at e
      rw [hc, ← e, t₀ _ (tors _ _)]

theorem core (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (l : Fin 2 → ℕ) (hl : ∀ i, (l i).Prime ∧ l i ≠ 2) (hne : l 0 ≠ l 1) (Y : Fld)
    (hY : FiniteDimensional ℚ Y) : ∃ a : ℚ, (rationalParameterCurve a).Δ ≠ 0 ∧
      ∀ β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (rationalParameterCurve a), (∀ i, IsTorsionBasis₂ _ _ (β i)) →
      ∀ S : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)), (∀ i, (S i).det = 1) →
        ∃ g ∈ Gal Y, ∀ i, Eqv _ (β i) 1 g (S i) := by
  have := charZero_functionField_closure
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have : ∀ i, NeZero (l i) := fun i => ⟨(hl i).1.ne_zero⟩
  have hlp := fun i => (hl i).1
  let W : WeierstrassCurve (⊥ : Fld)[X] := wf X
  have hsp : ∀ a : Qb, spc Qb W a = wf a := fun a => by
    simp only [spc, W, wf_map, coe_eval₂RingHom, eval₂_X]
  have hL : TwoOddPrimesLevelData ⊥ l (r1 l) := ⟨inferInstance, hl, hne, fun i => r1_fz l i _⟩
  have hr : ∀ i, IsHom (Gal (⊥ : Fld)) (r1 l i) := fun i => (hL.fz i).1
  obtain ⟨p₂⟩ := (placeExtension_holds Qb).1 2
  have h2 : (spc Qb W 2).Δ ≠ 0 := by
    rw [hsp, wf_disc]
    norm_num
  have hΔ : (gen Qb W).Δ ≠ 0 := (torsionBasisReduction_holds.2 _ Qb W 2 p₂ h2).1
  have : Finite (Tp (gen Qb W) l) := finite_torsionBasisTuples torsionBasisReduction_holds hlp hΔ
  obtain ⟨Y', hN, hFD, hle⟩ := exists_normal_finiteDimensional_ge Y
  have hd : W.Δ ≠ 0 := fun h => by
    have e := congrArg (eval 0) h
    simp only [W, wf_disc] at e
    norm_num at e
  obtain ⟨a, p, hda, -, hrng⟩ := hi (⊥ : Fld) Qb _ (ph W hlp hΔ hr Y') (exists_finset_ph_eq_one W hlp hΔ hr Y' hL) W.Δ hd
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 a.2
  have hq' : algebraMap (⊥ : Fld) Qb a = (q : Qb) := by
    rw [← eq_ratCast (algebraMap ℚ Qb) q, hq]
    rfl
  have hdq : (64 * (2 * (q : Qb) ^ 2 - 1) ^ 2 * (1 - (q : Qb) ^ 2)) ≠ 0 := by
    intro h
    refine hda ?_
    have hev : eval a W.Δ = 64 * (2 * a ^ 2 - 1) ^ 2 * (1 - a ^ 2) := by simp [W, wf_disc]
    apply (algebraMap (⊥ : Fld) Qb).injective
    rw [hev, map_zero]
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, hq']
    exact h
  have hsa : (spc Qb W (algebraMap (⊥ : Fld) Qb a)).Δ ≠ 0 := by
    rw [hsp, wf_disc, hq']
    exact hdq
  refine ⟨q, by rw [twoTorsionCurve_discriminant]; exact hdq, fun β hβ S hS => ?_⟩
  obtain ⟨r₀, R, hh⟩ := ex_red (l := l) W EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hlp p hsa
  obtain ⟨e, he⟩ := tr_iso q (spc Qb W (algebraMap (⊥ : Fld) Qb a)) (by rw [hsp, hq'])
  obtain ⟨α₀, hα₀⟩ := hh.bij.2 ⟨fun i => e.toAddMonoidHom.comp (β i), fun i => isTorsionBasis_comp_addEquiv e (hβ i)⟩
  have hβα : ∀ i m, r₀ (α₀.1 i m) = e (β i m) := fun i m => by
    rw [← hh.hr, hα₀]
    rfl
  obtain ⟨h, hgeo, hact⟩ := ex_h wf_fam hl hne α₀ S hS
  obtain ⟨g, hpres, hg⟩ := hrng _ ⟨h, rfl⟩
  have hg1 : twistedAction₂ W (r1 l) EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hlp hΔ hr g = twistedAction₂ W (r1 l) EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds hlp hΔ hr h := congrArg Prod.fst hg
  have hg2 : AlgEquiv.restrictNormalHom Y' (constantFieldAction g) = AlgEquiv.restrictNormalHom Y' (constantFieldAction h) := congrArg Prod.snd hg
  rw [sign_eq_one_of_geometric h hgeo, map_one] at hg2
  have hmem : constantFieldAction g ∈ Gal Y := by
    have h' := fix_Y Y' hg2
    exact AbsoluteGaloisTransfer.mem_Gal.2 fun z hz => AbsoluteGaloisTransfer.mem_Gal.1 h' z (hle hz)
  have hdec : DecOn p g.1 Set.univ (constantFieldAction g) := ⟨hpres, fun c _ => by
    have := induces_constantFieldAction g (C c)
    simpa using this⟩
  obtain ⟨s, es, hs, key, -⟩ := dec_s p g hdec
  refine ⟨constantFieldAction g, hmem, fun i m => ?_⟩
  simp only [one_mulVec]
  apply e.injective
  have h1 : α₀.1 i (S i *ᵥ m) = pm (gen Qb W) (gen Qb W) g.1 (α₀.1 i m) := by
    refine (hact i m).symm.trans ?_
    rw [← act_val W hlp hΔ hr g, hg1, act_val W hlp hΔ hr h]
  rw [he, ← hβα, ← hβα, h1, ← es]
  exact hh.he _ _ (generic_ok_of_arithmeticAut W g) (ok_spc_of_fixed W s hs) key (l i) _ (NeZero.ne _) (tors _ _)

def pr2 {A : Fin 2 → Type} (x : A 0) (y : A 1) : ∀ i, A i :=
  fun i => Fin.cases (motive := A) x (fun j => Fin.cases (motive := fun j => A j.succ) y (fun k => k.elim0) j) i
end ModularityOverCMFields.TwoTorsionCurveFamily
namespace ModularityOverCMFields.U
open ModularityOverCMFields.TwoTorsionCurveFamily

theorem manyCOf : ManyCOf := by
  intro hi l Y hl h5 hY
  obtain ⟨a, hΔ, h⟩ := core hi ![l, 3] (Fin.forall_fin_two.2 ⟨⟨hl, by simp; omega⟩, ⟨Nat.prime_three, by simp⟩⟩)
    (by simp; omega) Y hY
  refine ⟨-2 * a, 2 * a ^ 2 - 1, hΔ, fun β β' hβ hβ' s s' hs hs' => ?_⟩
  obtain ⟨g, hg, e⟩ := h (pr2 (A := fun i => (Fin 2 → ZMod (![l, 3] i)) →+ Pt (rationalParameterCurve a)) β β')
    (Fin.forall_fin_two.2 ⟨hβ, hβ'⟩) (pr2 (A := fun i => Matrix (Fin 2) (Fin 2) (ZMod (![l, 3] i))) s s')
    (Fin.forall_fin_two.2 ⟨hs, hs'⟩)
  exact ⟨g, hg, e 0, e 1⟩
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField WeierstrassCurve MoretBaillyTheory MoretBaillyTheory.WeierstrassNormalFormTorsion MoretBaillyTheory.TorsionBasisGaloisMatrices
open EllipticTateModule TotallyRealModularity.PotentialModularityFields₂ TotallyRealModularity.SolubleFieldChebotarev
noncomputable section
namespace ModularityOverCMFields.TwoTorsionFamily

theorem gb (g : G) : g ∈ Gal ⊥ := by simp [Gal]
theorem ker_fld {l : ℕ} {R : Rep 2 (ZMod l)} (z : IsOpenKernelHom (Gal ⊥) R) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ g ∈ Gal N, R g = 1 := by
  obtain ⟨N, fN, e⟩ := TotallyRealModularity.AbelianSurfaceAuxiliary.AuxiliaryCurveSolubleStep.kf z inferInstance
  have h := z.1
  refine ⟨N, fN, ⟨bot_le, fun g _ x hx => (e _).2 ⟨gb _, ?_⟩⟩, fun g hg => ((e g).1 hg).2⟩
  rw [h _ (gb _) _ (gb _), h _ (gb _) _ (gb _), ((e x).1 hx).2, mul_one, ← h _ (gb _) _ (gb _), mul_inv_cancel, hom_one h]
theorem curve_definedOver_bot (a₂ a₄ : ℚ) (h : (TotallyRealModularity.P.cv (a₂ : Qb) a₄).Δ ≠ 0) : IsEllipticCurveOver ⊥ (TotallyRealModularity.P.cv (a₂ : Qb) a₄) := by
  have m : ∀ q : ℚ, (q : Qb) ∈ (⊥ : Fld) := fun q => IntermediateField.mem_bot.2 ⟨q, by simp⟩
  exact ⟨inferInstance, (⊥ : Fld).zero_mem, m a₂, (⊥ : Fld).zero_mem, m a₄, (⊥ : Fld).zero_mem, h⟩
theorem t3 (d : ZMod 3) (h : d ≠ 0) : ∃ T : Matrix (Fin 2) (Fin 2) (ZMod 3), T.det = d ∧
    ∀ (w : Fin 2 → ZMod 3) (c : ZMod 3), T *ᵥ w = c • w → w = 0 := by
  have key1 : ∀ a b c : ZMod 3, -b = c * a → a = c * b → a = 0 ∧ b = 0 := by decide
  have key2 : ∀ a b c : ZMod 3, b = c * a → a + 2 * b = c * b → a = 0 ∧ b = 0 := by decide
  have hd : d = 1 ∨ d = 2 := by revert d; decide
  rcases hd with rfl | rfl
  · refine ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two], fun w c e => ?_⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    obtain ⟨x, y⟩ := key1 _ _ _ e0 e1
    ext i; fin_cases i <;> simp [x, y]
  · refine ⟨!![0, 1; 1, 2], by simp [Matrix.det_fin_two]; decide, fun w c e => ?_⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    obtain ⟨x, y⟩ := key2 _ _ _ e0 e1
    ext i; fin_cases i <;> simp [x, y]
theorem not_isRoot_charpoly_of_no_eigenvector {W : WeierstrassCurve Qb} {β β' : (Fin 2 → ZMod 3) →+ Pt W} (h : IsTorsionBasis₂ W 3 β) (h' : IsTorsionBasis₂ W 3 β') {f : Qb → Qb}
    {T M : Matrix (Fin 2) (Fin 2) (ZMod 3)} (eT : ∀ (w : Fin 2 → ZMod 3) (c : ZMod 3), T *ᵥ w = c • w → w = 0)
    (hT : Eqv W β 1 f T) (hM : Eqv W β' 1 f M) (c : ZMod 3) : ¬ M.charpoly.IsRoot c := fun hc => by
  have hd : (Matrix.scalar (Fin 2) c - M).det = 0 := by rw [← Matrix.eval_charpoly]; exact hc
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have eM : M *ᵥ v = c • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have t : 3 • β' v = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 3)]
    have : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [this, zero_smul, map_zero]
  obtain ⟨w, hw⟩ := h.2 _ t
  have a1 := hM v
  have a2 := hT w
  simp only [Matrix.one_mulVec] at a1 a2
  have cv' : ∀ (b : (Fin 2 → ZMod 3) →+ Pt W) (u : Fin 2 → ZMod 3), b (c • u) = c.val • b u := fun b u => by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
  rw [hw, ← a1, eM, cv', ← hw, ← cv' β] at a2
  have w0 := eT w c (h.1 a2)
  rw [w0, map_zero] at hw
  exact hv (h'.1 (by rw [← hw, map_zero]))
def Tor (l : ℕ) (a : ℚ × ℚ) (φ : G) (g : GL (Fin 2) (ZMod l)) : Prop :=
  (∃ β, IsTorsionBasis₂ (TotallyRealModularity.P.cv (a.1 : Qb) a.2) l β ∧ Eqv _ β 1 φ g.val) ∧
    ∀ β', IsTorsionBasis₂ (TotallyRealModularity.P.cv (a.1 : Qb) a.2) 3 β' → ∀ M, Eqv _ β' 1 φ M → ∀ c : ZMod 3, ¬ M.charpoly.IsRoot c
theorem step (l : ℕ) [Fact l.Prime] (mc : ModularityOverCMFields.U.CurveWithJointlyFullTorsion) (h5 : 5 ≤ l) (Y : Fld) (fY : FiniteDimensional ℚ Y)
    (gY : GalOver ⊥ Y) (σ : G) (g : GL (Fin 2) (ZMod l)) (hd : g.val.det = TotallyRealModularity.eb l σ) :
    ∃ (Y' : Fld) (σ' : G) (a : ℚ × ℚ), FiniteDimensional ℚ Y' ∧ GalOver ⊥ Y' ∧ Y ≤ Y' ∧ σ⁻¹ * σ' ∈ Gal Y ∧
      (TotallyRealModularity.P.cv (a.1 : Qb) a.2).Δ ≠ 0 ∧ ∀ φ, σ'⁻¹ * φ ∈ Gal Y' → Tor l a φ g := by
  obtain ⟨a₂, a₄, hΔ, hm⟩ := mc l Y Fact.out h5 fY
  have o := curve_definedOver_bot a₂ a₄ hΔ
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨β, hβ⟩ := TotallyRealModularity.AbelianSurfaceAuxiliary.AuxiliaryCurveSolubleStep.bas l o
  obtain ⟨β', hβ'⟩ := TotallyRealModularity.AbelianSurfaceAuxiliary.AuxiliaryCurveSolubleStep.bas 3 o
  obtain ⟨R, zR, dR, qR, -⟩ := TotallyRealModularity.AbelianSurfaceAuxiliary.AuxiliaryCurveSolubleStep.rep o hβ
  obtain ⟨R', zR', -, qR', -⟩ := TotallyRealModularity.AbelianSurfaceAuxiliary.AuxiliaryCurveSolubleStep.rep o hβ'
  obtain ⟨N, fN, gN, kN⟩ := ker_fld zR
  obtain ⟨N', fN', gN', kN'⟩ := ker_fld zR'
  have iv : ∀ {p : ℕ} (u : GL (Fin 2) (ZMod p)), (u⁻¹).val.det * u.val.det = 1 := fun u => by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  obtain ⟨T, dT, eT⟩ := t3 (R' σ).val.det fun e => by
    have := iv (R' σ)
    rw [e, mul_zero] at this
    exact zero_ne_one this
  have s1 : ((R σ)⁻¹.val * g.val).det = 1 := by
    rw [Matrix.det_mul, hd, show TotallyRealModularity.eb l σ = (R σ).val.det from (dR σ (gb σ)).symm, iv]
  have s2 : ((R' σ)⁻¹.val * T).det = 1 := by rw [Matrix.det_mul, dT, iv]
  obtain ⟨h, hY, e1, e2⟩ := hm β β' hβ hβ' _ _ s1 s2
  have r1 := eqv_unique hβ.1 (qR h (gb h)) e1
  have r2 := eqv_unique hβ'.1 (qR' h (gb h)) e2
  refine ⟨Y ⊔ (N ⊔ N'), σ * h, (a₂, a₄), fd_sup fY (fd_sup fN fN'), ⟨bot_le, fun x hx k hk => ?_⟩, le_sup_left,
    by simpa using hY, hΔ, fun φ hφ => ?_⟩
  · obtain ⟨k1, k2⟩ := mem_Gal_sup.1 hk
    obtain ⟨k3, k4⟩ := mem_Gal_sup.1 k2
    exact mem_Gal_sup.2 ⟨gY.2 x hx k k1, mem_Gal_sup.2 ⟨gN.2 x hx k k3, gN'.2 x hx k k4⟩⟩
  obtain ⟨k1, k2⟩ := mem_Gal_sup.1 (mem_Gal_sup.1 hφ).2
  have f1 : (R φ).val = g.val := by
    have e : φ = σ * h * ((σ * h)⁻¹ * φ) := by group
    rw [e, zR.1 _ (gb _) _ (gb _), kN _ k1, mul_one, zR.1 _ (gb _) _ (gb _), Units.val_mul, r1,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have f2 : (R' φ).val = T := by
    have e : φ = σ * h * ((σ * h)⁻¹ * φ) := by group
    rw [e, zR'.1 _ (gb _) _ (gb _), kN' _ k2, mul_one, zR'.1 _ (gb _) _ (gb _), Units.val_mul, r2,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  refine ⟨⟨β, hβ, ?_⟩, fun β'' hβ'' M hM c => not_isRoot_charpoly_of_no_eigenvector hβ' hβ'' eT ?_ hM c⟩
  · rw [← f1]; exact qR φ (gb φ)
  · rw [← f2]; exact qR' φ (gb φ)
theorem chain (l : ℕ) [Fact l.Prime] (mc : ModularityOverCMFields.U.CurveWithJointlyFullTorsion) (h5 : 5 ≤ l) (Y : Fld) (fY : FiniteDimensional ℚ Y)
    (gY : GalOver ⊥ Y) (cY : cyc l ≤ Y) (σ : G) (n : ℕ) : ∀ g : Fin n → GL (Fin 2) (ZMod l),
    (∀ i, (g i).val.det = TotallyRealModularity.eb l σ) → ∃ (Y' : Fld) (σ' : G) (a : Fin n → ℚ × ℚ), FiniteDimensional ℚ Y' ∧
      GalOver ⊥ Y' ∧ Y ≤ Y' ∧ σ⁻¹ * σ' ∈ Gal Y ∧ (∀ i, (TotallyRealModularity.P.cv ((a i).1 : Qb) (a i).2).Δ ≠ 0) ∧
      ∀ φ, σ'⁻¹ * φ ∈ Gal Y' → ∀ i, Tor l (a i) φ (g i) := by
  induction n with
  | zero => exact fun g _ => ⟨Y, σ, Fin.elim0, fY, gY, le_rfl, by simp [one_mem], fun i => i.elim0, fun _ _ i => i.elim0⟩
  | succ n ih =>
    intro g hg
    obtain ⟨Y₁, σ₁, a, f₁, g₁, l₁, m₁, d₁, t₁⟩ := ih (fun i => g i.succ) fun i => hg _
    have eb₁ : TotallyRealModularity.eb l σ₁ = TotallyRealModularity.eb l σ := by
      have e : σ₁ = σ * (σ⁻¹ * σ₁) := by group
      have hm : ∀ x y, TotallyRealModularity.eb l (x * y) = TotallyRealModularity.eb l x * TotallyRealModularity.eb l y := fun x y => by
        show ((um l (ez l (x * y)) : (ZMod l)ˣ) : ZMod l) = _
        rw [show ez l (x * y) = ez l x * ez l y from map_mul (cyclotomicCharacter Qb l) x.toRingEquiv y.toRingEquiv,
          map_mul]; rfl
      rw [e, hm, TotallyRealModularity.SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc (Gal_anti cY m₁), mul_one]
    obtain ⟨Y₂, σ₂, b, f₂, g₂, l₂, m₂, d₂, t₂⟩ := step l mc h5 Y₁ f₁ g₁ σ₁ (g 0) (by rw [eb₁, hg])
    refine ⟨Y₂, σ₂, Fin.cons b a, f₂, g₂, l₁.trans l₂, ?_, Fin.cases d₂ d₁, fun φ hφ => Fin.cases (t₂ φ hφ) fun i => ?_⟩
    · have e : σ⁻¹ * σ₂ = (σ⁻¹ * σ₁) * (σ₁⁻¹ * σ₂) := by group
      rw [e]; exact mul_mem m₁ (Gal_anti l₁ (Gal_anti le_rfl (Gal_anti (le_refl Y₁) m₂)))
    · have e : σ₁⁻¹ * φ = (σ₁⁻¹ * σ₂) * (σ₂⁻¹ * φ) := by group
      exact t₁ φ (e ▸ mul_mem m₂ (Gal_anti l₂ hφ)) i
end ModularityOverCMFields.TwoTorsionFamily
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField WeierstrassCurve MoretBaillyTheory
open EllipticTateModule
noncomputable section
namespace ModularityOverCMFields.TwoTorsionFamily
section val
variable {P : Ideal Zb} {s : ℕ} {O : ValuationSubring Qb}
theorem nat_val (hP : P.IsMaximal) (sp : s.Prime) (sP : (s : Zb) ∈ P) (hO : IsValuationRingOf O P) {n : ℕ} (h0 : 0 < n) (hn : n < s) :
    O.valuation (n : Qb) = 1 := by
  have nP : ((n : ℕ) : Zb) ∉ P := fun m => by
    obtain ⟨x, y, e⟩ : IsCoprime (s : Zb) n :=
      Nat.Coprime.cast ((Nat.Prime.coprime_iff_not_dvd sp).2 (Nat.not_dvd_of_pos_of_lt h0 hn))
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ sP) (P.mul_mem_left _ m)))
  have c : (((n : ℕ) : Zb) : Qb) = n := map_natCast (algebraMap Zb Qb) n
  have h := hO (n : Zb)
  rw [c] at h
  exact le_antisymm ((O.valuation_le_one_iff _).2 h.1) (not_lt.1 fun x => nP (h.2.2 x))
theorem int_val (z : ℤ) : O.valuation (z : Qb) = O.valuation ((z.natAbs : ℕ) : Qb) := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp
theorem rat_le (hP : P.IsMaximal) (sp : s.Prime) (sP : (s : Zb) ∈ P) (hO : IsValuationRingOf O P) (q : ℚ) (h : q.den < s) :
    O.valuation (q : Qb) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, nat_val hP sp sP hO q.den_pos h, div_one]
  exact (O.valuation_le_one_iff _).2 (intCast_mem O _)
theorem rat_eq (hP : P.IsMaximal) (sp : s.Prime) (sP : (s : Zb) ∈ P) (hO : IsValuationRingOf O P) (q : ℚ) (q0 : q ≠ 0) (h : q.den < s)
    (h' : q.num.natAbs < s) : O.valuation (q : Qb) = 1 := by
  rw [Rat.cast_def, map_div₀, nat_val hP sp sP hO q.den_pos h, div_one, int_val,
    nat_val hP sp sP hO (Int.natAbs_pos.2 (Rat.num_ne_zero.2 q0)) h']
end val
def dl (a : ℚ × ℚ) : ℚ := (TotallyRealModularity.P.cv a.1 a.2 : WeierstrassCurve ℚ).Δ
theorem discriminant_cast_eq (a : ℚ × ℚ) : ((dl a : ℚ) : Qb) = (TotallyRealModularity.P.cv (a.1 : Qb) a.2).Δ := by
  simp [dl, TotallyRealModularity.P.cv, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
def bd (a : ℚ × ℚ) : ℕ := a.1.den + a.2.den + (dl a).den + (dl a).num.natAbs
end ModularityOverCMFields.TwoTorsionFamily
namespace ModularityOverCMFields.U
open ModularityOverCMFields.TwoTorsionFamily in
theorem locCOf : LocCOf := by
  intro mc l _ Y σ I _ g b h5 fY gY cY hd
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨Y', σ', a, f', g', le, hσ, hΔ, ht⟩ := chain l mc h5 Y fY gY cY σ n (fun i => g (e.symm i)) fun i => hd _
  obtain ⟨P, hP, hB, hI, φ, hF, hφ⟩ := L.cheb ⊥ Y' f' g' σ' (gb _)
    ((Finset.range (b + ∑ i, bd (a i) + 1)).filter Nat.Prime) fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨s, sp, sP⟩ := DworkFamily.CyclotomicCyclicStep.prime_in hP
  have hs : b + ∑ i, bd (a i) < s := not_le.1 fun c =>
    hB s (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le c), sp⟩) sP
  have hφ' : σ'⁻¹ * φ ∈ Gal Y' := by simpa using inv_mem hφ
  refine ⟨s, P, φ, fun i => a (e i), sp, by omega, hP, sP, fun P' hP' m x hx => ?_, hF, ?_, fun i => ?_⟩
  · obtain ⟨t, rfl⟩ := same_bot sp hP hP' sP m
    have := gY.2 t (gb t) _ (Gal_anti le (hI ⟨mem_Ine_smul.1 hx, gb _⟩))
    simpa [mul_assoc] using this
  · have e' : σ⁻¹ * φ = (σ⁻¹ * σ') * (σ'⁻¹ * φ) := by group
    rw [e']; exact mul_mem hσ (Gal_anti le hφ')
  · have hb : bd (a (e i)) < s := lt_of_le_of_lt
      ((Finset.single_le_sum (f := fun j => bd (a j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e i))).trans
        (Nat.le_add_left _ _)) hs
    have t := ht φ hφ' (e i)
    simp only [Equiv.symm_apply_apply] at t
    have d0 : dl (a (e i)) ≠ 0 := fun z => hΔ (e i) (by rw [← discriminant_cast_eq, z, Rat.cast_zero])
    simp only [bd] at hb
    refine ⟨fun O hO => ⟨rat_le hP sp sP hO (a (e i)).1 (by omega), rat_le hP sp sP hO (a (e i)).2 (by omega), ?_⟩, t.1, fun _ => t.2⟩
    show O.valuation (TotallyRealModularity.P.cv ((a (e i)).1 : Qb) (a (e i)).2).Δ = 1
    rw [← discriminant_cast_eq]
    exact rat_eq hP sp sP hO _ d0 (by omega) (by omega)
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open EllipticTateModule (Pt IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver Gd IsResidueEmbedding red pm rs GoodAt)
open MoretBaillyTheory (IsTorsionBasis₂ SEq Eqv)
open MoretBaillyTheory.EllipticPointReduction
open TotallyRealModularity.P (cv)
noncomputable section
namespace ModularityOverCMFields.NonsplitTorusElement
variable {O : ValuationSubring Qb}

lemma exists_common_good_reduction {a b a' b' : Qb} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1)
    (hΔ : O.valuation (cv a b).Δ = 1) (h2 : O.valuation (a' - a) < 1) (h4 : O.valuation (b' - b) < 1) :
    ∃ W', Gd O.valuation (rs O) (cv a b) W' ∧ Gd O.valuation (rs O) (cv a' b') W' := by
  have hrd : IsResidueEmbedding O.valuation (rs O) := MoretBaillyTheory.AbsoluteGaloisTransfer.rd O
  have ha' : O.valuation a' ≤ 1 := by
    rw [show a' = (a' - a) + a by ring]
    exact (Valuation.map_add _ _ _).trans (max_le h2.le ha)
  have hb' : O.valuation b' ≤ 1 := by
    rw [show b' = (b' - b) + b by ring]
    exact (Valuation.map_add _ _ _).trans (max_le h4.le hb)
  have aO := (O.valuation_le_one_iff _).1 ha
  have bO := (O.valuation_le_one_iff _).1 hb
  have aO' := (O.valuation_le_one_iff _).1 ha'
  have bO' := (O.valuation_le_one_iff _).1 hb'
  have lt : ∀ {x y : Qb}, O.valuation x < 1 → y ∈ O → O.valuation (x * y) < 1 := fun hx hy => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)).trans_lt hx
  have hΔ' : O.valuation (cv a' b').Δ = 1 := by
    rw [← hΔ]
    apply Valuation.map_eq_of_sub_lt
    rw [hΔ, discriminant_twoTorsionCurve, discriminant_twoTorsionCurve]
    have e : 16 * b' ^ 2 * (a' ^ 2 - 4 * b') - 16 * b ^ 2 * (a ^ 2 - 4 * b) =
        (a' - a) * (16 * b' ^ 2 * (a' + a)) +
          (b' - b) * (16 * (b' + b) * a ^ 2 - 64 * (b' ^ 2 + b' * b + b ^ 2)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt h2 ?_) (lt h4 ?_)
    · exact mul_mem (mul_mem (ofNat_mem O 16) (pow_mem bO' 2)) (add_mem aO' aO)
    · exact sub_mem (mul_mem (mul_mem (ofNat_mem O 16) (add_mem bO' bO)) (pow_mem aO 2))
        (mul_mem (ofNat_mem O 64) (add_mem (add_mem (pow_mem bO' 2) (mul_mem bO' bO)) (pow_mem bO 2)))
  have e₂ : rs O a' = rs O a := (reduction_eq_iff_valuation_sub_lt_one₂ hrd ha' ha).2 h2
  have e₄ : rs O b' = rs O b := (reduction_eq_iff_valuation_sub_lt_one₂ hrd hb' hb).2 h4
  refine ⟨⟨rs O 0, rs O a, rs O 0, rs O b, rs O 0⟩, ⟨hrd, ⟨by simp [cv], ha, by simp [cv], hb, by simp [cv], hΔ⟩, rfl⟩,
    ⟨hrd, ⟨by simp [cv], ha', by simp [cv], hb', by simp [cv], hΔ'⟩, ?_⟩⟩
  show _ = (⟨rs O 0, rs O a', rs O 0, rs O b', rs O 0⟩ : WeierstrassCurve _)
  rw [e₂, e₄]

lemma tor_of {n : ℕ} {W : WeierstrassCurve Qb} (β : (Fin 2 → ZMod n) →+ Pt W) (m) : n • β m = 0 := by
  have : n • m = 0 := by
    ext i
    simp
  rw [← map_nsmul, this, map_zero]

lemma transfer {W' : WeierstrassCurve (IsLocalRing.ResidueField O)} {A B : WeierstrassCurve Qb}
    (hA : Gd O.valuation (rs O) A W') (hB : Gd O.valuation (rs O) B W') (dA : A.Δ ≠ 0) (dB : B.Δ ≠ 0)
    {n : ℕ} (h0 : n ≠ 0) (hv : O.valuation (n : Qb) = 1) (β : (Fin 2 → ZMod n) →+ Pt A) (hβ : IsTorsionBasis₂ A n β) :
    ∃ α : (Fin 2 → ZMod n) →+ Pt B, IsTorsionBasis₂ B n α ∧ ∀ m, reductionAddHom hB (α m) = reductionAddHom hA (β m) := by
  have : IsAlgClosed (IsLocalRing.ResidueField O) := ValuationSubring.isAlgClosed_residueField O
  have hK : (n : Qb) ≠ 0 := Nat.cast_ne_zero.2 h0
  have hK' : (n : IsLocalRing.ResidueField O) ≠ 0 := by
    rw [← residue_natCast₂]
    intro c
    exact ((hA.rd.ker _ hv.le).1 c).ne hv
  have hpar : ∀ m, ∃ Q : Pt B, n • Q = 0 ∧ red O.valuation (rs O) B W' Q = red O.valuation (rs O) A W' (β m) :=
    fun m => partner hA hB h0 hv hK hK' dB (tor_of β m)
  choose f hf1 hf2 using hpar
  have hf3 : ∀ m, reductionAddHom hB (f m) = reductionAddHom hA (β m) := hf2
  let α : (Fin 2 → ZMod n) →+ Pt B := AddMonoidHom.mk' f fun m k =>
    red_inj hB hv (hf1 _) (by rw [nsmul_add, hf1, hf1, add_zero]) (by
      show reductionAddHom hB _ = reductionAddHom hB _
      simp only [map_add, hf3])
  refine ⟨α, ⟨(injective_iff_map_eq_zero α).2 fun m hm => ?_, fun Q hQ => ?_⟩, hf3⟩
  · have h1 : reductionAddHom hA (β m) = reductionAddHom hA 0 := by
      rw [← hf3 m, map_zero]
      show reductionAddHom hB (α m) = 0
      rw [hm, map_zero]
    have h2 : β m = 0 := red_inj hA hv (tor_of β m) (nsmul_zero n) h1
    exact hβ.1 (h2.trans (map_zero β).symm)
  · obtain ⟨P', hP', e⟩ := partner hB hA h0 hv hK hK' dA hQ
    obtain ⟨m, rfl⟩ := hβ.2 P' hP'
    exact ⟨m, red_inj hB hv (hf1 m) hQ ((hf2 m).trans e)⟩

lemma tor_act {F : Fld} {B : WeierstrassCurve Qb} (hB : IsEllipticCurveOver F B) {σ : G} (hσ : σ ∈ Gal F) {n : ℕ} {Q : Pt B}
    (hQ : n • Q = 0) : n • act B σ Q = 0 := by
  let φ : Pt B →+ Pt B := AddMonoidHom.mk' (act B σ) ((EllipticTateModule.L.existenceProperty F B hB).1 σ hσ)
  show n • φ Q = 0
  rw [← map_nsmul, hQ, map_zero]

lemma eqv_tr {W' : WeierstrassCurve (IsLocalRing.ResidueField O)} {A B : WeierstrassCurve Qb} {F : Fld}
    (hA : Gd O.valuation (rs O) A W') (hB : Gd O.valuation (rs O) B W') (oA : IsEllipticCurveOver F A) (oB : IsEllipticCurveOver F B)
    {σ : G} (hσ : σ ∈ Gal F) (hval : ∀ z, O.valuation (σ z) = O.valuation z) {n : ℕ}
    (hv : O.valuation (n : Qb) = 1) {β : (Fin 2 → ZMod n) →+ Pt A} {α : (Fin 2 → ZMod n) →+ Pt B}
    (e : ∀ m, reductionAddHom hB (α m) = reductionAddHom hA (β m)) {M : Matrix (Fin 2) (Fin 2) (ZMod n)} (h : Eqv A β 1 σ M) :
    Eqv B α 1 σ M := by
  intro m
  have hm := h m
  simp only [Matrix.one_mulVec] at hm ⊢
  have e' := reduction_pointMap_eq_of_reduction_eq hA hB (σ : Qb →+* Qb) (RingHom.injective _) hval (MoretBaillyTheory.WeierstrassNormalFormTorsion.map_fix hσ oA)
    (MoretBaillyTheory.WeierstrassNormalFormTorsion.map_fix hσ oB) hv (tor_of β m) (tor_of α m) (e m).symm
  exact red_inj hB hv (tor_of α _) (tor_act oB hσ (tor_of α m))
    ((e _).trans ((congrArg _ hm).trans e'))

lemma inertia_fixes_torsion_of_goodAt {F : Fld} {B : WeierstrassCurve Qb} {P : Ideal Zb} {a : ℤ} {n : ℕ} (hB : IsEllipticCurveOver F B) (hP : P.IsMaximal)
    (h : GoodAt F B P a) (hn : (n : Zb) ∉ P) {i : G} (hi : i ∈ Ine P ⊓ Gal F) {Q : Pt B} (hQ : n • Q = 0) :
    act B i Q = Q := by
  obtain ⟨p, f, K, _, _, _, W', Fr, r, -, -, -, -, -, -, -, -, inj, ine, -⟩ :=
    EllipticTateModule.GoodReductionValuationRing.core EllipticTateModule.L.pm EllipticTateModule.L.red EllipticTateModule.fg hB hP h
  let φ : Pt B →+ Pt B := AddMonoidHom.mk' (act B i) ((EllipticTateModule.L.existenceProperty F B hB).1 i hi.2)
  have h1 : n • (φ Q - Q) = 0 := by rw [smul_sub, ← map_nsmul, hQ, map_zero, sub_zero]
  exact sub_eq_zero.1 (inj n hn _ h1 (by rw [map_sub]; exact sub_eq_zero.2 (ine i hi Q)))

lemma gal_bot (g : G) : g ∈ Gal ⊥ := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q
end ModularityOverCMFields.NonsplitTorusElement
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open EllipticTateModule (Pt IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver Gd IsResidueEmbedding red pm rs GoodAt IsOpenKernelHom Cen)
open MoretBaillyTheory (IsTorsionBasis₂ SEq Eqv)
open MoretBaillyTheory.EllipticPointReduction
open TotallyRealModularity.P (cv)
noncomputable section
namespace ModularityOverCMFields.NonsplitTorusElement

lemma eqv_loc {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ : G} {r : Rep 2 (ZMod l)} {B : WeierstrassCurve Qb}
    {α : (Fin 2 → ZMod l) →+ Pt B} {t : ℤ} (hP : P.IsMaximal) (hDec : Dec P ≤ Gal F) (hφ : IsFrob ⊥ P φ)
    (hB : IsEllipticCurveOver F B) (nl : (l : Zb) ∉ P) (hg : GoodAt F B P t) (hFz : IsOpenKernelHom (loc F P) r) (hUn : Unram F P r)
    (hE : Eqv B α 1 φ (r φ).val) : ∀ σ ∈ loc F P, Eqv B α 1 σ (r σ).val := by
  have hlp : l.Prime := Fact.out
  have X := EllipticTateModule.L.existenceProperty F B hB
  have := hB.fd
  obtain ⟨hom, N₁, fN, hN⟩ := hFz
  obtain ⟨fT, -, gT⟩ := X.2.2.2.1 l hlp.ne_zero
  have fd : FiniteDimensional ℚ (N₁ ⊔ EllipticTateModule.tf F B l : Fld) := inferInstance
  have fb : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  have fr := EllipticTateModule.InertiaCyclotomicReciprocity.decomposition_eq_frobenius_pow_mul_inertia_mul_gal ⊥ (N₁ ⊔ EllipticTateModule.tf F B l) P φ fb fd hP hφ
  have φl : φ ∈ loc F P := ⟨fr.1.1, hDec fr.1.1⟩
  have hmul : ∀ σ ∈ loc F P, ∀ τ ∈ loc F P, Eqv B α 1 σ (r σ).val → Eqv B α 1 τ (r τ).val →
      Eqv B α 1 (⇑(σ * τ)) (r (σ * τ)).val := fun σ hσ τ hτ a b m => by
    have am := a ((r τ).val *ᵥ m)
    have bm := b m
    simp only [Matrix.one_mulVec] at am bm ⊢
    rw [hom σ hσ τ hτ, Units.val_mul, ← Matrix.mulVec_mulVec, am, bm]
    exact (X.2.1 σ hσ.2 τ hτ.2 (α m)).symm
  have htriv : ∀ σ : G, r σ = 1 → (∀ Q : Pt B, l • Q = 0 → act B σ Q = Q) → Eqv B α 1 σ (r σ).val :=
    fun σ h1 h2 m => by
      simp only [h1, Units.val_one, Matrix.one_mulVec]
      exact (h2 _ (tor_of α m)).symm
  have r1 : r 1 = 1 := by
    have h := hom 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    exact left_eq_mul.1 h
  have hpow : ∀ m : ℕ, Eqv B α 1 (⇑(φ ^ m)) (r (φ ^ m)).val := fun m => by
    induction m with
    | zero => exact htriv _ (by simpa using r1) fun Q _ => by simpa using X.2.2.1 Q
    | succ m ih => rw [pow_succ]; exact hmul _ (pow_mem φl m) _ φl ih hE
  intro σ hσ
  obtain ⟨m, i, h, hi, hh, rfl⟩ := fr.2 σ ⟨hσ.1, gal_bot _⟩
  have hI : i ∈ Ine P ⊓ Gal F := ⟨hi.1, hDec (Ine_le_Dec P hi.1)⟩
  have il : i ∈ loc F P := ⟨Ine_le_Dec P hi.1, hI.2⟩
  have hl : h ∈ loc F P := by
    have e : h = (φ ^ m * i)⁻¹ * (φ ^ m * i * h) := by group
    rw [e]
    exact mul_mem (inv_mem (mul_mem (pow_mem φl m) il)) hσ
  exact hmul _ (mul_mem (pow_mem φl m) il) _ hl (hmul _ (pow_mem φl m) _ il (hpow m)
      (htriv _ (hUn i hI) fun Q hQ => inertia_fixes_torsion_of_goodAt hB hP hg nl hI hQ))
    (htriv _ (hN h ⟨hl, Gal_anti le_sup_left hh⟩) fun Q hQ =>
      ((gT h).1 (Gal_anti le_sup_right hh)).2 Q hQ)

lemma no_eig {n : ℕ} [Fact n.Prime] {M : Matrix (Fin 2) (Fin 2) (ZMod n)} (h : ∀ c : ZMod n, ¬ M.charpoly.IsRoot c)
    {w : Fin 2 → ZMod n} (hw : w ≠ 0) (c : ZMod n) : M *ᵥ w ≠ c • w := fun e => h c (by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, e, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_self])

lemma ex_mat {n : ℕ} {F : Fld} {B : WeierstrassCurve Qb} {σ : G} (hn : n.Prime) (oB : IsEllipticCurveOver F B) (hσ : σ ∈ Gal F)
    {β : (Fin 2 → ZMod n) →+ Pt B} (hβ : IsTorsionBasis₂ B n β) : ∃ M, Eqv B β 1 σ M := by
  have X := EllipticTateModule.L.existenceProperty F B oB
  have torsionBasisReduction_of := MoretBaillyTheory.torsionBasisReduction_of EllipticTateModule.L.n1 EllipticTateModule.L.red MoretBaillyTheory.ti
  let f : Pt B →+ Pt B := AddMonoidHom.mk' (act B σ) (X.1 σ hσ)
  have inj : Function.Injective f := fun x y e => by
    have h := congrArg (act B σ⁻¹) e
    have hx : ∀ Q, act B σ⁻¹ (f Q) = Q := fun Q => by
      have := X.2.1 σ⁻¹ (inv_mem hσ) σ hσ Q
      rw [inv_mul_cancel, X.2.2.1] at this
      exact this.symm
    rwa [hx, hx] at h
  obtain ⟨g, hg, -⟩ := ((torsionBasisReduction_of.1 Qb B n hn oB.ne).2.2 _ hβ).2.2 f inj
  refine ⟨g.val, fun m => ?_⟩
  simp only [Matrix.one_mulVec]
  exact (hg m).symm
end ModularityOverCMFields.NonsplitTorusElement

namespace ModularityOverCMFields.U
open ModularityOverCMFields.NonsplitTorusElement
theorem redJ : CongruentCurveTorsion := by
  intro l _ F P O φ a a₂ a₄ r hl hF hP h6 hO hDec hφ h2 h4 v2 v4 hFz hUn hCen irr hA
  have hlp : l.Prime := Fact.out
  have nl : (l : Zb) ∉ P := fun c => h6 (by rw [Nat.cast_mul]; exact P.mul_mem_left _ c)
  have n3 : ((3 : ℕ) : Zb) ∉ P := fun c => h6 (by
    rw [show 6 * l = 3 * (2 * l) by ring, Nat.cast_mul]; exact P.mul_mem_right _ c)
  have vl : O.valuation (l : Qb) = 1 := by simpa using valuation_eq_one_of_not_mem_centre₂ hO l nl
  have v3 : O.valuation ((3 : ℕ) : Qb) = 1 := by
    have h := valuation_eq_one_of_not_mem_centre₂ hO _ n3
    rwa [show (((3 : ℕ) : Zb) : Qb) = ((3 : ℕ) : Qb) from map_natCast (algebraMap Zb Qb) 3] at h
  obtain ⟨i1, i2, iΔ⟩ := hA.1 O hO
  obtain ⟨W', hGA, hGB⟩ := exists_common_good_reduction i1 i2 iΔ v2 v4
  have dA : (cv (a.1 : Qb) a.2).Δ ≠ 0 := fun c => by simp [c] at iΔ
  have dB : (cv a₂ a₄).Δ ≠ 0 := fun c => by
    have := hGB.int.Δ
    simp [c] at this
  have oA : IsEllipticCurveOver F (cv (a.1 : Qb) a.2) := ⟨hF, zero_mem F, SubfieldClass.ratCast_mem F _, zero_mem F, SubfieldClass.ratCast_mem F _, zero_mem F, dA⟩
  have oB : IsEllipticCurveOver F (cv a₂ a₄) := ⟨hF, zero_mem F, h2, zero_mem F, h4, zero_mem F, dB⟩
  have fb : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  have φD : φ ∈ Dec P := (EllipticTateModule.InertiaCyclotomicReciprocity.decomposition_eq_frobenius_pow_mul_inertia_mul_gal ⊥ ⊥ P φ fb fb hP hφ).1.1
  have φF : φ ∈ Gal F := hDec φD
  have hval := (TotallyRealModularity.P.unr.2.1 P O hP hO).2.1 φ φD
  have hg : GoodAt F (cv a₂ a₄) P (EllipticTateModule.T.trF W' (EllipticTateModule.normOfPlaceUnder F P)) :=
    ⟨O, 1, W', hO, ⟨one_mem F, zero_mem F, zero_mem F, zero_mem F⟩,
      by simpa using hGB, rfl⟩
  refine ⟨⟨_, hg⟩, fun β hβ => ?_, fun hi β' hβ' => ?_⟩
  · obtain ⟨β₀, hβ₀, hE⟩ := hA.2.1
    obtain ⟨α, hα, hαr⟩ := transfer hGA hGB dA dB hlp.ne_zero vl β₀ hβ₀
    have h0 := eqv_loc hP hDec hφ oB nl hg hFz hUn (eqv_tr hGA hGB oA oB φF hval vl hαr hE)
    obtain ⟨Y, hY⟩ := (((MoretBaillyTheory.torsionBasisReduction_of EllipticTateModule.L.n1 EllipticTateModule.L.red MoretBaillyTheory.ti).1 Qb _ l hlp dB).2.2 _ hα).1 β hβ
    exact MoretBaillyTheory.WeierstrassNormalFormTorsion.seq_of_iso h0 Y hY ⟨1, fun h _ => by simp⟩ hCen
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨β₃, hβ₃, hr⟩ := transfer hGB hGA dB dA (by norm_num) v3 β' hβ'
    intro w hw
    obtain ⟨M, hM⟩ := ex_mat Nat.prime_three oB φF hβ'
    exact ⟨φ, φF, M, hM, no_eig (hA.2.2 hi β₃ hβ₃ M (eqv_tr hGB hGA oB oA φF hval v3 hr hM)) hw⟩
end ModularityOverCMFields.U
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule MoretBaillyTheory.LocalFieldEmbeddings
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.CurveFamilyApproximation

theorem approx (F : Fld) (hfd : FiniteDimensional ℚ F) (S : Finset (Ideal Zb)) (t : Ideal Zb → Qb)
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g (t P) = t P)
    (hd : ∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') :
    ∃ a ∈ F, ∀ P ∈ S, ∀ O, IsValuationRingOf O P → O.valuation (a - t P) < 1 := by
  have : NumberField F := nf F
  have hmx : ∀ P : S, P.1.IsMaximal := fun P => (hS P.1 P.2).1
  choose xf hxf using fun P : S => @finLoc F _ P.1 (hmx P)
  have dn : DenseRange (fun (a : F) (v : S) => algebraMap F (xf v).k a) := by
    refine wa (fun v => (xf v).k) (fun P => (hxf P).1) (fun P => ?_) ?_
    · have := hmx P
      obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot F P.1)
      refine ⟨(b : F)⁻¹, ?_⟩
      have h1 := ((hxf P).2.1 b).2 hb
      have h0 : (b : F) ≠ 0 := fun h => hb0 (RingOfIntegers.coe_eq_zero_iff.1 h)
      have hp : 0 < ‖algebraMap F (xf P).k b‖ := norm_pos_iff.2 ((map_ne_zero _).2 h0)
      show 1 < ‖algebraMap F (xf P).k (b : F)⁻¹‖
      rw [map_inv₀, norm_inv]; exact one_lt_inv₀ hp |>.2 h1
    · intro P P' hne
      have hPP : P.1 ≠ P'.1 := fun h => hne (Subtype.ext h)
      have := hmx P
      have := hmx P'
      have : ¬ P.1.under (𝓞 F) ≤ P'.1.under (𝓞 F) := fun hle => by
        have e := (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsMaximal.ne_top inferInstance) hle)
        obtain ⟨g, hg, e'⟩ := trans_primes F P.1 P'.1 e
        exact hPP (hd P.1 P.2 P'.1 P'.2 ⟨g, hg, e'⟩)
      obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 this
      refine ⟨b, fun h => hb' ?_⟩
      exact ((hxf P').2.1 b).1 (h.1 (((hxf P).2.1 b).2 hb))
  have hp : ∀ P : S, ∃ p : (xf P).k, (xf P).j (t P) = algebraMap _ _ p := fun P => by
    obtain ⟨p, e⟩ := (((hxf P).2.2.1) (t P.1)).2 (hS _ P.2).2
    exact ⟨p, e.symm⟩
  choose p hp using hp
  let U : Set (∀ v, (xf v).k) := ⋂ P : S, {w | ‖w P - p P‖ < 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun P =>
    isOpen_lt (((continuous_apply _).sub continuous_const).norm) continuous_const
  have ht : p ∈ U := Set.mem_iInter.2 fun P => by simp
  obtain ⟨a, ha⟩ := dn.exists_mem_open hU ⟨p, ht⟩
  refine ⟨a, a.2, fun P hP O hO => ?_⟩
  have hc := (hxf ⟨P, hP⟩).2.2.2 O hO ((a : Qb) - t P) (algebraMap F (xf ⟨P, hP⟩).k a - p ⟨P, hP⟩) (by
    rw [map_sub, map_sub, (xf ⟨P, hP⟩).cm a, hp ⟨P, hP⟩])
  exact hc.2 (Set.mem_iInter.1 ha ⟨P, hP⟩)

end ModularityOverCMFields.CurveFamilyApproximation
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt IsIntegralUnitDiscriminant IsValuationRingOf IsEllipticCurveOver GoodAt IsOpenKernelHom Cen)
open MoretBaillyTheory (IsTorsionBasis₂ SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion (apply_eq_self_of_mem_gal₂)
open TotallyRealModularity.P
open TotallyRealModularity.P.E (PlacesOverResidualPrime key good_of fam_congr nat_mem)
noncomputable section
namespace ModularityOverCMFields.CurveFamilyApproximation

theorem core (n : Nrm) (dat : Dat) (ssd : SsD) (unr : Unr) (krasner_step : Kra) (sgn : Sgn) (ss : SupersingularTorsionUnramified) (alg : Alg) (om2 : LevelTwoFundamentalCharacter) :
    ModularityOverCMFields.U.Glob3Of := by
  intro redj l _ h5
  have hp : l.Prime := Fact.out
  obtain ⟨N₁, fd₁, un₁, hN₁⟩ := dat l hp h5
  obtain ⟨N₂, fd₂, un₂, hN₂⟩ := ssd l hp h5
  have := fd₁
  have := fd₂
  refine ⟨N₁ ⊔ N₂, inferInstance, AutomorphyLiftingStatement.unram_sup un₁ un₂, fun F r S hF hUF hrz hdet hS1 hex hex' hS => ?_⟩
  have m1 : ∀ {z : Qb}, z ∈ N₁ → z ∈ N₁ ⊔ N₂ := fun h => (le_sup_left : N₁ ≤ N₁ ⊔ N₂) h
  have m2 : ∀ {z : Qb}, z ∈ N₂ → z ∈ N₁ ⊔ N₂ := fun h => (le_sup_right : N₂ ≤ N₁ ⊔ N₂) h
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have hI : ∀ i : PlacesOverResidualPrime l S, i.1.IsMaximal ∧ AutomorphyLiftingStatement.loc F i.1 ≤ Gal (N₁ ⊔ N₂) ∧ TotallyRealModularity.Fl F i.1 r := fun i => by
    obtain ⟨h, h'⟩ := hS i.1 i.2.1
    rcases h' with h' | h'
    · exact ⟨h, h'.2⟩
    · exact absurd i.2.2 (fun c => h'.1 (by
        rw [show ((6 * l : ℕ) : Zb) = ((6 : ℕ) : Zb) * (l : Zb) by push_cast; ring]
        exact Ideal.mul_mem_left _ _ c))
  have hJ : ∀ P : Ideal Zb, ∃ a : ℚ × ℚ, P ∈ S → (l : Zb) ∉ P → ((6 * l : ℕ) : Zb) ∉ P ∧ Dec P ≤ Gal F ∧
      Unram F P r ∧ Cen (AutomorphyLiftingStatement.loc F P) r ∧ ∃ φ, IsFrob ⊥ P φ ∧ ModularityOverCMFields.U.HasLocalFrobeniusTorsionAction a P φ (r φ) True := fun P => by
    by_cases h : P ∈ S ∧ (l : Zb) ∉ P
    · obtain ⟨-, h'⟩ := hS P h.1
      rcases h' with h' | ⟨h6, hd, hu, hc, φ, a, hf, hl⟩
      · exact absurd h'.1 h.2
      · exact ⟨a, fun _ _ => ⟨h6, hd, hu, hc, φ, hf, hl⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose A hA using hJ
  have fixQ : ∀ (g : G) (q : ℚ), g (q : Qb) = q := fun g q => map_ratCast g q
  choose O hO using fun i : PlacesOverResidualPrime l S => unr.1 i.1 (hI i).1
  choose a4 ha4 μ hμ x0 hx0 y0 hy0 hOd hu using fun i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r =>
    hN₁ i.1.1 (O i.1) ζ (hI i.1).1 i.1.2.2 (hO i.1) hζ
  choose b2 hb2 b4 hb4 ν hν hSd using fun i : PlacesOverResidualPrime l S => hN₂ i.1 (O i) (hI i).1 i.2.2 (hO i)
  let T2 : PlacesOverResidualPrime l S → Qb := fun i => if TotallyRealModularity.Peu F i.1 r then 1 else b2 i
  let T4 : PlacesOverResidualPrime l S → Qb := fun i => if h : TotallyRealModularity.Peu F i.1 r then a4 ⟨i, h⟩ else b4 i
  have f2 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc F i.1, g (T2 i) = T2 i := fun i g hg => by
    by_cases h : TotallyRealModularity.Peu F i.1 r
    · simp [T2, h]
    · simpa [T2, h] using apply_eq_self_of_mem_gal₂ ((hI i).2.1 hg) (m2 (hb2 i))
  have f4 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc F i.1, g (T4 i) = T4 i := fun i g hg => by
    by_cases h : TotallyRealModularity.Peu F i.1 r
    · simpa [T4, h] using apply_eq_self_of_mem_gal₂ ((hI i).2.1 hg) (m1 (ha4 ⟨i, h⟩))
    · simpa [T4, h] using apply_eq_self_of_mem_gal₂ ((hI i).2.1 hg) (m2 (hb4 i))
  obtain ⟨a₂, ha₂, h2⟩ := approx F hF S
    (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then T2 ⟨P, h⟩ else ((A P).1 : Qb))
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact f2 ⟨P, h⟩ g hg
      · exact fixQ g _⟩) hS1
  obtain ⟨a₄, ha₄, h4⟩ := approx F hF S
    (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then T4 ⟨P, h⟩ else ((A P).2 : Qb))
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact f4 ⟨P, h⟩ g hg
      · exact fixQ g _⟩) hS1
  have e2 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (a₂ - T2 i) < 1 := fun i => by
    have := h2 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have e4 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (a₄ - T4 i) < 1 := fun i => by
    have := h4 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have e2a : ∀ i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r, (O i.1).valuation (a₂ - 1) < 1 := fun i => by
    have := e2 i.1
    rwa [show T2 i.1 = 1 from if_pos i.2] at this
  have e4a : ∀ i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r, (O i.1).valuation (a₄ - a4 i) < 1 := fun i => by
    have := e4 i.1
    rwa [show T4 i.1 = a4 i from dif_pos i.2] at this
  have hOd' : ∀ i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r, OrdinaryReductionData l (O i.1) ζ (μ i) (x0 i) (y0 i) (cv a₂ a₄) := fun i =>
    TotallyRealModularity.P.S.Od_congr_of_coeff_valuation_lt_one (hOd i) (e2a i) (e4a i)
  have hu' : ∀ i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r, (O i.1).valuation ((fam l a₂ a₄ (x0 i)).coeff 1) = 1 := fun i =>
    TotallyRealModularity.P.S.one_of _ (hu i) (fam_congr (by simp) ((O i.1).mem_of_valuation_le_one _ (hOd i).int.a₄)
      ((O i.1).mem_of_valuation_le_one _ (hOd i).x.1) (e2a i) (e4a i) 1)
  obtain ⟨ε, hε⟩ := sgn l ζ a₂ a₄ (TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r) (fun i => O i.1) μ x0 y0 hOd'
  choose t ht tfix tkey using fun i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r => key (ε := ε i) n unr krasner_step hF hUF (hI i.1).1 i.1.2.2 (hO i.1)
    (hI i.1).2.1 i.2 ha₂ ha₄ (m1 (hμ i)) (m1 (hx0 i)) (m1 (hy0 i)) (hOd' i) (hu' i)
  let T3 : PlacesOverResidualPrime l S → Qb := fun i => if h : TotallyRealModularity.Peu F i.1 r then t ⟨i, h⟩ else 0
  have f3 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc F i.1, g (T3 i) = T3 i := fun i g hg => by
    by_cases h : TotallyRealModularity.Peu F i.1 r
    · simpa [T3, h] using tfix ⟨i, h⟩ g hg
    · simp [T3, h]
  obtain ⟨s, hs, h3⟩ := approx F hF S (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then T3 ⟨P, h⟩ else 0)
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact f3 ⟨P, h⟩ g hg
      · simp⟩) hS1
  have e3 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (s - T3 i) < 1 := fun i => by
    have := h3 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have e3a : ∀ i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r, (O i.1).valuation (s - t i) < 1 := fun i => by
    have := e3 i.1
    rwa [show T3 i.1 = t i from dif_pos i.2] at this
  have sO : ∀ i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r, s ∈ O i.1 := fun i =>
    (O i.1).mem_of_valuation_le_one _ (TotallyRealModularity.P.S.le_of (O i.1) (((O i.1).valuation_le_one_iff _).2 (ht i)) (e3a i))
  have hE : ∀ i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r, OrdinaryReductionData l (O i.1) ζ (μ i) (x0 i) (y0 i) (cv a₂ (a₄ + l * s)) := fun i =>
    TotallyRealModularity.P.S.Od_congr_of_coeff_valuation_lt_one (hOd' i) (by simp) (by
      rw [add_sub_cancel_left, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hOd' i).vl (((O i.1).valuation_le_one_iff _).2 (sO i)))
  have hB : ∀ i : PlacesOverResidualPrime l S, ¬ TotallyRealModularity.Peu F i.1 r → SupersingularReductionData l (O i) a₂ (a₄ + l * s) (ν i) := fun i h => by
    have c2 := e2 i
    have c4 := e4 i
    have c3 := e3 i
    rw [show T2 i = b2 i from if_neg h] at c2
    rw [show T4 i = b4 i from dif_neg h] at c4
    rw [show T3 i = 0 from dif_neg h, sub_zero] at c3
    refine TotallyRealModularity.P.Z.Sd_congr (hSd i) c2 ?_
    rw [add_sub_right_comm]
    refine Valuation.map_add_lt _ c4 ?_
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (nat_mem (O i) l) zero_le c3
  obtain ⟨P₀, hP₀, hl₀⟩ := hex
  have hΔ : (cv a₂ (a₄ + l * s)).Δ ≠ 0 := fun e => by
    by_cases h : TotallyRealModularity.Peu F P₀ r
    · have := (hE ⟨⟨P₀, hP₀, hl₀⟩, h⟩).int.Δ
      simp [e] at this
    · have := (hB ⟨P₀, hP₀, hl₀⟩ h).int.Δ
      simp [e] at this
  obtain ⟨β, hβ, hβ'⟩ := hε s hp sO hΔ
  have hmem : a₄ + l * s ∈ F := add_mem ha₄ (mul_mem (natCast_mem F l) hs)
  have hov : IsEllipticCurveOver F (cv a₂ (a₄ + l * s)) := ⟨hF, F.zero_mem, ha₂, F.zero_mem, hmem, F.zero_mem, hΔ⟩
  have hoff : ∀ P ∈ S, (l : Zb) ∉ P → (∃ t, GoodAt F (cv a₂ (a₄ + l * s)) P t) ∧
      (∀ β, IsTorsionBasis₂ (cv a₂ (a₄ + l * s)) l β → SEq (cv a₂ (a₄ + l * s)) β (AutomorphyLiftingStatement.loc F P) r) ∧
      (∀ β', IsTorsionBasis₂ (cv a₂ (a₄ + l * s)) 3 β' → ModularityOverCMFields.Y.Irb F (cv a₂ (a₄ + l * s)) β') := fun P hP hl => by
    obtain ⟨h6, hd, hun, descentField1, φ, hfr, hloc⟩ := hA P hP hl
    have hmax := (hS P hP).1
    obtain ⟨Op, hOp⟩ := unr.1 P hmax
    have g2 := h2 P hP Op hOp
    have g4 := h4 P hP Op hOp
    have g3 := h3 P hP Op hOp
    rw [dif_neg fun h => hl h.2] at g2 g4
    rw [dif_neg fun h => hl h.2, sub_zero] at g3
    have g5 : Op.valuation (a₄ + l * s - ((A P).2 : Qb)) < 1 := by
      rw [add_sub_right_comm]
      refine Valuation.map_add_lt _ g4 ?_
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (nat_mem Op l) zero_le g3
    obtain ⟨c1, c2, c3⟩ := redj l F P Op φ (A P) a₂ (a₄ + l * s) r h5 hF hmax h6 hOp hd hfr ha₂ hmem g2 g5
      ⟨fun a ha b hb => hrz.1 a ha.2 b hb.2, hrz.2.imp fun M h => ⟨h.1, fun g hg => h.2 g ⟨hg.1.2, hg.2⟩⟩⟩
      hun descentField1 True hloc
    exact ⟨c1, c2, c3 trivial⟩
  obtain ⟨P₁, hP₁, hl₁⟩ := hex'
  refine ⟨_, β, hov, rfl, rfl, hβ, (hoff P₁ hP₁ hl₁).2.2, fun P hP => ?_⟩
  by_cases hl : (l : Zb) ∈ P
  · by_cases h : TotallyRealModularity.Peu F P r
    · let i : TotallyRealModularity.P.Z.PeuRamifieePlaces l S F r := ⟨⟨P, hP, hl⟩, h⟩
      exact ⟨good_of (hO i.1) (hE i).int, tkey i s hs (e3a i) β hβ (hβ' i)⟩
    · let i : PlacesOverResidualPrime l S := ⟨P, hP, hl⟩
      have hFl : AutomorphyLiftingStatement.loc F P ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ 2 - 1)) ∧ TotallyRealModularity.HasLevelTwoFundamentalTrace (AutomorphyLiftingStatement.loc F P) P r :=
        ((hI i).2.2).resolve_left h
      have hsd := hB i h
      exact ⟨good_of (hO i) hsd.int, TotallyRealModularity.P.Z.SEq_torsion_of_supersingular unr ss alg om2 h5 hov hUF (hI i).1 hl (hO i) (hI i).2.1 (m2 (hν i)) hsd
        hFl.1 hFl.2 hrz.1 hdet hβ⟩
  · exact ⟨(hoff P hP hl).1, (hoff P hP hl).2.1 β hβ⟩

end ModularityOverCMFields.CurveFamilyApproximation
namespace ModularityOverCMFields.U
theorem glob3Of : Glob3Of :=
  have f := TotallyRealModularity.P.fac TotallyRealModularity.P.divisionPolynomialRootTorsion_proof
  have e := TotallyRealModularity.P.exp' f
  have n := TotallyRealModularity.P.nrm TotallyRealModularity.P.divisionPolynomialRootTorsion_proof
  ModularityOverCMFields.CurveFamilyApproximation.core n (TotallyRealModularity.P.dat (TotallyRealModularity.P.der f e TotallyRealModularity.P.two) TotallyRealModularity.P.unr) TotallyRealModularity.P.ssD TotallyRealModularity.P.unr (TotallyRealModularity.P.krasner_step TotallyRealModularity.P.divisionPolynomialRootTorsion_proof e n)
    (TotallyRealModularity.P.sgn n (TotallyRealModularity.P.monodromySquareDet_of_square TotallyRealModularity.P.sq)) TotallyRealModularity.P.ss TotallyRealModularity.P.alg TotallyRealModularity.P.om2
end ModularityOverCMFields.U
end
end
section
open scoped Matrix MatrixGroups
open CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule (IsOpenKernelHom Cen)
noncomputable section
namespace ModularityOverCMFields.CyclotomicRegularElement
open ModularityOverCMFields.U
variable {l : ℕ} [Fact l.Prime]
def cycHom (l : ℕ) [Fact l.Prime] : G →* (ZMod l)ˣ :=
  MonoidHom.mk' (fun g => EllipticTateModule.um l (EllipticTateModule.ez l g)) fun a b => by
    have : EllipticTateModule.ez l (a * b) = EllipticTateModule.ez l a * EllipticTateModule.ez l b := map_mul (cyclotomicCharacter Qb l) _ _
    rw [this, map_mul]
theorem cycHom_val (g : G) : ((cycHom l g : (ZMod l)ˣ) : ZMod l) = TotallyRealModularity.eb l g := rfl
theorem pair {k : Fld} {r : Rep 2 (ZMod l)} {s : G} (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r) (c1 : ∀ g ∈ Gal k, s * g * s⁻¹ ∈ Gal k)
    (c2 : ∀ g ∈ Gal k, s⁻¹ * g * s ∈ Gal k) :
    ∃ (H : Subgroup G) (ψ₁ ψ₂ : H →* SL(2, ZMod l)), H ≤ Gal k ∧ Function.Surjective ψ₁ ∧ Function.Surjective ψ₂ ∧
      ∀ x : H, Matrix.SpecialLinearGroup.toGL (ψ₁ x) = r x ∧ Matrix.SpecialLinearGroup.toGL (ψ₂ x) = r (s * x * s⁻¹) := by
  let H : Subgroup G := Gal k ⊓ (cycHom l).ker
  have hom := res.fz.1
  have dt : ∀ x : H, (r x).val.det = 1 := fun x => by
    rw [res.det x x.2.1, ← cycHom_val, MonoidHom.mem_ker.1 x.2.2, Units.val_one]
  let ψ : H →* SL(2, ZMod l) := MonoidHom.mk' (fun x => ⟨(r x).val, dt x⟩) fun a b => Subtype.ext (by
    show (r (a.1 * b.1)).val = (r a).val * (r b).val
    rw [hom a a.2.1 b b.2.1, Units.val_mul])
  have cH : ∀ x ∈ H, s * x * s⁻¹ ∈ H := fun x hx => ⟨c1 x hx.1, by
    show _ ∈ (cycHom l).ker
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_comm (cycHom l s), mul_inv_cancel_right]
    exact MonoidHom.mem_ker.1 hx.2⟩
  have cH' : ∀ x ∈ H, s⁻¹ * x * s ∈ H := fun x hx => ⟨c2 x hx.1, by
    show _ ∈ (cycHom l).ker
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_comm (cycHom l s)⁻¹, inv_mul_cancel_right]
    exact MonoidHom.mem_ker.1 hx.2⟩
  let c : H →* H :=
    { toFun := fun g => ⟨s * g * s⁻¹, cH g g.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have sc : Function.Surjective c := fun g => ⟨⟨s⁻¹ * g * s, cH' g g.2⟩, Subtype.ext (by simp only [c]; simp; group)⟩
  have sψ : Function.Surjective ψ := fun S => by
    obtain ⟨g, hg, e⟩ := res.full (Matrix.SpecialLinearGroup.toGL S) S.2
    have e1 : (r g).val = S.1 := by rw [e]; rfl
    have k1 : g ∈ (cycHom l).ker := by
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      rw [cycHom_val, ← res.det g hg, e1, Units.val_one]
      exact S.2
    exact ⟨⟨g, hg, k1⟩, Subtype.ext e1⟩
  exact ⟨H, ψ, ψ.comp c, inf_le_left, sψ, sψ.comp sc, fun x => ⟨Units.ext rfl, Units.ext rfl⟩⟩
theorem reg_pair (hl : 100 < l) {k : Fld} {r : Rep 2 (ZMod l)} {s : G} (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r)
    (c1 : ∀ g ∈ Gal k, s * g * s⁻¹ ∈ Gal k) (c2 : ∀ g ∈ Gal k, s⁻¹ * g * s ∈ Gal k) :
    (∀ g ∈ Gal k, ∃ a ∈ Gal k, ∃ b ∈ Gal k, g = a * b ∧ Reg (r a) ∧ Reg (r (s * a * s⁻¹)) ∧ Reg (r b) ∧
      Reg (r (s * b * s⁻¹))) ∧
    ∃ a ∈ Gal k, ¬ IsSquare ((r a).val.trace ^ 2 - 4 * (r a).val.det) ∧ Reg (r (s * a * s⁻¹)) := by
  obtain ⟨H, ψ₁, ψ₂, le, s₁, s₂, e⟩ := pair res c1 c2
  have hom := res.fz.1
  let τ := Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod l)
  have τi : Function.Injective τ := fun a b q => Subtype.ext (congrArg Units.val q)
  have τd : ∀ x, (τ x).val.det = 1 := fun x => x.2
  obtain ⟨B₀, cB₀, hB₀⟩ := nr_set τ τi 1 τd
  have cos : ∀ h : GL (Fin 2) (ZMod l), ∃ B : Finset SL(2, ZMod l), B.card ≤ 4 * l ^ 2 ∧ ∀ x, ¬ Reg ((τ x)⁻¹ * h) → x ∈ B :=
    fun h => by
      obtain ⟨B, c, m⟩ := nr_set (fun x => (τ x)⁻¹ * h) (fun a b q => τi (inv_injective (mul_right_cancel q))) h.val.det
        (fun x => by
          have i : (τ x).val.det * ((τ x)⁻¹).val.det = 1 := by
            rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
          rw [τd, one_mul] at i
          rw [Units.val_mul, Matrix.det_mul, i, one_mul])
      exact ⟨B, c, fun x q => m x (Classical.byContradiction q)⟩
  have hb : ∀ {A B C : G}, A ∈ Gal k → B ∈ Gal k → A * B = C → r B = (r A)⁻¹ * r C := fun {A B C} a b q => by
    rw [← q, hom A a B b]; group
  have card := ModularityOverCMFields.ResidualHypothesesTransfer.sl_card_ge (l := l)
  have p0 : 0 < l ^ 2 := by positivity
  have big : 17 * l ^ 2 ≤ (l - 1) * l ^ 2 := Nat.mul_le_mul_right _ (by omega)
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨B₁, d₁, h₁⟩ := cos (r g)
    obtain ⟨B₂, d₂, h₂⟩ := cos (r (s * g * s⁻¹))
    classical
    have u₁ := Finset.card_union_le B₀ B₁
    have u₂ := Finset.card_union_le B₀ B₂
    obtain ⟨x, n₁, n₂⟩ := avoidS ψ₁ ψ₂ s₁ s₂ (B₀ ∪ B₁) (B₀ ∪ B₂) (by omega)
    have aK : x.1 ∈ Gal k := le x.2
    have bK : x.1⁻¹ * g ∈ Gal k := mul_mem (inv_mem aK) hg
    have t₁ : τ (ψ₁ x) = r x := (e x).1
    have t₂ : τ (ψ₂ x) = r (s * x * s⁻¹) := (e x).2
    refine ⟨x, aK, x.1⁻¹ * g, bK, by group, ?_, ?_, ?_, ?_⟩
    · intro q
      exact n₁ (Finset.mem_union_left _ (hB₀ _ (by rw [t₁]; exact q)))
    · intro q
      exact n₂ (Finset.mem_union_left _ (hB₀ _ (by rw [t₂]; exact q)))
    · intro q
      rw [hb aK bK (by group : x.1 * (x.1⁻¹ * g) = g), ← t₁] at q
      exact n₁ (Finset.mem_union_right _ (h₁ _ fun n => n q))
    · intro q
      rw [hb (c1 _ aK) (c1 _ bK) (by group : s * x.1 * s⁻¹ * (s * (x.1⁻¹ * g) * s⁻¹) = s * g * s⁻¹), ← t₂] at q
      exact n₂ (Finset.mem_union_right _ (h₂ _ fun n => n q))
  · obtain ⟨B, cB, hB⟩ := exists_set_discriminant_not_isSquare (l := l) hl
    obtain ⟨x, n₁, n₂⟩ := avoidS ψ₁ ψ₂ s₁ s₂ B B₀ (by omega)
    have t₁ : τ (ψ₁ x) = r x := (e x).1
    have t₂ : τ (ψ₂ x) = r (s * x * s⁻¹) := (e x).2
    refine ⟨x, le x.2, ?_, fun q => n₂ (hB₀ _ (by rw [t₂]; exact q))⟩
    rw [← t₁]
    exact hB _ n₁
theorem cen_at (hl : 100 < l) {F : Fld} {P : Ideal Zb} {φ : G} {r : Rep 2 (ZMod l)} (hF : FiniteDimensional ℚ F)
    (hP : P.IsMaximal) (hφ : IsFrob F P φ) (hz : IsOpenKernelHom (loc F P) r) (u : Unram F P r) (rg : Reg (r φ)) :
    Cen (loc F P) r := fun d => by
  have two : (2 : ZMod l) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨X, hd, hc⟩ := cen_reg two (r φ) rg d
  refine ⟨X, hd, fun g hg => ?_⟩
  obtain ⟨m, e, -⟩ := EllipticTateModule.InertPlaceTraceZero.pw EllipticTateModule.ine r r hF hP hφ hz hz u u g hg
  rw [e]
  exact (Commute.pow_right hc m).eq
end ModularityOverCMFields.CyclotomicRegularElement
namespace ModularityOverCMFields.U
theorem tGen : RegularElementsGenerate := ⟨100, fun l _ hl => ⟨fun k r s cm res cj => by
    have n := (ModularityOverCMFields.FrobeniusEigenvalueRoots.p3 k cm).2.2.2.1
    exact ModularityOverCMFields.CyclotomicRegularElement.reg_pair hl res (n s cj.1) fun g hg => by
      simpa using n s⁻¹ (inv_mem cj.1) g hg,
  fun F P φ r hF hP hφ hz u rg => ModularityOverCMFields.CyclotomicRegularElement.cen_at hl hF hP hφ hz u rg⟩⟩
end ModularityOverCMFields.U
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open PolarisedDeformation (kp Spl)
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.QuadraticCMExtensionChoice
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces ModularityOverCMFields.FrobeniusOverSubfield ModularityOverCMFields.AuxiliaryFieldExistence

theorem core (hS : T.SplitPrimesBoundedPPart) (hR : ModularityOverCMFields.M.FrobeniusRootsAndCMFields) (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) : ModularityOverCMFields.U.UnramifiedSplitFieldExists := by
  intro C l _ kc K _ _ S Z X N q n fX gX fN gN Cl uK ck kK slk hqq qp sqK np n50 nl lS nS qS _ hZ
  have lp : l.Prime := Fact.out
  have cK : IsCMNumberField₃ K := ⟨inferInstance, inferInstance⟩
  have fK : FiniteDimensional ℚ K := inferInstance
  have ex : ∀ P ∈ Z, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := fun P h => by
    have hP := (hZ P h).1
    have q2 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance hP
    exact TotallyRealModularity.FrobeniusRootsBaseChange.exists_char hP (by omega) (TotallyRealModularity.FrobeniusRootsBaseChange.residueCard_mem (K := K) hP)
  choose! pr hpr using ex
  set B₀ : Finset ℕ := S ∪ {l, q, n} ∪ Z.image pr with hB₀
  have prB : ∀ P ∈ Z, pr P ∈ B₀ := fun P h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have lB : l ∈ B₀ := by simp [hB₀]
  have qB : q ∈ B₀ := by simp [hB₀]
  have nB : n ∈ B₀ := by simp [hB₀]
  obtain ⟨A, x, g₀, fA, cmA, xA, xc, gx, spA⟩ := quad hS hR B₀
  obtain ⟨K₀, D, E₀, M₀, d, r, δ', fl⟩ := ModularityOverCMFields.AuxiliaryPrimeChoices.fields hS hR (cmA K cK) (fd_sup fK fA) B₀ 0
  obtain ⟨δ, hδ, hE⟩ := fl.im
  have := fl.fK
  have : NumberField K₀ := { to_finiteDimensional := fl.fK }
  have hk := hR.2.2.1 K₀ fl.cm
  set k := kp K₀ with hkdef
  have tk : TR k := hk.1
  have := tk.1
  have : NumberField k := { to_finiteDimensional := tk.1 }
  have kK₀ : k ≤ K₀ := inf_le_left
  have KK₀ : K ≤ K₀ := by rw [fl.eK]; exact le_sup_left.trans le_sup_left
  have AK₀ : A ≤ K₀ := by rw [fl.eK]; exact le_sup_right.trans le_sup_left
  have eK₀ : k ⊔ E₀ = K₀ := (hk.2.2.2.2.1 E₀ fl.imaginaryQuadratic₂).2 (fl.le.trans (fl.eK ▸ le_sup_right))
  have K₀E : Gal K₀ ≤ Gal E₀ := Gal_anti (fl.le.trans (fl.eK ▸ le_sup_right))
  have d0 : 0 < d := by have := fl.d7; omega
  have locK : ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ B₀, p.Prime → (p : Zb) ∈ P → loc K P ≤ Gal K₀ :=
    fun P hP p hp pp h x hx => fl.eK ▸ mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨hx.2, spA p hp pp P hP h hx.1⟩,
      fl.spD p hp pp P hP h hx.1⟩
  have decq : ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal K₀ :=
    fun P hP h x hx => locK P hP q qB qp h ⟨hx, sqK P hP h hx⟩
  set S' : Finset ℕ := S ∪ (4 * d).primeFactors.filter (· ∉ insert 2 B₀) with hS'
  have nS' : ∀ p ∈ B₀, p ∉ S → p ∉ S' := fun p hp h h' => by
    rcases Finset.mem_union.1 h' with a | a
    · exact h a
    · exact (Finset.mem_filter.1 a).2 (Finset.mem_insert_of_mem hp)
  set U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off S' P} with hU
  set V : Set (Ideal Zb) := {P | ∃ P₀ ∈ Z, ∃ g ∈ Gal (kp K), P = g • P₀} with hV
  have Vp : ∀ P ∈ V, P.IsMaximal ∧ Off S' P ∧ ∃ p ∈ B₀, p.Prime ∧ (p : Zb) ∈ P := by
    rintro P ⟨P₀, h, g, -, rfl⟩
    obtain ⟨m, o, -⟩ := hZ P₀ h
    obtain ⟨pp, hp⟩ := hpr P₀ h
    have hp' := nat_smul_mem g pp hp
    have m' := max_smul m g
    exact ⟨m', off_new m' (ModularityOverCMFields.LastExtensionPlaces.off_smul o) pp (prB P₀ h) hp', pr P₀, prB P₀ h, pp, hp'⟩
  have VU : ∀ P ∈ V, P ∉ U := fun P h h' => h'.2 (Vp P h).2.1
  have m0 : 0 < l ^ 2 * n := Nat.mul_pos (pow_pos lp.pos 2) np.pos
  let X₀ : Fld := X ⊔ N ⊔ cyc (l ^ 2 * n) ⊔ K₀
  have fX₀ : FiniteDimensional ℚ X₀ := fd_sup (fd_sup (fd_sup fX fN) (fd_cyc m0)) fl.fK
  obtain ⟨X', X₀X', fX', gX'⟩ := hR.2.2.2.2 k X₀ fX₀ (kK₀.trans le_sup_right)
  have gK₀ : GalOver k K₀ := ⟨kK₀, hk.2.2.2.1⟩
  have kpK : Gal k ≤ Gal (kp K) := Gal_anti (inf_le_inf_right _ KK₀)
  let B₁ : Finset ℕ := (S' ∪ B₀).filter Nat.Prime
  obtain ⟨k₂, sK, tK, hK⟩ := exists_soluble_three_local_conditions h21 tk fX' gX' fl.fK gK₀ U V B₁ (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun P h g _ => inv_U h g) (by
      rintro P ⟨P₀, h, g', hg', rfl⟩ g hg
      exact ⟨P₀, h, g * g', mul_mem (kpK hg) hg', smul_smul _ _ _⟩)
  have nOff : ∀ P : Ideal Zb, ∀ p ∈ S' ∪ B₀, p.Prime → (p : Zb) ∈ P → ¬ Off B₁ P :=
    fun P p hp pp h o => o p (Finset.mem_filter.2 ⟨hp, pp⟩) pp h
  have onU : ∀ P ∈ U, ¬ Off B₁ P := fun P h o =>
    h.2 fun p hp pp hP => nOff P p (Finset.mem_union_left _ hp) pp hP o
  have onV : ∀ P ∈ V, ¬ Off B₁ P := fun P h => by
    obtain ⟨-, -, p, hp, pp, hP⟩ := Vp P h
    exact nOff P p (Finset.mem_union_right _ hp) pp hP
  have locU : ∀ P ∈ U, loc k₂ P = loc X' P := fun P h => (hK P h.1 (onU P h)).1 h
  have locV : ∀ P ∈ V, loc k₂ P = loc K₀ P := fun P h => (hK P (Vp P h).1 (onV P h)).2.1 (VU P h) h
  have kk₂ : k ≤ k₂ := sK.1
  have fk₂ : FiniteDimensional ℚ k₂ := sK.2.1
  have : NumberField k₂ := { to_finiteDimensional := fk₂ }
  have X'K : Gal X' ≤ Gal K₀ := Gal_anti (le_sup_right.trans X₀X')
  have decl : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (q : Zb) ∈ P) → loc K₀ P ≤ Gal k₂ := by
    intro P hP h x hx
    have nU : P ∉ U := fun u => by
      rcases h with h | h
      · exact off_U lp (nS' l lB lS) hP u.2 h
      · exact off_U qp (nS' q qB qS) hP u.2 h
    have nBo : ¬ Off B₁ P := by
      rcases h with h | h
      · exact nOff P l (Finset.mem_union_right _ lB) lp h
      · exact nOff P q (Finset.mem_union_right _ qB) qp h
    by_cases c : P ∈ V
    · have e := (hK P hP nBo).2.1 nU c
      have h2 : x ∈ loc K₀ P := hx
      rw [← e] at h2
      exact h2.2
    · have e := (hK P hP nBo).2.2 nU c
      have h2 : x ∈ loc k P := ⟨hx.1, Gal_anti kK₀ hx.2⟩
      rw [← e] at h2
      exact h2.2
  have unrE : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal k₂ ≤ Gal E₀ := fun P hP x hx => by
    by_cases u : P ∈ U
    · have h2 : x ∈ loc k₂ P := ⟨Ine_le_Dec P hx.1, hx.2⟩
      rw [locU P u] at h2
      exact K₀E (X'K h2.2)
    · have o : Off S' P := by by_contra c; exact u ⟨hP, c⟩
      exact unr_off d0 hδ hE fl.s2 (fun p hp pp P' hP' h => (fl.spD p hp pp P' hP' h).trans (Gal_anti fl.le))
        hP o hx.1
  have cmK := ModularityOverCMFields.LastExtensionPlaces.cm_of tK d0 hδ hE unrE
  obtain ⟨cF, ek⟩ := hR.2.2.2.1 k₂ E₀ tK fl.imaginaryQuadratic₂
  have K₀F : K₀ ≤ k₂ ⊔ E₀ := eK₀ ▸ sup_le_sup_right kk₂ _
  have KF : K ≤ k₂ ⊔ E₀ := KK₀.trans K₀F
  have GF : Gal (k₂ ⊔ E₀) ≤ Gal k₂ := Gal_anti le_sup_left
  have fF : FiniteDimensional ℚ (k₂ ⊔ E₀ : Fld) := fd_sup fk₂ fl.fE
  have bsF : IsAdmissibleCMField (k₂ ⊔ E₀) := by
    obtain ⟨m', x, a, b, c⟩ := fl.real
    exact ModularityOverCMFields.LastExtensionPlaces.baseField_sup_of_split tK cmK ek a (K₀F b) c fl.imaginaryQuadratic₂ fl.d7 hδ hE ⟨fl.s2, fl.s3⟩ fl.deg kk₂
  have splitStrongMultiplicityOne₄ : SplC q (k₂ ⊔ E₀) := fun P hP h x hx =>
    mem_Gal_sup.2 ⟨decl P hP (.inr h) ⟨hx, decq P hP h hx⟩, K₀E (decq P hP h hx)⟩
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal (k₂ ⊔ E₀) := fun P hP h x hx => by
    have h₀ := locK P hP l lB lp h hx
    exact mem_Gal_sup.2 ⟨decl P hP (.inl h) ⟨hx.1, h₀⟩, K₀E h₀⟩
  have lrg : ModularityOverCMFields.LargeUnramifiedSplitPrime C l (k₂ ⊔ E₀) := by
    refine ⟨Cl, fun P hP h x hx => locl P hP h ⟨Ine_le_Dec P hx, uK P hP h hx⟩,
      fun P hP h x hx => gal_cm hR ck cF (kK.trans KF) ⟨slk P hP h hx.1, hx.2⟩, fun P P' hP hP' h h' => ?_, ?_⟩
    · rw [residueCard_eq_of_split₃ fK fF KF hP (locl P hP h), residueCard_eq_of_split₃ fK fF KF hP' (locl P' hP' h')]
      exact hqq P P' hP hP' h h'
    · obtain ⟨P, hP, h⟩ := CMCurveGaloisSide.ex_P lp
      exact ⟨P, g₀ • P, hP, max_smul hP g₀, h, nat_smul_mem g₀ lp h,
        not_same (PolarisedDeformation.hf.mem_maximalRealSubfield_iff₂.2 ⟨K₀F (AK₀ xA), xc⟩) xA gx (spA l lB lp P hP h)⟩
  have lU : ∀ P ∈ U, (l : Zb) ∉ P := fun P h => off_U lp (nS' l lB lS) h.1 h.2
  have nU : ∀ P ∈ U, (n : Zb) ∉ P := fun P h => off_U np (nS' n nB nS) h.1 h.2
  have locF : ∀ P ∈ U, loc (k₂ ⊔ E₀) P ≤ Gal X' := fun P h x hx => by
    have h2 : x ∈ loc k₂ P := ⟨hx.1, GF hx.2⟩
    rw [locU P h] at h2
    exact h2.2
  have Xc : Gal X' ≤ Gal (cyc (l ^ 2 * n)) := Gal_anti ((le_sup_right.trans le_sup_left).trans X₀X')
  have spU : ∀ P ∈ U, Spl (k₂ ⊔ E₀) P := fun P h x hx => by
    have h1 : x ∈ loc k₂ P := ek ▸ hx
    have h2 := h1
    rw [locU P h] at h2
    exact mem_Gal_sup.2 ⟨h1.2, K₀E (X'K h2.2)⟩
  have lv : IsAuxiliaryLevelPlaceSet l (k₂ ⊔ E₀) U := ⟨fun P h => h.1, lU, ⟨S', fun P h => h.2⟩, fun P h g _ => inv_U h g, spU,
    fun P h => (locF P h).trans (Xc.trans (gal_cyc_dvd (Dvd.intro _ rfl))),
    n, np, n50, nl, fun P h => ⟨nU P h, (locF P h).trans (Xc.trans (gal_cyc_dvd (Dvd.intro_left _ rfl)))⟩⟩
  have zc : ∀ P ∈ V, loc K P ≤ Gal (k₂ ⊔ E₀) ∧ Spl (k₂ ⊔ E₀) P := fun P h => by
    have e := locV P h
    obtain ⟨m, -, p, hp, pp, hpP⟩ := Vp P h
    have a : loc K P ≤ Gal K₀ := locK P m p hp pp hpP
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h2 : x ∈ loc K₀ P := ⟨hx.1, a hx⟩
      rw [← e] at h2
      exact mem_Gal_sup.2 ⟨h2.2, K₀E (a hx)⟩
    · have h1 : x ∈ loc k₂ P := ek ▸ hx
      have h2 := h1
      rw [e] at h2
      exact mem_Gal_sup.2 ⟨h1.2, K₀E h2.2⟩
  have XX' : X ≤ X' := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans X₀X'))
  have NX' : N ≤ X' := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans X₀X'
  refine ⟨k₂ ⊔ E₀, S', KF, cF, bsF, lrg, locl, splitStrongMultiplicityOne₄, Finset.subset_union_left,
    nS' l lB lS, nS' q qB qS, lv, fun P hP h => ⟨(locF P ⟨hP, h⟩).trans (Gal_anti XX'),
      fun x hx => Gal_anti NX' (locF P ⟨hP, h⟩ ⟨Ine_le_Dec P hx.1, hx.2⟩)⟩, fun P hP => ?_⟩
  exact ⟨(Vp P ⟨P, hP, 1, one_mem _, (one_smul _ _).symm⟩).2.1,
    fun g hg => zc (g • P) ⟨P, hP, g, hg, rfl⟩⟩
end ModularityOverCMFields.QuadraticCMExtensionChoice
end
end
section
noncomputable section
namespace ModularityOverCMFields.U

theorem auxiliaryField_exists : UnramifiedSplitFieldExists := ModularityOverCMFields.QuadraticCMExtensionChoice.core EllipticTateModule.L.sel ModularityOverCMFields.M.frobenius_eigenvalue_roots (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂)

end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt WeightTwoMatchingOverCM AlmostAllDegreeOnePlaces hs)
open ModularityOverCMFields.U (MtD)
noncomputable section
namespace ModularityOverCMFields.TwoFieldDescent
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

theorem witness_of_matching_form (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) {K : Fld} [NumberField K] [IsCMField K] (h : k ≤ K) {ι : Ql l ≃+* ℂ}
    {R : Rep 2 (Ol l)} {s : TotallyRealModularity.Pl k → Multiset ℂ} {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι k P R (hs (GaloisComparison.qq k P) (s (pl k P hP)))) {π : Cusp K (Fin 2)} (m : MtD ι R π) :
    WeightTwoMatchingOverCM k s π := by
  obtain ⟨w, -, B, hB⟩ := m
  refine ⟨w.1, ModularityOverCMFields.PotentialModularityGaloisCM₂.tempered_ae_of_unitary_rank_two H C π w.1, w.2.1, B ∪ S, fun P hP o d => ?_⟩
  obtain ⟨sp, f⟩ := hB P hP (TotallyRealModularity.PotentialModularityFields₂.off_mono Finset.subset_union_left o) d
  exact TotallyRealModularity.TwoFieldGluing.sphericalWithParameterAt_of_frobH h hP (inf_le_left.trans d) sp f (fr P hP (TotallyRealModularity.PotentialModularityFields₂.off_mono Finset.subset_union_right o))

theorem common (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (hU : TotallyRealModularity.CuspCM) (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (hF : CyclicBaseChange.BcF)
    (T : TotallyRealModularity.TrEq) (Tb : TotallyRealModularity.BaseChangeInductionTraces) (h0 : WeightZeroOrTowerImplication) (hW : WtC) (hE : SphericalBaseChangeExactCM) [IsCMField k] {K₁ K₂ : Fld} [NumberField K₁]
    [IsCMField K₁] [NumberField K₂] [IsCMField K₂] (g₁ : GalOver k K₁) (g₂ : GalOver k K₂) (dj : LinearlyDisjointFromGalois k K₂ K₁)
    {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} (hR : IsRep (Gal k) R) (irr : Irr (Gal (K₁ ⊔ K₂)) (red R))
    {s : TotallyRealModularity.Pl k → Multiset ℂ} {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι k P R (hs (GaloisComparison.qq k P) (s (pl k P hP)))) {π₁ : Cusp K₁ (Fin 2)}
    {π₂ : Cusp K₂ (Fin 2)} (m₁ : MtD ι R π₁) (m₂ : MtD ι R π₂) :
    ∃ ρ : Cusp k (Fin 2), ρ.Unitary ∧ (∀ w, ∀ x ∈ ρ.parC w, x = (1, 0) ∨ x = (-1, 0)) ∧
      WBC g₁.1 {cf ρ two_pos} {cf π₁ two_pos} ∧ WBC g₂.1 {cf ρ two_pos} {cf π₂ two_pos} := by
  have w₁ := witness_of_matching_form H C g₁.1 fr m₁
  have w₂ := witness_of_matching_form H C g₂.1 fr m₂
  have nK : NumberField (K₁ ⊔ K₂ : Fld) := CharactersWithLocalConditions.nf _
  have cK : IsCMField (K₁ ⊔ K₂ : Fld) := AutomorphicTensorProduct.isCMField_sup K₁ K₂
  obtain ⟨B₁, hB₁⟩ := w₁.2.2.2
  obtain ⟨π, w, -⟩ := ModularityOverCMFields.PotentialModularityGaloisCM₂.exW hU (fun K₀ K' _ _ _ _ h π w => ModularityOverCMFields.PotentialModularityGaloisCM₂.bcC H C Tb hB h0 hW hE h w) g₁.1
    (le_sup_left : K₁ ≤ K₁ ⊔ K₂) m₁.1 ι hR irr (B := B₁) fr fun P hP o d =>
      hB₁ P hP o (d.trans (Gal_anti le_sup_left))
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := Or.inr inferInstance
  obtain ⟨A₁, u₁, a₁⟩ := hA k K₁ g₁.1 tF (Or.inr inferInstance) {cf π₁ two_pos} (TotallyRealModularity.PairingOfInductions.unit_s w₁.1)
  obtain ⟨A₂, u₂, a₂⟩ := hA k K₂ g₂.1 tF (Or.inr inferInstance) {cf π₂ two_pos} (TotallyRealModularity.PairingOfInductions.unit_s w₂.1)
  obtain ⟨c, e₁, e₂⟩ := TotallyRealModularity.TwoFieldGluing.exists_count_eq_one_of_ipI_eq_one (ModularityOverCMFields.DescentOverCMBase.pairC hA hB hJ T Tb s g₁ g₂ π₁ π₂ π A₁ A₂ rfl dj w₁ w₂ w u₁ u₂ a₁ a₂)
  have b₁ := ModularityOverCMFields.DescentOverCMBase.weakBaseChange_of_count_eq_one₂ hB hJ hF T Tb s g₁ π₁ A₁ c w₁ u₁ a₁ e₁
  have b₂ := ModularityOverCMFields.DescentOverCMBase.weakBaseChange_of_count_eq_one₂ hB hJ hF T Tb s g₂ π₂ A₂ c w₂ u₂ a₂ e₂
  have hc : c ∈ A₁ := Multiset.count_pos.1 (by omega)
  have wA := (hW k K₁ g₁.1 A₁ {cf π₁ two_pos} u₁ (TotallyRealModularity.PairingOfInductions.unit_s w₁.1)).2 a₁ fun w x hx => by
    have : x ∈ π₁.parC w := by simpa [TotallyRealFunctoriality.coI, CF.f, cf] using hx
    rw [w₁.2.2.1 w] at this
    simpa using this
  have rk : AutomorphicTensorProduct.rank ({cf π₁ two_pos} : Isob K₁) = AutomorphicTensorProduct.rank ({c} : Isob k) := (hF k K₁ g₁.1).1 _ _ b₁
  have r2 : c.rk = 2 := by
    rw [ModularityOverCMFields.DescentOverCMBase.rank_s, ModularityOverCMFields.DescentOverCMBase.rank_s] at rk
    exact rk.symm
  obtain ⟨⟨n, ρ⟩, hn⟩ := c
  obtain rfl : n = 2 := r2
  exact ⟨ρ, u₁ _ hc, fun w x hx => wA w x (Multiset.mem_bind.2 ⟨_, hc, hx⟩), b₁, b₂⟩

theorem match_at (hE : SphericalBaseChangeExactCM) [IsCMField k] {K : Fld} [NumberField K] [IsCMField K] (g : GalOver k K)
    {s : TotallyRealModularity.Pl k → Multiset ℂ} {π : Cusp K (Fin 2)} {ρ : Cusp k (Fin 2)} (u : ρ.Unitary) (w : WeightTwoMatchingOverCM k s π)
    (b : WBC g.1 {cf ρ two_pos} {cf π two_pos}) :
    AlmostAllDegreeOnePlaces K fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v) = s (pl k P hP) := by
  refine TotallyRealModularity.TwoFieldGluing.match_of g w.2.2.2 fun P hP L => ?_
  have L1 := L 1 (one_mem _)
  rw [one_smul] at L1
  have E := (hE k K g.1 {cf ρ two_pos} {cf π two_pos} (TotallyRealModularity.PairingOfInductions.unit_s u) (TotallyRealModularity.PairingOfInductions.unit_s w.1) (ModularityOverCMFields.DescentOverCMBase.rank_s _) b P hP).2 L1.1
  have sA : AutomorphicTensorProduct.SphI ({cf π two_pos} : Isob K) (pt K P hP).v := by
    obtain ⟨_, h⟩ := L1.2
    exact AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 h
  have sR := E.1 sA
  have e2 := E.2 sR
  have e3 : AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v) := by
    simpa [TotallyRealModularity.sI, satI, CF.f, cf] using e2
  exact ⟨⟨hP, sR _ (Multiset.mem_singleton_self _)⟩, e3.symm⟩
end ModularityOverCMFields.TwoFieldDescent
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt WeightTwoMatchingOverCM AlmostAllDegreeOnePlaces hs)
noncomputable section
namespace ModularityOverCMFields.TwoFieldDescent
variable {k : Fld} [NumberField k]

theorem prod_pow {K : Fld} [NumberField K] (h : k ≤ K) {π : Cusp K (Fin 2)} (c : π.IsCC (Hecke.one K)) {ρ : Cusp k (Fin 2)}
    (b : WBC h {cf ρ two_pos} {cf π two_pos}) :
    ∀ᶠ v in cofinite, (AutomorphicTensorProduct.sat (ρ.loc v)).prod ^ k.relfinrank K = 1 := by
  have sw : ∀ᶠ w in cofinite, (π.loc w).Sph := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π
  filter_upwards [CMBaseChange.eventually_unramifiedIn h, CyclicBaseChange.A.AsaiPoleTransport.eventually_cofinite_forall_over h (b.and sw)] with v u H
  have one : ∀ w ∈ BaseChangeAndInduction.ov h v, (AutomorphicTensorProduct.sat (ρ.loc v)).prod ^ fd h w = 1 := fun w m => by
    obtain ⟨e, s⟩ := H w m
    have p : (AutomorphicTensorProduct.sat (π.loc w)).prod = 1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π c _ s
    rw [TotallyRealModularity.Bx.satI_singleton₂, TotallyRealModularity.Bx.satI_singleton₂, BaseChangeAndInduction.mem_placesOver₆.1 m] at e
    rw [e, Multiset.prod_map_pow, Multiset.map_id'] at p
    exact p
  rw [← CMBaseChange.sum_inertiaDeg_eq_relfinrank h u, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_eq_one one

theorem triv_on (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (hArt : SolubleTowers.ArtinReciprocityForCharacters) {K : Fld} [NumberField K] (h : k ≤ K) {ρ : Cusp k (Fin 2)} {ω : Hecke k}
    (hω : ρ.IsCC ω) {χ : Gal k →* ℂˣ} (fl : SolubleTowers.HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ ω) {s : TotallyRealModularity.Pl k → Multiset ℂ}
    {B₀ : Finset ℕ} (ps : ∀ P hP, Off B₀ P → (s (pl k P hP)).prod = 1)
    (M : AlmostAllDegreeOnePlaces K fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v) = s (pl k P hP)) (g : Gal k) (hg : (g : G) ∈ Gal K) :
    χ g = 1 := by
  obtain ⟨N, fN, hN⟩ := id fl
  obtain ⟨B, hB⟩ := M
  have fK : FiniteDimensional ℚ (K ⊔ N : Fld) := IntermediateField.finiteDimensional_sup K N
  obtain ⟨P, hP, o, d, -, φ, hφ, e⟩ := cheb K (K ⊔ N) le_sup_left fK g hg (B ∪ B₀)
  have hF : IsFrob k P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff h hP (inf_le_left.trans d)).2 φ).1 hφ
  obtain ⟨⟨_, sp⟩, eq⟩ := hB P hP (TotallyRealModularity.PotentialModularityFields₂.off_mono Finset.subset_union_left o) d
  have pr : (RamanujanSelberg.satR ρ (pt k P hP).v).prod = 1 := by
    have := ps P hP (TotallyRealModularity.PotentialModularityFields₂.off_mono Finset.subset_union_right o)
    rw [← eq] at this
    exact this
  have l1 : ω.loc (pt k P hP).v = 1 := TotallyRealModularity.CentralCharacterSatake.loc_one ρ hω _ sp pr
  have c1 : χ ⟨φ, hF.1⟩ = 1 := by
    rw [((hArt k).2.2 χ ω fl a).2 P hP ⟨φ, hF.1⟩ ⟨φ, WeilDeligneTheory.mem_weilGroup_of_isFrob hF⟩ rfl, l1]
    rfl
  have c2 : χ (⟨φ, hF.1⟩⁻¹ * g) = 1 := hN _ (mem_Gal_sup.1 e).2
  rw [map_mul, map_inv, c1, inv_one, one_mul] at c2
  exact c2

theorem fin_ord (I : AutomorphicTensorProduct.In) {K : Fld} [NumberField K] (h : k ≤ K) {π : Cusp K (Fin 2)} (c : π.IsCC (Hecke.one K))
    {ρ : Cusp k (Fin 2)} (b : WBC h {cf ρ two_pos} {cf π two_pos}) {ω : Hecke k} (hω : ρ.IsCC ω) : IsOfFinOrder ω.χ := by
  have d0 : 0 < k.relfinrank K := CMBaseChange.relfinrank_pos_of_le h
  have pw : ω.pow (k.relfinrank K : ℤ) = Hecke.one k := ((NonSolubleDescent.auA I k).2.1 _).2.2 _ <| by
    filter_upwards [prod_pow h c b, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ] with v e s
    have hv : NonSolubleDescent.val ω v = (AutomorphicTensorProduct.sat (ρ.loc v)).prod := by
      rw [PolarisedDeformation.kj.prod_sat I.glob ρ two_pos hω s]
      exact (congrArg Units.val (ω.loc_apply _ _)).symm
    have : NonSolubleDescent.val ω v ^ k.relfinrank K = 1 := by rw [hv, e]
    simpa [NonSolubleDescent.val, AutomorphicRepresentationsGL.Hecke.pow, AutomorphicRepresentationsGL.Hecke.one] using this
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨_, d0, MonoidHom.ext fun x => ?_⟩
  have e := DFunLike.congr_fun (congrArg AutomorphicRepresentationsGL.Hecke.χ pw) x
  simpa [AutomorphicRepresentationsGL.Hecke.pow, AutomorphicRepresentationsGL.Hecke.one] using e

theorem eq_one (I : AutomorphicTensorProduct.In) (hArt : SolubleTowers.ArtinReciprocityForCharacters) {ω : Hecke k} {χ : Gal k →* ℂˣ} (fl : SolubleTowers.HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ ω)
    (all : ∀ g : Gal k, χ g = 1) : ω = Hecke.one k := ((NonSolubleDescent.auA I k).2.1 _).2.2 _ (Eventually.of_forall fun v => by
  have hQ := (WeilDeligneTheory.ptV k v).max
  have ev : (pt k _ hQ).v = v := IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV k v).ov
  obtain ⟨w, hw⟩ := LocalCoefficients.wlf.rc.surj (pt k _ hQ) (SymplecticTransfer.unif (pt k _ hQ).v)
  have gk : (w : G) ∈ Gal k := (Subgroup.closure_le (Gal k)).2 (fun g hg => hg.1) w.2
  have e1 := ((hArt k).2.2 χ ω fl a).2 _ hQ ⟨w, gk⟩ w rfl
  rw [all, hw] at e1
  have e2 : NonSolubleDescent.val ω (pt k _ hQ).v = 1 := by
    exact ((congrArg Units.val e1).trans (congrArg Units.val (ω.loc_apply _ _))).symm
  rw [ev] at e2
  rw [e2]
  simp [NonSolubleDescent.val, AutomorphicRepresentationsGL.Hecke.one])

theorem cc_one (I : AutomorphicTensorProduct.In) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (hArt : SolubleTowers.ArtinReciprocityForCharacters) {K₁ K₂ : Fld} [NumberField K₁] [NumberField K₂]
    (h₁ : k ≤ K₁) (h₂ : k ≤ K₂) (dj : LinearlyDisjointFromGalois k K₂ K₁) {π₁ : Cusp K₁ (Fin 2)} (c : π₁.IsCC (Hecke.one K₁))
    {ρ : Cusp k (Fin 2)} (b : WBC h₁ {cf ρ two_pos} {cf π₁ two_pos}) {s : TotallyRealModularity.Pl k → Multiset ℂ} {B₀ : Finset ℕ}
    (ps : ∀ P hP, Off B₀ P → (s (pl k P hP)).prod = 1)
    (M₁ : AlmostAllDegreeOnePlaces K₁ fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v) = s (pl k P hP))
    (M₂ : AlmostAllDegreeOnePlaces K₂ fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v) = s (pl k P hP)) : ρ.IsCC (Hecke.one k) := by
  obtain ⟨ω, hω⟩ := ρ.exists_cc
  obtain ⟨χ, fl, a⟩ := (hArt k).2.1 ω (fin_ord I h₁ c b hω)
  have all : ∀ g : Gal k, χ g = 1 := fun g => by
    obtain ⟨x, mx, e⟩ := dj g g.2
    have t₂ := triv_on cheb hArt h₂ hω fl a ps M₂ ⟨x, Gal_anti h₂ mx⟩ mx
    have t₁ := triv_on cheb hArt h₁ hω fl a ps M₁ (⟨x, Gal_anti h₂ mx⟩⁻¹ * g) (by simpa using e)
    rw [map_mul, map_inv, t₂, inv_one, one_mul] at t₁
    exact t₁
  have e := eq_one I hArt fl a all
  rw [e] at hω
  exact hω
end ModularityOverCMFields.TwoFieldDescent
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke SupercuspidalCorrespondenceExists)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
noncomputable section
namespace ModularityOverCMFields.TwoFieldDescent
variable {k : Fld} [NumberField k]

theorem wI_eq_sum_satI_zpow (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (x : WeilDeligneTheory.Pt) (A : Isob x.k) (uA : AutomorphicTensorProduct.Unit A) (s : AutomorphicTensorProduct.SphI A x.v) {g : G}
    (hg : g ∈ x.W) : LocalLanglandsCorrespondence.wI x A g = ((satI A x.v).map (· ^ (-WeilDeligneTheory.deg x.k x.P g))).sum := by
  obtain ⟨Y, a, b⟩ := ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.exists_wI_eq_sum_chQ_of_spherical I S x A uA s
  rw [(ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.spherical_of_unramified_weilCharacter S x A Y a b).2, b, ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.sum_ap, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
  show _ = ((SymplecticTransfer.qv x.v : ℂ) ^ (-z)) ^ (-WeilDeligneTheory.deg x.k x.P g)
  rw [SolubleTowers.UnramifiedConstituents.character_normPow_eq_pow_neg_deg _ hg, BaseChangeAndInduction.SupportCharacterSeparation.qc x]

theorem tr_eq_sum_sat_zpow (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) {K : Fld} [NumberField K] (π : Cusp K (Fin 2)) (u : π.Unitary) (P : Ideal Zb)
    (hP : P.IsMaximal) (s : (π.loc (pt K P hP).v).Sph) {g : G} (hg : g ∈ WeilDeligneTheory.WW K P) :
    Z.tr π P hP g = ((AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map (· ^ (-WeilDeligneTheory.deg K P g))).sum := by
  have t := wI_eq_sum_satI_zpow I S (pt K P hP) {cf π two_pos} (TotallyRealModularity.PairingOfInductions.unit_s u) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s) (g := g) hg
  have e : satI ({cf π two_pos} : Isob K) (pt K P hP).v = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := TotallyRealModularity.Bx.satI_singleton₂ _ _ _
  exact t.trans (congrArg (fun m => (Multiset.map (· ^ (-WeilDeligneTheory.deg K P g)) m).sum) e)

theorem trace_baseChange_eq_on_weilGroup (hX : TotallyRealFunctoriality.X2) [IsCMField k] {K : Fld} [NumberField K] [IsCMField K] (h : k ≤ K) {ρ : Cusp k (Fin 2)}
    {π : Cusp K (Fin 2)} (u₀ : ρ.Unitary) (u₁ : π.Unitary) (b : WBC h {cf ρ two_pos} {cf π two_pos}) (P : Ideal Zb)
    (hP : P.IsMaximal) (g : G) (hg : g ∈ WeilDeligneTheory.WW K P) : Z.tr π P hP g = Z.tr ρ P hP g := by
  have rw' := (hX k K h (.inr ‹_›) (.inr ‹_›) _ _ (TotallyRealModularity.PairingOfInductions.unit_s u₀) (TotallyRealModularity.PairingOfInductions.unit_s u₁)).1 b
  have := congrFun (rw' P hP) g
  have e2 : WeilDeligneTheory.restrictConjCharacter (pt K P hP).W 1 (LocalLanglandsCorrespondence.wI (pt k P hP) {cf ρ two_pos}) g = LocalLanglandsCorrespondence.wI (pt k P hP) {cf ρ two_pos} g := by
    have hg' : g ∈ (pt K P hP).W := hg
    simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, hg']
  exact this.trans e2

theorem frob_up {K : Fld} [NumberField K] (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal) (ur : Ine P ≤ Gal K) {φ : G}
    (hφ : IsFrob k P φ) : ∃ f : ℕ, GaloisComparison.qq K P = GaloisComparison.qq k P ^ f ∧ IsFrob K P (φ ^ f) := by
  have := hP
  obtain ⟨ψ, hψ⟩ := exists_frob K P
  obtain ⟨f, -, qf⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ h P
  have dg : WeilDeligneTheory.IsDeg k P ψ f := TotallyRealModularity.FrobeniusRootsBaseChange.isDeg_of (Gal_anti h hψ.1) fun x => by rw [← qf]; exact hψ.2 x
  have ii := (WeilDeligneTheory.isDeg_iff hφ).1 dg
  rw [zpow_natCast] at ii
  have gK : φ ^ f ∈ Gal K := by
    have t := mul_mem hψ.1 (inv_mem (ur ii.1))
    simpa using t
  refine ⟨f, qf, gK, fun x => ?_⟩
  have t := (ModularityOverCMFields.PositiveDegreeEigenvalues.frobeniusDegree_pow hφ f).2 x
  rw [← qf] at t
  exact t

theorem no_big {t a b : ℂ} {Q : ℝ} (hQ : 1 < Q) (e : t ^ 2 = (Q : ℂ)) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : t + t⁻¹ = a⁻¹ + b⁻¹) : False := by
  have q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q ≠ 0)
  have ht : t ≠ 0 := by
    rintro rfl
    exact q0 (by simpa using e.symm)
  have h2 : (t + t⁻¹) ^ 2 = ((Q + 2 + Q⁻¹ : ℝ) : ℂ) := by
    have : (t + t⁻¹) ^ 2 = t ^ 2 + 2 + (t ^ 2)⁻¹ := by field_simp; ring
    rw [this, e]
    push_cast
    ring
  have p : 0 < Q⁻¹ := inv_pos.2 (by linarith)
  have n : ‖(t + t⁻¹) ^ 2‖ = Q + 2 + Q⁻¹ := by
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have le : ‖t + t⁻¹‖ ≤ 2 := by
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_inv, norm_inv, ha, hb]
    norm_num
  rw [norm_pow] at n
  have m : Q * Q⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  nlinarith [norm_nonneg (t + t⁻¹), mul_pos (sub_pos.2 hQ) p]

theorem sph_over (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (hX : TotallyRealFunctoriality.X2) (hA : Z.LocalParameterDetOne₂) (hL : Z.InertiaTrivialSphericalOrSteinberg) [IsCMField k] {K : Fld}
    [NumberField K] [IsCMField K] (h : k ≤ K) {ρ : Cusp k (Fin 2)} {π : Cusp K (Fin 2)} (w0 : W0 ρ) (wπ : W0 π)
    (b : WBC h {cf ρ two_pos} {cf π two_pos}) (P : Ideal Zb) (hP : P.IsMaximal) (sp : Sph π P) (ur : Ine P ≤ Gal K) :
    Sph ρ P := by
  have := hP
  have last := trace_baseChange_eq_on_weilGroup hX h w0.1 wπ.1 b P hP
  obtain ⟨_, s⟩ := sp
  obtain ⟨α, β, e⟩ := Multiset.card_eq_two.1 (BaseChangeAndInduction.UnitarityOfLifts.card_sat I.glob π two_pos _ s)
  have tn := ModularityOverCMFields.tempered_at_spherical_place_of_rank_le_five I S C π two_pos (by omega) wπ.1 _ s
  rw [e] at tn
  have nα : ‖α‖ = 1 := tn α (by simp)
  have nβ : ‖β‖ = 1 := tn β (by simp)
  have trπ : ∀ g ∈ WeilDeligneTheory.WW K P, Z.tr π P hP g = α ^ (-WeilDeligneTheory.deg K P g) + β ^ (-WeilDeligneTheory.deg K P g) := fun g hg => by
    rw [tr_eq_sum_sat_zpow I S π wπ.1 P hP s hg, e]
    simp
  obtain ⟨hE, -, hD, hI⟩ := (hA k ρ w0.2.2).1 P hP
  have hI₁ := ((hA K π wπ.2.2).1 P hP).2.2.2
  have L := hL k ρ w0 P hP fun τ hτ => by
    have m : τ ∈ Ine P ⊓ Gal K := ⟨hτ.1, ur hτ.1⟩
    have d0 : WeilDeligneTheory.deg K P τ = 0 := (WeilDeligneTheory.mem_localInertiaGroup_iff_deg_eq_zero LocalCoefficients.wlf.weil (x := pt K P hP) (hI₁ m)).1 m
    rw [← last τ (hI₁ m), trπ τ (hI₁ m), d0]
    norm_num
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨f, qf, fK⟩ := frob_up h hP ur hφ
  have d1 : WeilDeligneTheory.deg K P (φ ^ f) = 1 := WeilDeligneTheory.deg_frob fK
  obtain ⟨a, he⟩ := hE φ (hD _ _ (by simpa using ModularityOverCMFields.PositiveDegreeEigenvalues.frobeniusDegree_pow hφ 1))
  have key : a ^ f + a⁻¹ ^ f = α⁻¹ + β⁻¹ := by
    have e1 := he.2 f
    rw [zpow_natCast, zpow_natCast, zpow_natCast] at e1
    have e2 := trπ _ (WeilDeligneTheory.mem_weilGroup_of_isFrob fK)
    rw [d1, last _ (WeilDeligneTheory.mem_weilGroup_of_isFrob fK), e1] at e2
    simpa using e2
  have hq : (1 : ℝ) < GaloisComparison.qq K P := by exact_mod_cast DworkFamily.G.BaseFieldRootsOfUnity.one_lt_residueCard₈ K P
  rcases (L.2 φ a hφ he).2 with ⟨-, s1, -⟩ | c | c
  · exact s1
  · refine (no_big hq (t := a ^ f) ?_ nα nβ (by rw [← inv_pow]; exact key)).elim
    rw [← pow_mul, mul_comm, pow_mul, c, qf]
    push_cast
    rfl
  · refine (no_big hq (t := a⁻¹ ^ f) ?_ nα nβ (by rw [← inv_pow, inv_inv, add_comm]; exact key)).elim
    rw [← pow_mul, mul_comm, pow_mul, c, qf]
    push_cast
    rfl
end ModularityOverCMFields.TwoFieldDescent
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke SupercuspidalCorrespondenceExists)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open TotallyRealModularity (hp2 pl hs)
noncomputable section
namespace ModularityOverCMFields.TwoFieldDescent
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

theorem card_sR (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (v : TotallyRealModularity.Pl k) : Multiset.card (TotallyRealModularity.TwoFieldGluing.sR ι k R v) = 2 := by
  rw [TotallyRealModularity.TwoFieldGluing.sR, Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map,
    Matrix.charpoly_natDegree_eq_dim]
  simp
end ModularityOverCMFields.TwoFieldDescent
namespace ModularityOverCMFields.U
open ModularityOverCMFields.TwoFieldDescent
theorem descent_of_sphericalBaseChangeExactCM (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (hArt : SolubleTowers.ArtinReciprocityForCharacters) (hU : TotallyRealModularity.CuspCM)
    (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (hF : CyclicBaseChange.BcF) (T : TotallyRealModularity.TrEq) (Tb : TotallyRealModularity.BaseChangeInductionTraces) (hX : TotallyRealFunctoriality.X2) (h0 : WeightZeroOrTowerImplication)
    (hW : WtC) (hE : SphericalBaseChangeExactCM) (LA : Z.LocalParameterDetOne₂) (LB : Z.InertiaTrivialSphericalOrSteinberg) : DescentCompositeIrreducible := by
  intro l _ k K₁ K₂ _ _ _ _ ι R π₁ π₂ t hR ⟨S₀, hS⟩ det irr m₁ m₂
  obtain ⟨⟨_, c₁⟩, ⟨_, c₂⟩⟩ := t.cm
  have fr : ∀ P hP, Off (insert l S₀) P → UnramifiedWithFrobeniusCharpoly ι k P R (hs (GaloisComparison.qq k P) (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP))) := fun P hP o =>
    TotallyRealModularity.TwoFieldGluing.fr_sR hR.1 hP (hS P hP (TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o).2)
  obtain ⟨ρ, u, wt, b₁, b₂⟩ := common H C hU hA hB hJ hF T Tb h0 hW hE t.g₁ t.g₂ t.dj hR irr fr m₁ m₂
  have M₁ := match_at hE t.g₁ u (witness_of_matching_form H C t.g₁.1 fr m₁) b₁
  have M₂ := match_at hE t.g₂ u (witness_of_matching_form H C t.g₂.1 fr m₂) b₂
  have ps : ∀ P hP, Off (insert l S₀) P → (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP)).prod = 1 := fun P hP o => by
    have := hP
    obtain ⟨φ, hφ⟩ := exists_frob k P
    exact TotallyRealModularity.TwoFieldGluing.prod_one' det hP (o l (by simp) Fact.out) hφ (card_sR ι R _) ((fr P hP o).2 φ hφ)
  have cc := cc_one I cheb hArt t.g₁.1 t.g₂.1 t.dj m₁.1.2.2 b₁ ps M₁ M₂
  have pr : ∀ᶠ v in cofinite, (satI {cf ρ two_pos} v).prod = 1 := (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ).mono fun v s => by
    rw [TotallyRealModularity.Bx.satI_singleton₂]
    exact TotallyRealModularity.IwahoriLevelLocal.sat_prod ρ cc v s
  have cI := h0 k {cf ρ two_pos} (TotallyRealModularity.PairingOfInductions.unit_s u) (ModularityOverCMFields.DescentOverCMBase.rank_s _) pr fun w x hx =>
    wt w x (by simpa [TotallyRealFunctoriality.coI, CF.f, cf] using hx)
  have w0 : W0 ρ := ⟨u, fun w => by simpa [TotallyRealFunctoriality.coI, CF.f, cf] using cI w, cc⟩
  obtain ⟨B₁, hB₁⟩ := M₁
  obtain ⟨B₂, hB₂⟩ := M₂
  obtain ⟨B₃, hB₃⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ)
  refine ⟨ρ, w0, fun P hP hl => sph_over I S C hX LA LB t.g₁.1 w0 m₁.1 b₁ P hP (m₁.2.1 P hP hl) (t.ur.1 P hP hl),
    insert l S₀ ∪ B₁ ∪ B₂ ∪ B₃, fun P hP o => ⟨⟨hP, hB₃ P hP fun p hp => o p (by simp [hp])⟩, fun d => ?_⟩⟩
  have o₀ : Off (insert l S₀) P := TotallyRealModularity.PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have e : AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v) = TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP) := by
    rcases d with d | d
    · exact (hB₁ P hP (TotallyRealModularity.PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o) d).2
    · exact (hB₂ P hP (TotallyRealModularity.PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o) d).2
  have h2 : hp2 ρ P hP = hs (GaloisComparison.qq k P) (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP)) := by rw [← e]; rfl
  rw [h2]
  exact fr P hP o₀
end ModularityOverCMFields.U
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf satI und fd)
open TotallyRealModularity (pl hs sI)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
theorem U.baseChange_cuspidal_of_degreeOne_match (I : AutomorphicTensorProduct.In) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hX : TotallyRealFunctoriality.X2) (hCC : TotallyRealModularity.CentralCharacterFromSatake) (h0 : WeightZeroOrTowerImplication) (hW : WtC) (hE : SphericalBaseChangeExactCM)
    (hA : Z.LocalParameterDetOne₂) (hL : Z.InertiaTrivialSphericalOrSteinberg) : U.BcW := by
  intro l _ K F K₁ N₀ _ _ _ _ ι R π S hKF fK₁ hKK₁ w0 hKl hR hIrr hfr hS hSN
  obtain ⟨B₀, hB₀⟩ := hfr
  have u₀ : AutomorphicTensorProduct.Unit {cf π two_pos} := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact w0.1
  obtain ⟨A, uA, wb⟩ := hB K F hKF (.inr ‹_›) (.inr ‹_›) _ u₀
  have r₀ : AutomorphicTensorProduct.rank {cf π two_pos} = 2 := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
  have sU : ∀ᶠ v in cofinite, (π.loc (AutomorphicTensorProduct.und hKF v)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have : Infinite (AutomorphicTensorProduct.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, s, s₀⟩ := (wb.and ((PolarisedDeformation.mm2.sph_ae' A).and sU)).exists
  have rA : AutomorphicTensorProduct.rank A = 2 := by
    have a := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I s
    have b := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I (A := {cf π two_pos}) (v := AutomorphicTensorProduct.und hKF v) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s₀)
    rw [e, Multiset.card_map, b, r₀] at a
    exact a.symm
  have pr : ∀ᶠ v in cofinite, (satI A v).prod = 1 := (wb.and sU).mono fun v ⟨e, s⟩ => by
    have p : (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und hKF v))).prod = 1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π w0.2.2 _ s
    rw [e, TotallyRealModularity.Bx.satI_singleton₂, Multiset.prod_map_pow, Multiset.map_id', p, one_pow]
  have c₀ : ∀ w', TotallyRealFunctoriality.coI {cf π two_pos} w' = {(1, 0), (-1, 0)} := fun w' => by simpa [TotallyRealFunctoriality.coI] using w0.2.1 w'
  have cA := h0 F A uA rA pr ((hW K F hKF _ A u₀ uA).1 wb fun w' x hx => by
    rw [c₀] at hx
    simpa using hx)
  obtain ⟨Bw, hBw⟩ := LocalLanglandsCorrespondence.pg.off_of_ev wb
  obtain ⟨N, fN, hN⟩ := AutomorphyLiftingStatement.exists_ker (inferInstance : FiniteDimensional ℚ K) hR
  obtain ⟨B₃, hB₃⟩ := DworkFamily.CharacterTwistImage.ram_B fN
  set B : Finset ℕ := B₀ ∪ Bw ∪ B₃ ∪ S with hBdef
  have fM : FiniteDimensional ℚ (F ⊔ K₁ : Fld) := IntermediateField.finiteDimensional_sup F K₁
  have : NumberField (F ⊔ K₁ : Fld) := ⟨⟩
  have loc1 : ∀ P hP, Off B P → Dec P ≤ Gal (F ⊔ K₁) → ∀ φ, IsFrob F P φ →
      CuspidalCongruenceTransfer.ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq F P) (sI A P hP)) φ := fun P hP o hD φ hφ => by
    have o₀ : Off B₀ P := fun p hp => o p (by simp [B, hp])
    have ow : Off Bw P := fun p hp => o p (by simp [B, hp])
    have o₃ : Off B₃ P := fun p hp => o p (by simp [B, hp])
    have oS : Off S P := fun p hp => o p (by simp [B, hp])
    exact CuspidalCongruenceTransfer.frob_cg I hKF ι R π A P hP (hS P hP oS) hR.1.red
      (fun g hg => (hN g (hB₃ P hP o₃ hg.1)).2) (hBw P hP ow)
      (fun ψ hψ => ResidualCongruenceCuspidality.cg_of_frob ι (hB₀ P hP o₀ (hD.trans (Gal_anti le_sup_right))) hψ) φ hφ
  have iR : IsRep (Gal (F ⊔ K₁)) R := ⟨fun a ha b hb => hR.1 a (Gal_anti (hKF.trans le_sup_left) ha) b
    (Gal_anti (hKF.trans le_sup_left) hb), hR.2.mono fun x hx => Gal_anti (hKF.trans le_sup_left) hx⟩
  obtain ⟨π', rfl⟩ := ResidualCongruenceCuspidality.cuspidal_of_congruent_irreducible_over_ext ι le_sup_left A R rA cA iR hIrr ⟨B, fun P hP o hD => loc1 P hP o hD⟩
  have uπ : π'.Unitary := uA _ (Multiset.mem_singleton_self _)
  have parC : ∀ w, π'.parC w = {(1, 0), (-1, 0)} := fun w => by simpa [TotallyRealFunctoriality.coI] using cA w
  have prπ : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π' v).prod = 1 := pr.mono fun v h => by rwa [TotallyRealModularity.Bx.satI_singleton₂] at h
  have cc : π'.IsCC (Hecke.one F) := hCC F 2 π' two_pos uπ prπ
  have w0' : W0 π' := ⟨uπ, parC, cc⟩
  have rw' := (hX K F hKF (.inr ‹_›) (.inr ‹_›) _ _ u₀ uA).1 wb
  have last : ∀ P hP, ∀ g ∈ WeilDeligneTheory.WW F P, Z.tr π' P hP g = Z.tr π P hP g := fun P hP g hg => by
    have := congrFun (rw' P hP) g
    have e2 : WeilDeligneTheory.restrictConjCharacter (PolarisedDeformation.pt F P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos}) g =
        LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos} g := by
      have hg' : g ∈ (PolarisedDeformation.pt F P hP).W := hg
      simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, hg']
    exact this.trans e2
  have sph : ∀ P : Ideal Zb, P.IsMaximal → Off S P → PolarisedDeformation.Sph π' P := fun P hP o => by
    obtain ⟨hP', s⟩ := hS P hP o
    have x := (hE K F hKF _ _ u₀ uA r₀ wb P hP).1 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
    exact ⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 x⟩
  have iw : ∀ P ∈ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S P}, PolarisedDeformation.HasIwahoriFixedVector π' P := fun P hPU => by
    obtain ⟨hP, hO⟩ := hPU
    exact (hL F π' w0' P hP fun τ hτ => by
      have hτW : τ ∈ WeilDeligneTheory.WW F P := ((hA F π' cc).1 P hP).2.2.2 hτ
      rw [last P hP τ hτW]
      exact hKl P hP τ ⟨hτ.1, Gal_anti hKF hτ.2⟩ (hSN P hP hO hτ)).1
  refine ⟨π', ⟨w0', fun P hP nU => sph P hP (by_contra fun h => nU ⟨hP, h⟩), iw⟩, fun P hP oS hloc => ?_⟩
  have := hP
  have q : GaloisComparison.qq F P = GaloisComparison.qq K P := PolarisedDeformation.hi.qq_eq_of_loc_le_gal hKF hloc
  obtain ⟨hP', s⟩ := hS P hP oS
  have e := ((hE K F hKF _ _ u₀ uA r₀ wb P hP).2 hloc).2 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
  rw [← BaseChangeFrobenius.hp2_eq π', ← BaseChangeFrobenius.hp2_eq π, q, e]
theorem U.bcW (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (_tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication)
    (wt : WtC) (ex : SphericalBaseChangeExactCM) : U.BcW :=
  U.baseChange_cuspidal_of_degreeOne_match I bw x2 TotallyRealModularity.cc w0 wt ex (Z.localParameterDetOne_of S) (Z.inertiaTrivialSphericalOrSteinberg_of S C Z.psU)
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.U
open SplitPrimesLargeImage ModularityOverCMFields.BigImageIrreducibility

theorem cgKOf : CgKOf := by
  rintro ⟨C₁, hA⟩ hW hFl - hQ ⟨C₂, hRs⟩ hLA hKp -
  refine ⟨max (max C₁ C₂) 5, fun l _ k K₁ K₂ _ _ ι R r q ρ hC sl hq res dual two sq mt => ?_⟩
  have c1 : C₁ < l := by omega
  have c2 : C₂ < l := by omega
  have c5 : 5 ≤ l := by omega
  obtain ⟨⟨nK₁, cK₁⟩, ⟨nK₂, cK₂⟩⟩ := two.cm
  obtain ⟨w0, sphl, B₀, hB₀⟩ := mt
  obtain ⟨B₁, hB₁⟩ := hq.unr
  have kK₁ := two.g₁.1
  have kK₂ := two.g₂.1
  have gk₁ : Gal K₁ ≤ Gal k := Gal_anti kK₁
  obtain ⟨X₀, fX₀, -, redX₀⟩ := exists_galois_field_reduction_trivial hq.rep
  have gq₁ : L.IsDecomposedGenericPrime K₁ (red R) q := by
    obtain ⟨a, b, -, d, e⟩ := hq.gq
    exact ⟨a, b, sq, d, fun Q Q' φ φ' h1 h2 h3 h4 h5 h6 => ⟨fun g hg => (e Q Q' φ φ' h1 h2 h3 h4 h5 h6).1 g
      ⟨hg.1, gk₁ hg.2⟩, (e Q Q' φ φ' h1 h2 h3 h4 h5 h6).2⟩⟩
  obtain ⟨q', q'T, gq'⟩ := hQ l K₁ (red R) q (B₀ ∪ B₁) inferInstance
    (fun a ha b hb => LiftingHypothesesRestriction.red_mul hq.rep.1 (gk₁ ha) (gk₁ hb)) ⟨X₀, fX₀, fun g hg => redX₀ g hg.2⟩ gq₁
  have sk : EllipticTateModule.SplC q' k := fun Q h1 h2 => (gq'.2.2.1 Q h1 h2).trans gk₁
  obtain ⟨Y, fY, leY, nY, -⟩ := exists_normal' (N := K₁ ⊔ K₂) (AutomorphyLiftingStatement.fd_sup inferInstance inferInstance)
  obtain ⟨-, NA, fNA, gNA, kNA⟩ := hLA k ρ w0.2.2
  obtain ⟨n, hn1, hn⟩ := Nat.exists_infinite_primes ((B₀ ∪ B₁).sup id + l + 51)
  have nS : n ∉ (B₀ ∪ B₁).erase l := fun h => by
    have h2 : id n ≤ (B₀ ∪ B₁).sup id := Finset.le_sup (Finset.mem_of_mem_erase h)
    simp only [id] at h2
    omega
  refine ⟨w0, sphl, insert l (B₀ ∪ B₁), fun P hP o => ?_⟩
  have lP : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) Fact.out
  have oT : Off (B₀ ∪ B₁) P := off_mono (Finset.subset_insert _ _) o
  refine ⟨(hB₀ P hP (off_mono Finset.subset_union_left oT)).1, fun φ hφ => ?_⟩
  obtain ⟨F, S', hkF, ⟨nF, cmF⟩, bF, lF, qF, SS', lS', qS', lvF, hU, dF, hZF⟩ :=
    hFl (max (max C₁ C₂) 5) l k ((B₀ ∪ B₁).erase l) {P} NA NA Y q' n fNA gNA fNA gNA fY
      ⟨bot_le, fun g _ h hh => nY g h hh⟩ hC sl gq'.1 sk hn (by omega) (by omega) (by simp) nS
      (fun h => q'T (Finset.mem_of_mem_erase h))
      (fun Q m => by
        rw [Finset.mem_singleton.1 m]
        exact ⟨hP, off_mono (Finset.erase_subset _ _) oT, lP⟩)
  obtain ⟨oS, hz⟩ := hZF P (Finset.mem_singleton_self _)
  have hz1 := hz 1 (one_mem _)
  rw [one_smul] at hz1
  obtain ⟨hloc, spP⟩ := hz1
  have gF : Gal F ≤ Gal k := Gal_anti hkF
  have fF : FiniteDimensional ℚ F := inferInstance
  have fN₁ : FiniteDimensional ℚ (F ⊔ K₁ : Fld) := AutomorphyLiftingStatement.fd_sup fF inferInstance
  have fN₂ : FiniteDimensional ℚ (F ⊔ K₂ : Fld) := AutomorphyLiftingStatement.fd_sup fF inferInstance
  have uM : UnramIn l ((F ⊔ K₁) ⊔ (F ⊔ K₂)) := fun Q h1 h2 g hg => by
    rw [Gal_sup, Gal_sup, Gal_sup]
    have a := (Ine_le_Dec Q).trans (lF.2 Q h1 h2) hg
    exact ⟨⟨a, two.ur.1 Q h1 h2 hg⟩, ⟨a, two.ur.2 Q h1 h2 hg⟩⟩
  obtain ⟨L', fL', leL, nL, uL⟩ := exists_normal' (AutomorphyLiftingStatement.fd_sup fN₁ fN₂)
  have leF₁ : F ≤ (F ⊔ K₁) ⊔ (F ⊔ K₂) := le_sup_left.trans le_sup_left
  obtain ⟨resL, -, -⟩ := hKp l k L' r c5 fL' ⟨hkF.trans (leF₁.trans leL), fun g _ h hh => nL g h hh⟩ (uL l uM) res
  have im : ∀ {E : Fld}, E ≤ (F ⊔ K₁) ⊔ (F ⊔ K₂) → k ≤ E → ImA E (red R) :=
    fun a b => img_mid res dual resL (Gal_anti (a.trans leL)) (Gal_anti b)
  have noff : ∀ Q : Ideal Zb, Q.IsMaximal → Q ∉ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} → Off S' Q :=
    fun Q h u => by_contra fun n => u ⟨h, n⟩
  have offT : ∀ Q : Ideal Zb, Off S' Q → (l : Zb) ∉ Q → Off (B₀ ∪ B₁) Q :=
    fun Q a b => off_erase (off_mono SS' a) b
  obtain ⟨π', lev, ex⟩ := hW l k F K₁ NA ι R ρ S' hkF inferInstance kK₁ w0 kNA hq.rep
    (irreducible_of_big_image (im le_sup_left (hkF.trans le_sup_left)))
    ⟨B₀, fun Q hQ a d => (hB₀ Q hQ a).2 (Or.inl d)⟩
    (fun Q hQ a => by
      by_cases h : (l : Zb) ∈ Q
      · exact sphl Q hQ h
      · exact (hB₀ Q hQ (off_mono Finset.subset_union_left (offT Q a h))).1)
    (fun Q hQ a => (hU Q hQ a).2)
  have cgd : ∀ Q hQ, Cmp l F ∅ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} Q → Dec Q ≤ Gal F →
      (Dec Q ≤ Gal K₁ ∨ Dec Q ≤ Gal K₂) → ∀ φ, IsFrob F Q φ → ∃ H : (Ol l)[X],
      (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π' Q hQ ∧
        H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly := fun Q hQ c dF d φ hφ => by
    have oQ := noff Q hQ c.2.1
    have lc : AutomorphyLiftingStatement.loc k Q ≤ Gal F := inf_le_left.trans dF
    rw [ex Q hQ oQ lc]
    have fh := (hB₀ Q hQ (off_mono Finset.subset_union_left (offT Q oQ c.2.2.1))).2 d
    exact poly_of (fh.2 φ (frob_down hQ hkF lc hφ))
  have gw : IsGenericWithConjugatesIn F (F ⊔ K₁) (red R) := isGenericWithConjugatesIn_of_split gq' fun Q h1 h2 g hg => by
    rw [Gal_sup]; exact ⟨qF Q h1 h2 hg, gq'.2.2.1 Q h1 h2 hg⟩
  have t : Tg₀ F {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} R :=
    { rep := ⟨fun a ha b hb => hq.rep.1 a (gF ha) b (gF hb), hq.rep.2.mono gF⟩
      det := fun g h => hq.det g (gF h)
      unr := fun Q hQ u h g hg => hB₁ Q hQ (off_mono Finset.subset_union_right (offT Q (noff Q hQ u) h)) g ⟨hg.1, gF hg.2⟩
      box := fun Q hQ h => LiftingHypothesesRestriction.box_of fF (sl Q hQ h) (lF.2 Q hQ h) (hq.box Q hQ h)
      img := Or.inl (im leF₁ hkF)
      gen := by
        obtain ⟨σ, a, b, c⟩ := gw
        exact ⟨σ, fun x => Gal_anti le_sup_left (a x), b, c⟩ }
  have cg := hA l F (F ⊔ K₁) (F ⊔ K₂) ι ∅ _ π' (red R) bF (largeUnramifiedSplitPrime_of ⟨by omega, lF.2⟩ bF) lvF
    (fun a ha b hb => LiftingHypothesesRestriction.red_mul hq.rep.1 (gF ha) (gF hb)) ⟨X₀, fX₀, fun g _ hg => redX₀ g hg⟩
    (fun g h => ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (hq.det g (gF h)))
    (fun E fE ov => hRs l F E _ R bF ⟨by omega, lF.2⟩ t ov)
    ⟨fN₁, le_sup_left, gal_N hkF two.g₁⟩ ⟨fN₂, le_sup_left, gal_N hkF two.g₂⟩
    (prod_of two.dj dF (le_sup_left.trans leY) (le_sup_right.trans leY) hkF kK₂)
    (im le_rfl (hkF.trans leF₁)) gw lev
    (fun Q hQ c d => cgd Q hQ c (d.trans (Gal_anti le_sup_left)) (Or.inl (d.trans (Gal_anti le_sup_right))))
    (fun Q hQ c d => cgd Q hQ c (d.trans (Gal_anti le_sup_left)) (Or.inr (d.trans (Gal_anti le_sup_right))))
  have hq' : GaloisComparison.qq F P = GaloisComparison.qq k P := residueCard_eq_of_local_le hP hkF hloc
  have hF : IsFrob F P φ := ⟨hloc ⟨frob_Dec hφ, hφ.1⟩, fun x => by
    have := hφ.2 x
    rw [show Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) from hq']
    exact this⟩
  obtain ⟨H, e1, e2⟩ := cg P hP ⟨fun _ h => absurd h (Finset.notMem_empty _), fun h => h.2 oS, lP, spP⟩ φ hF
  exact ⟨H, by rw [e1, ex P hP oS hloc], e2⟩
end ModularityOverCMFields.U
end
end
section
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
theorem curveC : CurveC := curveCOf (locCOf (manyCOf (DworkFamily.F.hi1 (DworkFamily.F.hilbert_irreducibility_galois_of_root DworkFamily.F.hilbert_irreducibility_root_form)))) (glob3Of redJ) tGen TotallyRealModularity.shapeF
  (Y.yQcOf_holds (Y.moret_bailly_weil_restriction_reduction MoretBaillyTheory.moretBaillyTotallyReal_holds MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds)) Y.jointMonodromyAtNode_holds Y.componentTransitivity_holds Y.torsionCoverExists_holds Y.torsionCoverLocalProperties_holds Y.fam Y.goodReductionIsOpen_holds) (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂)
theorem bcL' : L.BcL :=
  L.bcL op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex
theorem modularityLiftingOverBase_of_splitLiftingStep (b : Prop) (h : SplitLiftingStep b) : ModularityLiftingOverBase b := modularity_lifting_cm_reduction b h ModularityAssembly.tmp L.quasiUnipotentInertia_holds L.fldL L.genOf bcL' (Z.localParameterDetOne_of op.op4.op3.supercuspidalCorrespondenceExists_holds) L.decomposedGenericPrimeAvoidsFinite_holds
  (ModularityAssembly.potentialModularityGaloisCMField_of_baseChange ModularityAssembly.ex) (ModularityAssembly.cmFieldConclusion_of_sphericalBaseChange ModularityAssembly.ex) imIrr
theorem desc : DescentCompositeIrreducible := descent_of_sphericalBaseChangeExactCM ⟨op.core.gl, op.op4.op3.supercuspidalCorrespondenceExists_holds⟩ LocalLanglandsCorrespondence.Top.theoremC op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds TotallyRealModularity.chebotarevDegreeOne_holds SolubleTowers.PrescribedCharacters.art
  ModularityAssembly.cusp op.aiW op.bcW TotallyRealModularity.adj (CyclicBaseChange.bcF op.core.gl) TotallyRealModularity.trEq' TotallyRealModularity.baseChangeInductionTraces_holds op.op4.op3.X2' ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex
  (Z.localParameterDetOne_of op.op4.op3.supercuspidalCorrespondenceExists_holds) (Z.inertiaTrivialSphericalOrSteinberg_of op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC Z.psU)
theorem cgK (h : CgAllD) : CgK := cgKOf h
  (bcW op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex) L.fldL L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
  (resOf imIrr) (Z.localParameterDetOne_of op.op4.op3.supercuspidalCorrespondenceExists_holds) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
theorem potentialModularityGaloisDisjoint_of_cm (b : Prop) (h : PotentialModularityCM b) : PotentialModularityGaloisDisjoint b :=
  potentialModularityImplication_of_hyp ⟨op.core.gl, op.op4.op3.supercuspidalCorrespondenceExists_holds⟩ b h ModularityAssembly.cusp TotallyRealModularity.baseChangeInductionTraces_holds op.bcW ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex TotallyRealModularity.inertia_preserves_SL2_holds imIrr
theorem tru : TrU := trU TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr RamanujanSelberg.up
theorem resU : ResOfU := resOfU imIrr
end ModularityOverCMFields.U
end
section
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
theorem fontaineMazurCrystalline_of_liftingSteps (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : SplitLiftingStep b) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) : FontaineMazurCrystalline₂ b :=
  fontaine_mazur_cm_reduction b (potentialModularityGaloisDisjoint_of_cm b (potential_modularity_reduction ModularityAssembly.w0 TotallyRealModularity.chebotarevDegreeOne_holds b u curveC auxiliaryField_exists (modularity_of_liftingOnePlaceBound h g) ModularityAssembly.tmp L.quasiUnipotentInertia_holds L.genOf bcL' (Z.localParameterDetOne_of op.op4.op3.supercuspidalCorrespondenceExists_holds)
    TotallyRealModularity.inertia_preserves_SL2_holds TotallyRealModularity.FontaineLaffaille.boxFl imIrr)) desc (cgK w) (modularityLiftingOverBase_of_splitLiftingStep b s) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
theorem fontaineMazur_cmField_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : Lift1U) (w : CgAllD) : FontaineMazurCrystalline₂ True := fontaineMazurCrystalline_of_liftingSteps True h g (liftOf.1 h) (liftOf.2.2.1 u) w
theorem fontaineMazurCrystalline_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurCrystalline₂ False :=
  fontaineMazurCrystalline_of_liftingSteps False h g (liftOf.2.1 s) (liftOf.2.2.2 u) w
theorem fmc (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : Lift1U) (w : CgAllD) : FontaineMazurOrdinaryCMField := tru.1 (fontaineMazur_cmField_of_lifting h g u w)
theorem fontaineMazurCM_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurWithoutRamanujan := tru.2.1 (fontaineMazurCrystalline_of_lifting h g s u w)
theorem modLift0 (s : Lift) : ModularityLiftingWithoutRamanujan := tru.2.2 (modularityLiftingOverBase_of_splitLiftingStep False (liftOf.2.1 s))
end ModularityOverCMFields.U
end
section
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
theorem fontaineMazur_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : WithoutGenericity.FontaineMazurCrystallineCMSplit ∧ CrystallineAutomorphyCMField.Main ∧ OrdinaryModularityCMField.Main :=
  have f := fontaineMazurCrystalline_of_lifting h g s u w
  ⟨(fontaine_mazur_transport RamanujanSelberg.up).1 f, crystallineAutomorphy_of_fontaineMazur ((fontaine_mazur_transport RamanujanSelberg.up).1 f), fontaineMazur_automorphy_cmField TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr f⟩
theorem curveV : CurveV := curveVOf (locCOf (manyCOf (DworkFamily.F.hi1 (DworkFamily.F.hilbert_irreducibility_galois_of_root DworkFamily.F.hilbert_irreducibility_root_form)))) (glob3Of redJ) tGen TotallyRealModularity.shapeF
  (Y.yQcOf_holds (Y.moret_bailly_weil_restriction_reduction MoretBaillyTheory.moretBaillyTotallyReal_holds MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds)) Y.jointMonodromyAtNode_holds Y.componentTransitivity_holds Y.torsionCoverExists_holds Y.torsionCoverLocalProperties_holds Y.fam Y.goodReductionIsOpen_holds) (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂)
theorem fontaineMazurUnram_of_lifting (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : FontaineMazurUnram b :=
  have S := op.op4.op3.supercuspidalCorrespondenceExists_holds
  fontaine_mazur_unram_reduction b (potential_modularity_galois_unram_reduction ⟨op.core.gl, S⟩ b (potential_modularity_unram_reduction ModularityAssembly.w0 TotallyRealModularity.chebotarevDegreeOne_holds b u curveV equalResidueDegreeFieldExists_holds (modularity_of_liftingOnePlaceBound h g) ModularityAssembly.tmp L.quasiUnipotentInertia_holds L.genOf bcL'
      (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds x imIrr) ModularityAssembly.cusp TotallyRealModularity.baseChangeInductionTraces_holds op.bcW ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex TotallyRealModularity.inertia_preserves_SL2_holds imIrr) desc
    (congruenceCMFieldUnramImplication_holds w (bcW op.core.gl S LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex) equalResidueDegreeFieldExists_holds L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
      resU (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds imIrr)
    (modularity_lifting_unram_reduction b u ModularityAssembly.tmp L.quasiUnipotentInertia_holds equalResidueDegreeFieldExists_holds L.genOf bcL' (Z.localParameterDetOne_of S) L.decomposedGenericPrimeAvoidsFinite_holds (ModularityAssembly.potentialModularityGaloisCMField_of_baseChange ModularityAssembly.ex) (ModularityAssembly.cmFieldConclusion_of_sphericalBaseChange ModularityAssembly.ex) imIrr) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
theorem fontaineMazurGL2CMUnramified_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : Lift0U) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : WithoutGenericity.FontaineMazurGL2CMUnramified :=
  (trV RamanujanSelberg.up).1 (fontaineMazurUnram_of_lifting False h g (liftOf.2.2.2 u) w x)
end ModularityOverCMFields.U
end
