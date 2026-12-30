import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ComplexBorelSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Main
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.CompactInvariance
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.FrameExistence
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.Statements.TraceFormula.TwistedTraceFormula
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.LevelSubgroup
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.PadicGroups.GL2.HeckeCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ArchimedeanTorus
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ClosedFormGerms
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.IdealsProductZero
import Gln.Functoriality.SmallRank.Analysis.ParametricIntegrals.LocallyConstantParameter
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.RationalPointsUnipotent
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.TorusHeckeAction
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.AdelicHeight
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.TriangularSubgroups
import Gln.Functoriality.SmallRank.Adeles.StrongApproximation.TotallyComplexField
import Gln.Functoriality.SmallRank.HarmonicAnalysis.BumpFunctions.UnitaryConjugationInvariant
import Gln.Functoriality.SmallRank.AutomorphicForms.IsotypicRepresentations.PureVectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.CMFieldCuspForms.ReducibleTrace
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.GaloisRepresentations
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.HarmonicCochain
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.CasimirKillsHarmonic
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.TorusDerivative
section
open Matrix UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula Filter Topology NumberField
open scoped Matrix.Norms.Operator NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
theorem hwT {N : ℕ} : DefiniteUnitaryGroup.IsHighestWeightRep (0 : Fin N → ℤ) (1 : GL (Fin N) ℂ →* WeilDeligneTheory.Mat 1 ℂ) := by
  refine ⟨⟨0, fun _ _ => 1, fun g i j => ?_⟩, ⟨one_pos, fun V _ => ?_⟩, 1, one_ne_zero, fun b _ => ?_⟩
  · have e : i = j := Subsingleton.elim _ _
    subst e
    simp
  · by_cases h : V = ⊥
    · exact Or.inl h
    · right
      obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      refine eq_top_iff.2 fun x _ => ?_
      have hv0 : v 0 ≠ 0 := fun e => v0 (funext fun i => by rw [Subsingleton.elim i 0, e]; rfl)
      have : x = (x 0 / v 0) • v := funext fun i => by
        rw [Subsingleton.elim i 0]
        simp [hv0]
      rw [this]
      exact V.smul_mem _ hv
  · simp
section
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E]
def trivialWeight : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 E 1) where
  a := fun _ => 0
  anti := fun _ => antitone_const
  cj := fun _ _ => by simp
  d := fun _ => 1
  ξ := fun _ => 1
  hw := fun _ => hwT
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
abbrev sT : Sym (GiTwo E) ((UnitaryTraceFormula.A0 E 1).I → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) (Σₗ _ : (UnitaryTraceFormula.A0 E 1).I, Sy.ιP (1 + 1)) (Σ _ : (UnitaryTraceFormula.A0 E 1).I, Sy.ιK (1 + 1)) :=
  symP (1 + 1) (UnitaryTraceFormula.A0 E 1).I
abbrev wT : (sT E).CoefficientSystem (∀ i : (UnitaryTraceFormula.A0 E 1).I, Fin 1 × Fin 1) :=
  cfP (N := 1 + 1) (I := (UnitaryTraceFormula.A0 E 1).I) (d := fun _ => 1) (ξ := fun _ => 1) (a := fun _ => 0) fun _ => hwT
theorem trivialCoefficient_W_eq_one (x) : (wT E).W x = 1 := by
  refine (Sym.CoefficientSystem.pi_W _ _ _ _ _ x).trans ?_
  ext a b
  have e : a = b := Subsingleton.elim _ _
  subst e
  rw [SP.piKronecker_apply₂, one_apply_eq]
  refine Finset.prod_eq_one fun i _ => ?_
  have := (ExteriorWeightCohomology.coefficientSystem_trivial_of_weight_zero (hwT (N := 1 + 1))).2 (x i)
  exact this ▸ one_apply_eq _
theorem symA_trivialWeight : GeneralLinearSymmetricSpaceData (trivialWeight E).ξ (sT E) (wT E) :=
  generalLinearSymmetricSpaceData_pi (trivialWeight E).ξ _ (fun i => Wt.generalLinearCoefficientSystem_I_mul_I _) fun i g => Wt.generalLinearCoefficientSystem_tr _ g
theorem symW_zero_trivialWeight : ArchimedeanWeightProperties (fun _ _ => 0) (sT E) (wT E) :=
  archimedeanWeightProperties_pi _ UnitaryBaseChange.w1 (Wt.w3S_of Wt.csInf) (ExteriorWeightCohomology.w4 (Wt.w3S_of Wt.csInf))
end
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
theorem card_index_eq_four_mul_card_complexPlaces (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] :
    Fintype.card (Σₗ _ : (UnitaryTraceFormula.A0 E 1).I, Sy.ιP (1 + 1)) = 4 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  have e : Fintype.card (Σₗ _ : (UnitaryTraceFormula.A0 E 1).I, Sy.ιP (1 + 1)) = Fintype.card (Σ _ : (UnitaryTraceFormula.A0 E 1).I, Sy.ιP (1 + 1)) :=
    Fintype.card_congr toLex.symm
  rw [e, Fintype.card_sigma]
  simp only [Fintype.card_fin, herm_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm]
  rfl
end LocallySymmetricDeRham.DiscreteBruhatBound
namespace LocallySymmetricDeRham
open DiscreteBruhatBound
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
theorem DiscreteBruhatBound.gTwoEx_aux : GTwoEx := by
  rintro hAut ⟨ex, id', sp, dc⟩ hB hArc hSM hGl hMS hH2 E _ _
  obtain ⟨d⟩ := UnitaryTraceFormula.nonempty_latticeDatum E 1 UnitaryBaseChange.soft SimpleTraceFormula.soft SimpleTraceFormula.smoothedCuspFormsBounded₂_holds
  have := d.lgH
  have := d.lgF
  have := d.hf
  have := d.hG
  have sf := UnitaryBaseChange.soft E (UnitaryTraceFormula.StandardMatrixAlgebra E (1 + 1)) (1 + 1) (UnitaryTraceFormula.A0 E 1) (Nat.succ_pos _)
  have lg : HasCompactOpenSubgroupBasis (GLTwoFiniteAdelic E) := sf.2.2.2.2.1
  have sa := symA_trivialWeight E
  have st := UnitaryTraceFormula.setH d (trivialWeight E) (sT E) (wT E) sa
  obtain ⟨M, i, I, hH, -⟩ := hAut ex sp id' dc _ _ _ _ _ _ d.g (sT E) (wT E) lg (UnitaryTraceFormula.smooth_of_contDiff_chart d _ sa.r) sa.II 1 _ st.th
  have br := UnitaryTraceFormula.spectralComparison_latticeDatum d hB hArc hSM hGl hMS hH2 ExteriorWeightCohomology.w5 hH
  let e : Fin (Fintype.card (AutomorphicRepresentationsGL.CP E)) ≃ (UnitaryTraceFormula.A0 E 1).I := (Fintype.equivFin (AutomorphicRepresentationsGL.CP E)).symm
  refine ⟨d.lgH, d.lgF, ⟨{
    d := d
    ι := Σₗ _ : (UnitaryTraceFormula.A0 E 1).I, Sy.ιP (1 + 1)
    κ := Σ _ : (UnitaryTraceFormula.A0 E 1).I, Sy.ιK (1 + 1)
    δ := ∀ i : (UnitaryTraceFormula.A0 E 1).I, Fin 1 × Fin 1
    fι := inferInstance
    oι := inferInstance
    fκ := inferInstance
    dκ := inferInstance
    fδ := inferInstance
    dδ := inferInstance
    uδ := ⟨⟨fun _ => (0, 0)⟩, fun a => funext fun i => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    S := sT E
    w := wT E
    w1 := trivialCoefficient_W_eq_one E
    wt := symW_zero_trivialWeight E
    K := sa.K
    r := fun x i => rfl
    top := Submodule.pi_top _
    lie := @lieM (1 + 1) (UnitaryTraceFormula.A0 E 1).I (UnitaryTraceFormula.A0 E 1).fin (TwistedTraceFormula.complexPlaceLinearOrder E 1) _ _
    pl := fun p => (ofLex p).1
    plY := fun j i h => Y_zero j i h
    plucker₂ := Sigma.fst
    plX := fun j i h => X_zero j i h
    dim := card_index_eq_four_mul_card_complexPlaces E
    glTwoFiniteAdelicGroupProperty := lg
    glTwoSmoothness := UnitaryTraceFormula.smooth_of_contDiff_chart d _ sa.r
    M := M
    i := i
    I := I
    harm := hH
    glTwoCompatibility := br
    z := centralDirections₂ e (Nat.succ_pos 1)
    zc := mem_centralDirections_iff e _ }⟩⟩
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology ComplexConjugate Pointwise
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
open FirstOrderOperators
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {𝔸 : Type} [CommGroup 𝔸] [TopologicalSpace 𝔸] [IsTopologicalGroup 𝔸] [LocallyCompactSpace 𝔸] [T2Space 𝔸]
  [MeasurableSpace 𝔸] [BorelSpace 𝔸] [SecondCountableTopology 𝔸] (ν : Measure 𝔸) [ν.IsHaarMeasure]
  {Λ : Subgroup 𝔸} {f : 𝔸 → ℝ} {ζ : 𝔸 →* G × Gf} {Γ : Subgroup (G × Gf)} {L : Subgroup Gf}
def AveragedForm (f : 𝔸 → ℝ) (ζ : 𝔸 →* G × Gf) (ν : Measure 𝔸) (c : Frm G Gf ι) : Frm G Gf ι := fun x => ∫ z, f z • c (x * ζ z) ∂ν
structure Cen (Γ : Subgroup (G × Gf)) (Λ : Subgroup 𝔸) (ζ : 𝔸 →* G × Gf) : Prop where
  cont : Continuous ζ
  comm : ∀ z x, ζ z * x = x * ζ z
  lat : ∀ l ∈ Λ, ζ l ∈ Γ
theorem Cen.c1 (h : Cen Γ Λ ζ) (z : 𝔸) (g : G) : (ζ z).1 * g = g * (ζ z).1 := by
  simpa using congrArg Prod.fst (h.comm z (g, 1))
theorem Cen.c2 (h : Cen Γ Λ ζ) (z : 𝔸) (u : Gf) : (ζ z).2 * u = u * (ζ z).2 := by
  simpa using congrArg Prod.snd (h.comm z (1, u))
theorem Cen.k1 (h : Cen Γ Λ ζ) : Continuous fun z => (ζ z).1 := continuous_fst.comp h.cont
theorem Cen.k2 (h : Cen Γ Λ ζ) : Continuous fun z => (ζ z).2 := continuous_snd.comp h.cont
theorem dec_lev (hB : IsBruhatFunction₂ Λ f) (h : Cen Γ Λ ζ) {L : Subgroup Gf} (hL : IsOpen (L : Set Gf)) (y : Gf) :
    ∃ (T : Finset (Gf ⧸ L)) (a : Gf ⧸ L → Gf) (fa : Gf ⧸ L → 𝔸 → ℝ), (∀ k, Continuous (fa k) ∧ HasCompactSupport (fa k)) ∧
      ∀ q : Gf → Finset ι → ℂ, (∀ y', ∀ u ∈ L, q (y' * u) = q y') → ∀ z, f z • q (y * (ζ z).2) = ∑ k ∈ T, fa k z • q (a k) := by
  classical
  have : DiscreteTopology (Gf ⧸ L) := QuotientGroup.discreteTopology hL
  let p : 𝔸 → Gf ⧸ L := fun z => ((y * (ζ z).2 : Gf) : Gf ⧸ L)
  have hp : Continuous p := QuotientGroup.continuous_mk.comp (continuous_const.mul h.k2)
  have fin : (p '' tsupport f).Finite := (hB.cpt.isCompact.image hp).finite_of_discrete
  refine ⟨fin.toFinset, Quotient.out, fun k z => f z * (if p z = k then 1 else 0), fun k => ⟨?_, hB.cpt.mul_right⟩, fun q hq z => ?_⟩
  · exact hB.cont.mul ((continuous_of_discreteTopology (f := fun w : Gf ⧸ L => if w = k then (1 : ℝ) else 0)).comp hp)
  by_cases hz : f z = 0
  · simp [hz]
  rw [Finset.sum_eq_single (p z)]
  · simp only [if_true, mul_one]
    congr 1
    obtain ⟨u, hu⟩ : ∃ u ∈ L, y * (ζ z).2 = Quotient.out (p z) * u :=
      ⟨(Quotient.out (p z))⁻¹ * (y * (ζ z).2), QuotientGroup.eq.1 (QuotientGroup.out_eq' (p z)), by simp⟩
    rw [hu.2, hq _ _ hu.1]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hn
    exact absurd (fin.mem_toFinset.2 ⟨z, subset_tsupport _ hz, rfl⟩) hn
theorem int_lev (hB : IsBruhatFunction₂ Λ f) (h : Cen Γ Λ ζ) {L : Subgroup Gf} (hL : IsOpen (L : Set Gf)) {D : Frm G Gf ι}
    (hD : ∀ y, Continuous fun x => D (x, y)) (hl : ∀ x, ∀ u ∈ L, D (x.1, x.2 * u) = D x) (x : G × Gf) :
    Integrable (fun z => f z • D (x * ζ z)) ν := by
  obtain ⟨T, a, fa, h1, h2⟩ := dec_lev (ι := ι) hB h hL x.2
  have e : (fun z => f z • D (x * ζ z)) = fun z => ∑ k ∈ T, fa k z • D (x.1 * (ζ z).1, a k) :=
    funext fun z => h2 (fun y' => D (x.1 * (ζ z).1, y')) (fun y' u hu => hl (_, y') u hu) z
  rw [e]
  refine integrable_finsetSum _ fun k _ => ?_
  exact ((h1 k).1.smul ((hD _).comp (continuous_const.mul h.k1))).integrable_of_hasCompactSupport (h1 k).2.smul_right
theorem averagedForm_mul_central (hΛ : IsFiniteInCompacts Λ) (hB : IsBruhatFunction₂ Λ f) (h : Cen Γ Λ ζ) {c : Frm G Gf ι} (hc : Continuous c)
    (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) (t : 𝔸) (x : G × Gf) : AveragedForm f ζ ν c (x * ζ t) = AveragedForm f ζ ν c x := by
  have := integral_bruhatFunction_mul_right ν hΛ hB (φ := fun z => c (x * ζ z)) (hc.comp (continuous_const.mul h.cont))
    (fun l hl z => by
      show c (x * ζ (l * z)) = c (x * ζ z)
      rw [map_mul, ← mul_assoc, ← h.comm l x, mul_assoc, hi _ (h.lat l hl)]) t
  simp only [AveragedForm]
  rw [← this]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show f z • c (x * ζ t * ζ z) = f z • c (x * ζ (z * t))
  rw [map_mul, mul_assoc, h.comm t]
theorem average_left_invariant {c : Frm G Gf ι} (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) {γ : G × Gf} (hγ : γ ∈ Γ) (x : G × Gf) :
    AveragedForm f ζ ν c (γ * x) = AveragedForm f ζ ν c x := by
  simp only [AveragedForm, mul_assoc, hi γ hγ]
theorem mulVec_average {c : Frm G Gf ι} (M : ComplexExteriorMatrix ι) (x : G × Gf) (hi : Integrable (fun z => f z • c (x * ζ z)) ν) :
    M *ᵥ AveragedForm f ζ ν c x = AveragedForm f ζ ν (fun y => M *ᵥ c y) x := by
  have := (mvL M).integral_comp_comm hi
  simp only [mulVecCLM_apply₂] at this
  rw [AveragedForm, ← this, AveragedForm]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show M *ᵥ (f z • c (x * ζ z)) = _
  rw [mulVec_smul]
theorem smooth_average₂ (hB : IsBruhatFunction₂ Λ f) (h : Cen Γ Λ ζ) {L : Subgroup Gf} (hL : IsOpen (L : Set Gf)) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c)
    (hl : ∀ x, ∀ u ∈ L, c (x.1, x.2 * u) = c x) : IsSmoothForm₂ S (AveragedForm f ζ ν c) := fun y => by
  obtain ⟨T, a, fa, h1, h2⟩ := dec_lev (ι := ι) hB h hL y
  have e : (fun x => AveragedForm f ζ ν c (x, y)) = fun x => ∑ k ∈ T, ∫ z, (fa k z • ContinuousLinearMap.id ℝ (Finset ι → ℂ))
      ((fun w => c (w, a k)) ((ζ z).1 * x * 1)) ∂ν := funext fun x => by
    have e2 : (fun z => f z • c ((x, y) * ζ z)) = fun z => ∑ k ∈ T, fa k z • c (x * (ζ z).1, a k) :=
      funext fun z => h2 (fun y' => c (x * (ζ z).1, y')) (fun y' u hu => hl (_, y') u hu) z
    rw [AveragedForm, e2, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => integral_congr_ae (.of_forall fun z => ?_)
      show fa k z • c (x * (ζ z).1, a k) = fa k z • c ((ζ z).1 * x * 1, a k)
      rw [mul_one, h.c1]
    · exact fun k _ => ((h1 k).1.smul (((hc _).cont).comp (continuous_const.mul h.k1))).integrable_of_hasCompactSupport (h1 k).2.smul_right
  rw [e]
  refine IsLocallySmoothRestriction.sum _ fun k => (hc (a k)).par ν ?_ ?_ h.k1 continuous_const
  · exact (h1 k).1.smul continuous_const
  · exact (h1 k).2.smul_right
def AverageSummand₂ (c : Frm G Gf ι) (ν : Measure 𝔸) (ζ : 𝔸 →* G × Gf) (fa : 𝔸 → ℝ) (a : Gf) (y : G) : Finset ι → ℂ :=
  ∫ z, (fa z • ContinuousLinearMap.id ℝ (Finset ι → ℂ)) ((fun w => c (w, a)) ((ζ z).1 * y * 1)) ∂ν
theorem smooth_Fk (h : Cen Γ Λ ζ) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) {fa : 𝔸 → ℝ} (h1 : Continuous fa) (h2 : HasCompactSupport fa) (a : Gf) :
    IsLocallySmoothRestriction S.toLG (AverageSummand₂ c ν ζ fa a) :=
  (hc a).par ν (h1.smul continuous_const) h2.smul_right h.k1 continuous_const
theorem rightDeriv_central_translate (h : Cen Γ Λ ζ) (c : Frm G Gf ι) (Z : S.g) (z : 𝔸) (a : Gf) (x : G) :
    UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun y => (fun w => c (w, a)) ((ζ z).1 * y * 1)) x = dRight S Z c (x * (ζ z).1, a) := by
  unfold UnitaryBaseChange.rightLieDerivative₂ dRight
  have : (fun t => c ((ζ z).1 * (x * S.ex Z t) * 1, a)) = fun t => c (x * (ζ z).1 * S.ex Z t, a) := funext fun t => by
    rw [mul_one, ← mul_assoc, h.c1]
  exact congrArg (fun F : ℝ → Finset ι → ℂ => deriv F 0) this
theorem rightDeriv_Fk_eq_integral (h : Cen Γ Λ ζ) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) {fa : 𝔸 → ℝ} (h1 : Continuous fa) (h2 : HasCompactSupport fa) (a : Gf)
    (Z : S.g) (x : G) : UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (AverageSummand₂ c ν ζ fa a) x = ∫ z, fa z • dRight S Z c (x * (ζ z).1, a) ∂ν := by
  have := IsLocallySmoothRestriction.par_R ν (hc a) (h1.smul continuous_const : Continuous fun z => fa z • ContinuousLinearMap.id ℝ (Finset ι → ℂ)) h2.smul_right
    h.k1 (continuous_const (y := (1 : G))) Z x
  refine this.trans (integral_congr_ae (.of_forall fun z => ?_))
  show (fa z • ContinuousLinearMap.id ℝ (Finset ι → ℂ)) _ = _
  rw [rightDeriv_central_translate h]
  rfl
theorem averagedForm_eq_sum_averageSummand (h : Cen Γ Λ ζ) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) {T : Finset (Gf ⧸ L)} {a : Gf ⧸ L → Gf} {fa : Gf ⧸ L → 𝔸 → ℝ}
    (h1 : ∀ k, Continuous (fa k) ∧ HasCompactSupport (fa k)) {y : Gf}
    (h2 : ∀ (x : G) z, f z • c ((x, y) * ζ z) = ∑ k ∈ T, fa k z • c (x * (ζ z).1, a k)) (x : G) :
    AveragedForm f ζ ν c (x, y) = ∑ k ∈ T, AverageSummand₂ c ν ζ (fa k) (a k) x := by
  have e2 : (fun z => f z • c ((x, y) * ζ z)) = fun z => ∑ k ∈ T, fa k z • c (x * (ζ z).1, a k) := funext (h2 x)
  rw [AveragedForm, e2, integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => integral_congr_ae (.of_forall fun z => ?_)
    show fa k z • c (x * (ζ z).1, a k) = fa k z • c ((ζ z).1 * x * 1, a k)
    rw [mul_one, h.c1]
  · exact fun k _ => ((h1 k).1.smul (((hc _).cont).comp (continuous_const.mul h.k1))).integrable_of_hasCompactSupport (h1 k).2.smul_right
theorem dRight_average (hB : IsBruhatFunction₂ Λ f) (h : Cen Γ Λ ζ) {L : Subgroup Gf} (hL : IsOpen (L : Set Gf)) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c)
    (hl : ∀ x, ∀ u ∈ L, c (x.1, x.2 * u) = c x) (Z : S.g) (x : G × Gf) :
    dRight S Z (AveragedForm f ζ ν c) x = AveragedForm f ζ ν (dRight S Z c) x := by
  obtain ⟨T, a, fa, h1, h2⟩ := dec_lev (ι := ι) hB h hL x.2
  have e : ∀ y, AveragedForm f ζ ν c (y, x.2) = ∑ k ∈ T, AverageSummand₂ c ν ζ (fa k) (a k) y := averagedForm_eq_sum_averageSummand ν h hc h1
    fun y z => h2 (fun y' => c (y * (ζ z).1, y')) (fun y' u hu => hl (_, y') u hu) z
  have d1 : dRight S Z (AveragedForm f ζ ν c) x = ∑ k ∈ T, UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (AverageSummand₂ c ν ζ (fa k) (a k)) x.1 := by
    have hd : HasDerivAt (fun t => ∑ k ∈ T, AverageSummand₂ c ν ζ (fa k) (a k) (x.1 * S.ex Z t)) (∑ k ∈ T, UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (AverageSummand₂ c ν ζ (fa k) (a k)) x.1) 0 :=
      HasDerivAt.fun_sum fun k _ => (smooth_Fk ν h hc (h1 k).1 (h1 k).2 (a k)).hR Z x.1
    unfold dRight
    simp only [e]
    exact hd.deriv
  have e4 : (fun z => f z • dRight S Z c (x * ζ z)) = fun z => ∑ k ∈ T, fa k z • dRight S Z c (x.1 * (ζ z).1, a k) :=
    funext fun z => h2 (fun y' => dRight S Z c (x.1 * (ζ z).1, y')) (fun y' u hu => by
      unfold dRight
      exact congrArg (fun F : ℝ → Finset ι → ℂ => deriv F 0) (funext fun t => hl (_, y') u hu)) z
  rw [d1, AveragedForm, e4, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => rightDeriv_Fk_eq_integral ν h hc (h1 k).1 (h1 k).2 (a k) Z x.1
  · intro k _
    exact ((h1 k).1.smul ((((hc _).smooth_rightLieDerivative Z).cont).comp (continuous_const.mul h.k1))).integrable_of_hasCompactSupport (h1 k).2.smul_right
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open scoped Matrix Topology ComplexConjugate Pointwise
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
open FirstOrderOperators
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Fintype ι] [LinearOrder ι]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {𝔸 : Type} [CommGroup 𝔸] [TopologicalSpace 𝔸] [IsTopologicalGroup 𝔸] [LocallyCompactSpace 𝔸] [T2Space 𝔸]
  [MeasurableSpace 𝔸] [BorelSpace 𝔸] [SecondCountableTopology 𝔸] (ν : Measure 𝔸) [ν.IsHaarMeasure]
  {Λ : Subgroup 𝔸} {f : 𝔸 → ℝ} {ζ : 𝔸 →* G × Gf} {Γ : Subgroup (G × Gf)}
theorem averagedForm_compactSupport (hB : IsBruhatFunction₂ Λ f) (h : Cen Γ Λ ζ) {c : Frm G Gf ι} (hc : HasCompactSupportMod Γ c) : HasCompactSupportMod Γ (AveragedForm f ζ ν c) := by
  obtain ⟨Q, hQ, hs⟩ := hc
  refine ⟨Q * (ζ '' tsupport f)⁻¹, hQ.mul (hB.cpt.isCompact.image h.cont).inv, fun x hx => ?_⟩
  have : ∃ z, f z • c (x * ζ z) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hx (by simp [AveragedForm, hn])
  obtain ⟨z, hz⟩ := this
  have hf : f z ≠ 0 := left_ne_zero_of_smul hz
  have hc : c (x * ζ z) ≠ 0 := right_ne_zero_of_smul hz
  obtain ⟨γ, hγ, q, hq, e⟩ := hs _ hc
  refine ⟨γ, hγ, q * (ζ z)⁻¹, ⟨q, hq, (ζ z)⁻¹, Set.inv_mem_inv.2 ⟨z, subset_tsupport _ hf, rfl⟩, rfl⟩, ?_⟩
  rw [← mul_assoc, ← e]
  simp
def pr2 (u v : Finset ι → ℂ) : ℂ := ∑ P, u P * conj (v P)
theorem conj_hermitianPairing (u v : Finset ι → ℂ) : conj (pr2 u v) = pr2 v u := by
  simp [pr2, mul_comm]
def prL (v : Finset ι → ℂ) : (Finset ι → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun u => pr2 u v
    map_add' := fun a b => by simp [pr2, add_mul, Finset.sum_add_distrib]
    map_smul' := fun s a => by simp [pr2, Finset.mul_sum, mul_assoc] }
theorem hermitianPairingLinear_apply (u v : Finset ι → ℂ) : prL v u = pr2 u v := rfl
theorem continuous_hermitianPairing : Continuous fun p : (Finset ι → ℂ) × (Finset ι → ℂ) => pr2 p.1 p.2 := by
  unfold pr2
  fun_prop
theorem fd_shift {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [TopologicalSpace H] (Γ₀ : Subgroup H) [Countable Γ₀]
    {μ : Measure H} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H} (hD : IsFundamentalDomain Γ₀ D μ) {φ : H → ℂ}
    (hφ : ∀ γ ∈ Γ₀, ∀ x, φ (γ * x) = φ x) (a : H) : ∫ x in D, φ (x * a) ∂μ = ∫ x in D, φ x ∂μ := by
  have h1 : IsFundamentalDomain Γ₀ (MulOpposite.op a • D) μ := hD.smul_of_comm _
  have h2 := h1.setIntegral_eq hD (f := φ) fun g x => hφ _ g.2 x
  rw [← h2]
  have h3 := (measurePreserving_mul_right μ a).setIntegral_preimage_emb (measurableEmbedding_mulRight a) φ (MulOpposite.op a • D)
  rw [← h3]
  have e : (fun x => x * a) ⁻¹' (MulOpposite.op a • D) = D := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [e]
section adj
variable (g : Glob G Gf)
def AdjointKernel₃ (ζ : 𝔸 →* G × Gf) (c c' : Frm G Gf ι) (z : 𝔸) : ℂ := ∫ x in g.D, pr2 (c (g.e x * ζ z)) (c' (g.e x)) ∂g.μ
theorem formInnerProduct_eq_integral₂ (c c' : Frm G Gf ι) : formInnerProduct₂ g c c' = ∫ x in g.D, pr2 (c (g.e x)) (c' (g.e x)) ∂g.μ := rfl
theorem bd2 (hB : IsBruhatFunction₂ Λ f) (h : Cen (latticeImage g) Λ ζ) {c c' : Frm G Gf ι} (hc : Continuous c) (hc' : Continuous c')
    (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (hi' : ∀ γ ∈ latticeImage g, ∀ x, c' (γ * x) = c' x)
    (hcp : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') : ∃ M, ∀ x z, ‖(f z : ℂ) * pr2 (c (g.e x * ζ z)) (c' (g.e x))‖ ≤ M := by
  have hW := hB.cpt.isCompact
  obtain ⟨Q, hQ, hs⟩ : ∃ Q : Set (G × Gf), IsCompact Q ∧ ∀ x z, z ∈ tsupport f → pr2 (c (g.e x * ζ z)) (c' (g.e x)) ≠ 0 →
      ∃ γ ∈ latticeImage g, ∃ q ∈ Q, g.e x = γ * q := by
    rcases hcp with ⟨Q, hQ, hs⟩ | ⟨Q, hQ, hs⟩
    · refine ⟨Q * (ζ '' tsupport f)⁻¹, hQ.mul (hW.image h.cont).inv, fun x z hz hp => ?_⟩
      have h0 : c (g.e x * ζ z) ≠ 0 := fun e => hp (by simp [pr2, e])
      obtain ⟨γ, hγ, q, hq, e⟩ := hs _ h0
      refine ⟨γ, hγ, q * (ζ z)⁻¹, ⟨q, hq, (ζ z)⁻¹, Set.inv_mem_inv.2 ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
      rw [← mul_assoc, ← e]
      simp
    · refine ⟨Q, hQ, fun x z hz hp => hs _ fun e => hp (by simp [pr2, e])⟩
  obtain ⟨M, hM⟩ := (hQ.prod hW).exists_bound_of_continuousOn (f := fun p : (G × Gf) × 𝔸 =>
    (f p.2 : ℂ) * pr2 (c (p.1 * ζ p.2)) (c' p.1)) (Continuous.continuousOn (by
      have a1 : Continuous fun p : (G × Gf) × 𝔸 => (c (p.1 * ζ p.2), c' p.1) :=
        (hc.comp (continuous_fst.mul (h.cont.comp continuous_snd))).prodMk (hc'.comp continuous_fst)
      exact (Complex.continuous_ofReal.comp (hB.cont.comp continuous_snd)).mul (continuous_hermitianPairing.comp a1)))
  refine ⟨max M 0, fun x z => ?_⟩
  by_cases hz : f z = 0
  · simp [hz]
  by_cases hp : pr2 (c (g.e x * ζ z)) (c' (g.e x)) = 0
  · simp [hp]
  obtain ⟨γ, hγ, q, hq, e⟩ := hs x z (subset_tsupport _ hz) hp
  have := hM (q, z) ⟨hq, subset_tsupport _ hz⟩
  simp only at this
  rw [e, mul_assoc, hi _ hγ, hi' _ hγ]
  exact this.trans (le_max_left _ _)
theorem int2 (hB : IsBruhatFunction₂ Λ f) (h : Cen (latticeImage g) Λ ζ) {c c' : Frm G Gf ι} (hc : Continuous c) (hc' : Continuous c')
    (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (hi' : ∀ γ ∈ latticeImage g, ∀ x, c' (γ * x) = c' x)
    (hcp : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') :
    Integrable (Function.uncurry fun x z => (f z : ℂ) * pr2 (c (g.e x * ζ z)) (c' (g.e x))) ((g.μ.restrict g.D).prod ν) := by
  obtain ⟨M, hM⟩ := bd2 g hB h hc hc' hi hi' hcp
  have hW := hB.cpt.isCompact
  have cΦ : Continuous (Function.uncurry fun (x : g.H) z => (f z : ℂ) * pr2 (c (g.e x * ζ z)) (c' (g.e x))) := by
    have e1 : Continuous fun p : g.H × 𝔸 => g.e p.1 := g.e.continuous.comp continuous_fst
    have a1 : Continuous fun p : g.H × 𝔸 => (c (g.e p.1 * ζ p.2), c' (g.e p.1)) :=
      (hc.comp (e1.mul (h.cont.comp continuous_snd))).prodMk (hc'.comp e1)
    exact (Complex.continuous_ofReal.comp (hB.cont.comp continuous_snd)).mul (continuous_hermitianPairing.comp a1)
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.univ ×ˢ tsupport f) ?_).1 ?_
  · rintro ⟨x, z⟩ hp
    refine ⟨trivial, subset_tsupport _ fun e => hp ?_⟩
    simp [Function.uncurry, e]
  · refine Measure.integrableOn_of_bounded (M := M) ?_ cΦ.aestronglyMeasurable (.of_forall fun p => hM p.1 p.2)
    rw [Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top g.vol.ne hW.measure_lt_top.ne
theorem adj1 (hB : IsBruhatFunction₂ Λ f) (h : Cen (latticeImage g) Λ ζ) {c c' : Frm G Gf ι} (hc : Continuous c) (hc' : Continuous c')
    (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (hi' : ∀ γ ∈ latticeImage g, ∀ x, c' (γ * x) = c' x)
    (hcp : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') : formInnerProduct₂ g (AveragedForm f ζ ν c) c' = ∫ z, (f z : ℂ) * AdjointKernel₃ g ζ c c' z ∂ν := by
  rw [formInnerProduct_eq_integral₂]
  have e : ∀ x, pr2 (AveragedForm f ζ ν c (g.e x)) (c' (g.e x)) = ∫ z, (f z : ℂ) * pr2 (c (g.e x * ζ z)) (c' (g.e x)) ∂ν := fun x => by
    have hint : Integrable (fun z => f z • c (g.e x * ζ z)) ν :=
      (hB.cont.smul (hc.comp (continuous_const.mul h.cont))).integrable_of_hasCompactSupport hB.cpt.smul_right
    have := (prL (c' (g.e x))).integral_comp_comm hint
    rw [AveragedForm, ← hermitianPairingLinear_apply, ← this]
    refine integral_congr_ae (.of_forall fun z => ?_)
    show prL _ (f z • _) = _
    rw [map_smul, hermitianPairingLinear_apply, Complex.real_smul]
  simp only [e]
  rw [integral_integral_swap (int2 ν g hB h hc hc' hi hi' hcp)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact integral_const_mul _ _
theorem averagedForm_selfAdjoint (hΛ : IsFiniteInCompacts Λ) (hB : IsBruhatFunction₂ Λ f) (h : Cen (latticeImage g) Λ ζ) [ν.IsInvInvariant] {c c' : Frm G Gf ι} (hc : Continuous c)
    (hc' : Continuous c') (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (hi' : ∀ γ ∈ latticeImage g, ∀ x, c' (γ * x) = c' x)
    (hcp : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') : formInnerProduct₂ g (AveragedForm f ζ ν c) c' = formInnerProduct₂ g c (AveragedForm f ζ ν c') := by
  have hB' := hB.inv
  have k1 : ∀ z, AdjointKernel₃ g ζ c c' z = conj (AdjointKernel₃ g ζ c' c z⁻¹) := fun z => by
    let φ : g.H → ℂ := fun x => pr2 (c (g.e x)) (c' (g.e x * ζ z⁻¹))
    have hφ : ∀ γ ∈ g.Γ, ∀ x, φ (γ * x) = φ x := fun γ hγ x => by
      have hm : g.e γ ∈ latticeImage g := ⟨γ, hγ, rfl⟩
      show pr2 (c (g.e (γ * x))) (c' (g.e (γ * x) * ζ z⁻¹)) = _
      rw [map_mul, mul_assoc, hi _ hm, hi' _ hm]
    have s := fd_shift g.Γ g.hD hφ (g.e.symm (ζ z))
    have e1 : AdjointKernel₃ g ζ c c' z = ∫ x in g.D, φ (x * g.e.symm (ζ z)) ∂g.μ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      show _ = pr2 (c (g.e (x * g.e.symm (ζ z)))) (c' (g.e (x * g.e.symm (ζ z)) * ζ z⁻¹))
      simp [map_mul]
    rw [e1, s, AdjointKernel₃, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (conj_hermitianPairing _ _).symm
  have e1 := adj1 ν g hB h hc hc' hi hi' hcp
  have e2 := adj1 ν g hB' h hc' hc hi' hi hcp.symm
  have e3 : AveragedForm (fun z => f z⁻¹) ζ ν c' = AveragedForm f ζ ν c' := funext fun x =>
    integral_bruhatFunction_indep ν hΛ hB' hB (φ := fun z => c' (x * ζ z)) (hc'.comp (continuous_const.mul h.cont)) fun l hl z => by
      show c' (x * ζ (l * z)) = c' (x * ζ z)
      rw [map_mul, ← mul_assoc, ← h.comm l x, mul_assoc, hi' _ (h.lat l hl)]
  rw [e3] at e2
  have e4 : formInnerProduct₂ g c (AveragedForm f ζ ν c') = conj (formInnerProduct₂ g (AveragedForm f ζ ν c') c) := by
    simp only [formInnerProduct_eq_integral₂]
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (conj_hermitianPairing _ _).symm
  rw [e1, e4, e2, ← integral_conj, ← integral_inv_eq_self (fun z => (f z : ℂ) * AdjointKernel₃ g ζ c c' z) ν]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  rw [k1 z⁻¹, inv_inv]
end adj
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open scoped Matrix Topology ComplexConjugate Pointwise
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
open FirstOrderOperators WedgeContractionCliffordRelations BasicFormProjection BasicFormExactness
variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : ℕ} {z : Fin r → ι → ℝ}
theorem eps_H (i : ι) : (eps ℂ i)ᴴ = (eps ℂ i)ᵀ := Matrix.ext fun P Q => by
  simp only [conjTranspose_apply, transpose_apply, eps, of_apply]; split_ifs <;> simp
theorem conjTranspose_wedge_eq_contraction (v : ι → ℝ) : (wd v)ᴴ = contr v := by
  simp [wd, contr, conjTranspose_sum, conjTranspose_smul, eps_H]
theorem P_T (j : Fin r) : (P z j)ᵀ = P z j := by
  have a := contr_wd (z j)
  have b : (contr (z j))ᵀ = wd (z j) := by rw [a, transpose_transpose]
  rw [P, transpose_mul, b, ← a]
theorem P_H (j : Fin r) : (P z j)ᴴ = P z j := by
  have b : (contr (z j))ᴴ = wd (z j) := by rw [← conjTranspose_wedge_eq_contraction, conjTranspose_conjTranspose]
  rw [P, conjTranspose_mul, b, conjTranspose_wedge_eq_contraction]
variable (o : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0)
include o
theorem transpose_list_prod_P (l : List (Fin r)) : ((l.map (P z)).prod)ᵀ = (l.map (P z)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, transpose_mul, ih, P_T]
    exact (commute_list_prod_P (fun b => P_P o b a) l).eq
theorem conjTranspose_list_prod_projection (l : List (Fin r)) : ((l.map (P z)).prod)ᴴ = (l.map (P z)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, conjTranspose_mul, ih, P_H]
    exact (commute_list_prod_P (fun b => P_P o b a) l).eq
theorem proj_T : (proj z)ᵀ = proj z := transpose_list_prod_P o _
theorem proj_H : (proj z)ᴴ = proj z := conjTranspose_list_prod_projection o _
theorem hermitianPairing_proj_mulVec (u v : Finset ι → ℂ) : pr2 (proj z *ᵥ u) v = pr2 u (proj z *ᵥ v) := by
  have e1 : ∀ a b : Finset ι → ℂ, pr2 a b = a ⬝ᵥ star b := fun a b => rfl
  rw [e1, e1, star_mulVec, proj_H o, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
theorem keyT (i : ι) : (eps ℂ i)ᵀ * proj z = proj z * (eps ℂ i)ᵀ - ∑ j, z j i • (proj z * contr (z j)) := by
  have := congrArg transpose (key o i)
  simp only [transpose_mul, transpose_sub, transpose_sum, transpose_smul, proj_T o, ← contr_wd] at this
  exact this
theorem comm_d (D : ι → ComplexExteriorCoeffs ι) (h0 : ∀ j, ∑ l, z j l • D l = 0) :
    ∑ i, eps ℂ i *ᵥ (proj z *ᵥ D i) = proj z *ᵥ ∑ i, eps ℂ i *ᵥ D i := by
  rw [← alg o D]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j, ∑ l, z j l • (proj z *ᵥ D l) = 0 := fun j => by
    simp only [← mulVec_smul]
    rw [← mv_sum, h0, mulVec_zero]
  simp [this]
theorem comm_c (D : ι → ComplexExteriorCoeffs ι) (h0 : ∀ j, ∑ l, z j l • D l = 0) :
    ∑ i, (eps ℂ i)ᵀ *ᵥ (proj z *ᵥ D i) = proj z *ᵥ ∑ i, (eps ℂ i)ᵀ *ᵥ D i := by
  have h2 : ∑ i, ∑ j, z j i • ((proj z * contr (z j)) *ᵥ D i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [← mulVec_smul]
    rw [← mv_sum, h0, mulVec_zero]
  simp only [mulVec_mulVec, keyT o, sub_mulVec, sum_mv, smul_mulVec, Finset.sum_sub_distrib, h2, sub_zero]
  rw [mv_sum]
  simp only [mulVec_mulVec]
omit o in
theorem proj_phiModuleDegree {k : ℕ} {v : ComplexExteriorCoeffs ι} (h : ∀ P : Finset ι, P.card ≠ k → v P = 0) {P : Finset ι} (hP : P.card ≠ k) : (proj z *ᵥ v) P = 0 := by
  have c : Commute (proj z) (prj k) := proj_comm fun j => P_prj j k
  rw [← prj_fix h, mulVec_mulVec, c.eq, ← mulVec_mulVec]
  exact prj_zero _ hP
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open scoped Matrix Topology ComplexConjugate Pointwise
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
open FirstOrderOperators WedgeContractionCliffordRelations BasicFormProjection BasicFormExactness
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {𝔸 : Type} [CommGroup 𝔸] [TopologicalSpace 𝔸] [IsTopologicalGroup 𝔸] [LocallyCompactSpace 𝔸] [T2Space 𝔸]
  [MeasurableSpace 𝔸] [BorelSpace 𝔸] [SecondCountableTopology 𝔸] {ν : Measure 𝔸} [ν.IsHaarMeasure]
  {Λ : Subgroup 𝔸} {f : 𝔸 → ℝ} {ζ : 𝔸 →* G × Gf} {Γ : Subgroup (G × Gf)} {r : ℕ} {z : CentralDirections S r} {Lc Lz : ArithmeticGroupCohomology.Level ℂ Gf}
structure Dat (z : CentralDirections S r) (Γ : Subgroup (G × Gf)) (Lc Lz : ArithmeticGroupCohomology.Level ℂ Gf) (ν : Measure 𝔸) (Λ : Subgroup 𝔸) (f : 𝔸 → ℝ)
    (ζ : 𝔸 →* G × Gf) : Prop where
  hΛ : IsFiniteInCompacts Λ
  hB : IsBruhatFunction₂ Λ f
  cen : Cen Γ Λ ζ
  one : ∫ t, f t ∂ν = 1
  opn : IsOpen (Lc.K : Set Gf)
  cc : ∀ u, Lc.χ u = 1
  cz : ∀ u, Lz.χ u = 1
  dir : ∀ j t, ∃ τ, ζ τ = (S.ex (z.Z j) t, 1)
  lvl : ∀ u ∈ Lz.K, ∃ τ, ∃ k ∈ Lc.K, (ζ τ).1 = 1 ∧ u = (ζ τ).2 * k
  ctr : ∀ τ, ∃ s ∈ z.CentralFlowSubgroup, ∃ k ∈ S.K, (ζ τ).1 = s * k ∧ S.adp k = 1 ∧ (ζ τ).2 ∈ Lz.K
def CentralProjectionForm (z : CentralDirections S r) (f : 𝔸 → ℝ) (ζ : 𝔸 →* G × Gf) (ν : Measure 𝔸) (c : Frm G Gf ι) : Frm G Gf ι :=
  fun x => proj z.z *ᵥ AveragedForm f ζ ν c x
theorem averagedForm_right_invariant (h : Cen Γ Λ ζ) {c : Frm G Gf ι} {u : Gf} (hl : ∀ x, c (x.1, x.2 * u) = c x) (x : G × Gf) :
    AveragedForm f ζ ν c (x.1, x.2 * u) = AveragedForm f ζ ν c x := by
  simp only [AveragedForm]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have e : (x.1, x.2 * u) * ζ t = ((x * ζ t).1, (x * ζ t).2 * u) :=
    Prod.ext rfl (by
      show x.2 * u * (ζ t).2 = x.2 * (ζ t).2 * u
      rw [mul_assoc, ← h.c2, mul_assoc])
  show f t • c ((x.1, x.2 * u) * ζ t) = f t • c (x * ζ t)
  rw [e, hl]
theorem average_equivariant_K (h : Cen Γ Λ ζ) {c : Frm G Gf ι} {k : G} {M : ComplexExteriorMatrix ι} (hk : ∀ x : G × Gf, M *ᵥ c (x.1 * k, x.2) = c x) (x : G × Gf)
    (hi : Integrable (fun t => f t • c ((x.1 * k, x.2) * ζ t)) ν) : M *ᵥ AveragedForm f ζ ν c (x.1 * k, x.2) = AveragedForm f ζ ν c x := by
  rw [mulVec_average ν M _ hi]
  simp only [AveragedForm]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have e : (x.1 * k, x.2) * ζ t = ((x * ζ t).1 * k, (x * ζ t).2) :=
    Prod.ext (by
      show x.1 * k * (ζ t).1 = x.1 * (ζ t).1 * k
      rw [mul_assoc, ← h.c1, mul_assoc]) rfl
  show f t • (M *ᵥ c ((x.1 * k, x.2) * ζ t)) = f t • c (x * ζ t)
  rw [e, hk]
theorem average_sum_mulVec {D : ι → Frm G Gf ι} (M : ι → ComplexExteriorMatrix ι) (x : G × Gf) (hi : ∀ i, Integrable (fun t => f t • D i (x * ζ t)) ν) :
    AveragedForm f ζ ν (fun y => ∑ i, M i *ᵥ D i y) x = ∑ i, M i *ᵥ AveragedForm f ζ ν (D i) x := by
  simp only [fun i => mulVec_average (f := f) (ζ := ζ) ν (M i) x (hi i)]
  simp only [AveragedForm]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Finset.smul_sum]
  · intro i _
    refine ((mvL (M i)).integrable_comp (hi i)).congr (.of_forall fun t => ?_)
    show M i *ᵥ (f t • _) = _
    rw [mulVec_smul]
section
variable (D : Dat z Γ Lc Lz ν Λ f ζ)
include D
theorem Dat.lev {c : Frm G Gf ι} (hc : Form S Γ Lc c) (x : G × Gf) {u : Gf} (hu : u ∈ Lc.K) : c (x.1, x.2 * u) = c x := by
  have := hc.1.lev ⟨u, hu⟩ x
  rwa [D.cc, Units.val_one, one_smul] at this
theorem Dat.int {c : Frm G Gf ι} (hc : Form S Γ Lc c) (x : G × Gf) : Integrable (fun t => f t • c (x * ζ t)) ν :=
  int_lev ν D.hB D.cen D.opn (fun y => (hc.2 y).cont) (fun x u hu => D.lev hc x hu) x
theorem Dat.integrable_smul_dRight_central {c : Frm G Gf ι} (hc : Form S Γ Lc c) (Z : S.g) (x : G × Gf) :
    Integrable (fun t => f t • dRight S Z c (x * ζ t)) ν :=
  int_lev ν D.hB D.cen D.opn (fun y => ((hc.2 y).smooth_rightLieDerivative Z).cont) (fun x u hu => by
    unfold dRight
    exact congrArg (fun F : ℝ → Finset ι → ℂ => deriv F 0) (funext fun t => D.lev hc (_, x.2) hu)) x
theorem Dat.sm {c : Frm G Gf ι} (hc : Form S Γ Lc c) : IsSmoothForm₂ S (AveragedForm f ζ ν c) :=
  smooth_average₂ ν D.hB D.cen D.opn hc.2 fun x u hu => D.lev hc x hu
theorem Dat.shift {c : Frm G Gf ι} (hc : Form S Γ Lc c) (hcc : Continuous c) (t : 𝔸) (x : G × Gf) :
    AveragedForm f ζ ν c (x * ζ t) = AveragedForm f ζ ν c x := averagedForm_mul_central ν D.hΛ D.hB D.cen hcc hc.1.inv t x
theorem form_basicProjection {c : Frm G Gf ι} (hc : Form S Γ Lc c) (hcc : Continuous c) : Form S Γ Lz (CentralProjectionForm z f ζ ν c) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · have ha := S.adjointP_orthogonal k hk
    have hz : ∀ j, S.adp k *ᵥ z.z j = z.z j := fun j =>
      adp_mulVec_eq_self_of_commute S hk (z.z j) (by rw [← z.hZ j]; exact comm_lie S (z.Z j) fun t => (z.comm j t k).symm)
    have cm := proj_Lam (S.adp k) ha hz
    show complexify₂ (Lam (S.adp k)) *ᵥ (proj z.z *ᵥ _) = proj z.z *ᵥ _
    rw [mulVec_mulVec, ← cm.eq, ← mulVec_mulVec, average_equivariant_K D.cen (hc.1.eqK k hk) x (D.int hc _)]
  · show proj z.z *ᵥ _ = proj z.z *ᵥ _
    rw [average_left_invariant ν hc.1.inv hγ]
  · rw [D.cz, Units.val_one, one_smul]
    obtain ⟨τ, k, hk, h1, e⟩ := D.lvl u.1 u.2
    show proj z.z *ᵥ _ = proj z.z *ᵥ _
    congr 1
    rw [e, ← mul_assoc]
    have a1 := averagedForm_right_invariant (f := f) (ν := ν) D.cen (c := c) (u := k) (fun x => D.lev hc x hk) (x.1, x.2 * (ζ τ).2)
    have e2 : ((x.1, x.2 * (ζ τ).2) : G × Gf) = x * ζ τ := Prod.ext (by show x.1 = x.1 * (ζ τ).1; rw [h1, mul_one]) rfl
    simp only at a1
    rw [a1, e2, D.shift hc hcc]
  · exact (D.sm hc y).comp (mvL (proj z.z)).contDiff
theorem basicProjection_isBasic {c : Frm G Gf ι} (hc : Form S Γ Lc c) (hcc : Continuous c) : z.Bas (CentralProjectionForm z f ζ ν c) := fun j x => by
  refine ⟨?_, fun t => ?_⟩
  · show contr (z.z j) *ᵥ (proj z.z *ᵥ _) = 0
    rw [mulVec_mulVec, contr_proj z.orth j, zero_mulVec]
  · obtain ⟨τ, hτ⟩ := D.dir j t
    have e : ((x.1 * S.ex (z.Z j) t, x.2) : G × Gf) = x * ζ τ := by rw [hτ]; exact Prod.ext rfl (mul_one _).symm
    show proj z.z *ᵥ _ = proj z.z *ᵥ _
    rw [e, D.shift hc hcc]
theorem sum_dRight_averagedForm_eq_zero {c : Frm G Gf ι} (hc : Form S Γ Lc c) (hcc : Continuous c) (j : Fin r) (x : G × Gf) :
    ∑ l, z.z j l • dRight S (S.Y l) (AveragedForm f ζ ν c) x = 0 := by
  have e := BasicFormProjection.dR_eq_sum_smul_basis (D.sm hc x.2) (z.Z j) (z.z j) (z.hZ j) x.1
  have h0 : UnitaryBaseChange.rightLieDerivative₂ S.toLG (z.Z j) (fun y => AveragedForm f ζ ν c (y, x.2)) x.1 = 0 := by
    unfold UnitaryBaseChange.rightLieDerivative₂
    have : (fun t => AveragedForm f ζ ν c (x.1 * S.ex (z.Z j) t, x.2)) = fun _ => AveragedForm f ζ ν c x := funext fun t => by
      obtain ⟨τ, hτ⟩ := D.dir j t
      have e : ((x.1 * S.ex (z.Z j) t, x.2) : G × Gf) = x * ζ τ := by rw [hτ]; exact Prod.ext rfl (mul_one _).symm
      rw [e, D.shift hc hcc]
    exact (congrArg (fun F : ℝ → Finset ι → ℂ => deriv F 0) this).trans (deriv_const _ _)
  exact e.symm.trans h0
theorem dExt_basicProjection {c : Frm G Gf ι} (hc : Form S Γ Lc c) (hcc : Continuous c) : dExt S (CentralProjectionForm z f ζ ν c) = CentralProjectionForm z f ζ ν (dExt S c) := by
  funext x
  have s1 : ∀ i, dRight S (S.Y i) (CentralProjectionForm z f ζ ν c) x = proj z.z *ᵥ dRight S (S.Y i) (AveragedForm f ζ ν c) x := fun i =>
    BasicFormProjection.rightDeriv_mulVec (D.sm hc x.2) _ _ x.1
  have a1 : AveragedForm f ζ ν (dExt S c) x = ∑ i, eps ℂ i *ᵥ dRight S (S.Y i) (AveragedForm f ζ ν c) x := by
    have := average_sum_mulVec (f := f) (ζ := ζ) (ν := ν) (D := fun i => dRight S (S.Y i) c) (fun i => eps ℂ i) x (fun i => D.integrable_smul_dRight_central hc _ x)
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← funext_iff.1 (funext fun y => dRight_average ν D.hB D.cen D.opn hc.2 (fun x u hu => D.lev hc x hu) (S.Y i) y) x]
  show ∑ i, eps ℂ i *ᵥ dRight S (S.Y i) (CentralProjectionForm z f ζ ν c) x = proj z.z *ᵥ AveragedForm f ζ ν (dExt S c) x
  simp only [s1]
  rw [a1]
  exact comm_d z.orth _ fun j => sum_dRight_averagedForm_eq_zero D hc hcc j x
theorem dCod_basicProjection {c : Frm G Gf ι} (hc : Form S Γ Lc c) (hcc : Continuous c) : dCod S (CentralProjectionForm z f ζ ν c) = CentralProjectionForm z f ζ ν (dCod S c) := by
  funext x
  have s1 : ∀ i, dRight S (S.Y i) (CentralProjectionForm z f ζ ν c) x = proj z.z *ᵥ dRight S (S.Y i) (AveragedForm f ζ ν c) x := fun i =>
    BasicFormProjection.rightDeriv_mulVec (D.sm hc x.2) _ _ x.1
  have a1 : AveragedForm f ζ ν (dCod S c) x = -∑ i, (eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) (AveragedForm f ζ ν c) x := by
    have := average_sum_mulVec (f := f) (ζ := ζ) (ν := ν) (D := fun i => dRight S (S.Y i) c) (fun i => (eps ℂ i)ᵀ) x (fun i => D.integrable_smul_dRight_central hc _ x)
    have e : AveragedForm f ζ ν (dCod S c) x = -AveragedForm f ζ ν (fun y => ∑ i, (eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c y) x := by
      simp only [AveragedForm]
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun t => ?_)
      show f t • (-_) = -(f t • _)
      rw [smul_neg]
    rw [e, this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← funext_iff.1 (funext fun y => dRight_average ν D.hB D.cen D.opn hc.2 (fun x u hu => D.lev hc x hu) (S.Y i) y) x]
  show -∑ i, (eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) (CentralProjectionForm z f ζ ν c) x = proj z.z *ᵥ AveragedForm f ζ ν (dCod S c) x
  simp only [s1]
  rw [a1, mulVec_neg, comm_c z.orth _ fun j => sum_dRight_averagedForm_eq_zero D hc hcc j x]
end
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open scoped Matrix Topology ComplexConjugate Pointwise
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
open FirstOrderOperators WedgeContractionCliffordRelations BasicFormProjection BasicFormExactness
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {𝔸 : Type} [CommGroup 𝔸] [TopologicalSpace 𝔸] [IsTopologicalGroup 𝔸] [LocallyCompactSpace 𝔸] [T2Space 𝔸]
  [MeasurableSpace 𝔸] [BorelSpace 𝔸] [SecondCountableTopology 𝔸] {ν : Measure 𝔸} [ν.IsHaarMeasure]
  {Λ : Subgroup 𝔸} {f : 𝔸 → ℝ} {ζ : 𝔸 →* G × Gf} {Γ : Subgroup (G × Gf)} {r : ℕ} {z : CentralDirections S r} {Lc Lz : ArithmeticGroupCohomology.Level ℂ Gf}
section
variable (D : Dat z Γ Lc Lz ν Λ f ζ)
include D
theorem hasDegree_basicProjection {c : Frm G Gf ι} (hc : Form S Γ Lc c) {k : ℕ} (h : HasDegree₂ k c) : HasDegree₂ k (CentralProjectionForm z f ζ ν c) := fun x P hP => by
  refine proj_phiModuleDegree (fun Q hQ => ?_) hP
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset ι => ℂ) Q).integral_comp_comm (D.int hc x)
  simp only [ContinuousLinearMap.proj_apply] at this
  show (∫ t, f t • c (x * ζ t) ∂ν) Q = 0
  rw [← this]
  simp [h _ Q hQ]
theorem basicProjection_compactSupport {c : Frm G Gf ι} (h : HasCompactSupportMod Γ c) : HasCompactSupportMod Γ (CentralProjectionForm z f ζ ν c) := by
  obtain ⟨Q, hQ, hs⟩ := averagedForm_compactSupport ν D.hB D.cen h
  exact ⟨Q, hQ, fun x hx => hs x fun e => hx (by simp [CentralProjectionForm, e])⟩
theorem basicProjection_eq_self {c : Frm G Gf ι} (hc : Form S Γ Lz c) (hb : z.Bas c) : CentralProjectionForm z f ζ ν c = c := by
  have hs : ∀ s ∈ z.CentralFlowSubgroup, ∀ x : G × Gf, c (x.1 * s, x.2) = c x := fun s hs => by
    induction hs using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨j, t, rfl⟩ := ha
      exact fun x => (hb j x).2 t
    | one => simp
    | mul a b _ _ iha ihb =>
      intro x
      rw [← iha x, ← ihb (x.1 * a, x.2), mul_assoc]
    | inv a _ iha =>
      intro x
      rw [← iha (x.1 * a⁻¹, x.2), inv_mul_cancel_right]
  have hτ : ∀ τ x, c (x * ζ τ) = c x := fun τ x => by
    obtain ⟨s, hsZ, k, hk, e, ha, hm⟩ := D.ctr τ
    have l := hc.1.lev ⟨(ζ τ).2, hm⟩ (x.1 * (s * k), x.2)
    rw [D.cz, Units.val_one, one_smul] at l
    have q := hc.1.eqK k hk (x.1 * s, x.2)
    rw [ha, Lam_one, complexify₂, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec] at q
    have e2 : x * ζ τ = (x.1 * (s * k), x.2 * (ζ τ).2) := Prod.ext (by show x.1 * (ζ τ).1 = _; rw [e]) rfl
    rw [e2, l, ← mul_assoc]
    exact q.trans (hs s hsZ x)
  funext x
  have e : AveragedForm f ζ ν c x = c x := by
    simp only [AveragedForm, hτ]
    rw [integral_smul_const, D.one, one_smul]
  show proj z.z *ᵥ _ = _
  rw [e]
  exact proj_fix z.orth fun j => (hb j x).1
theorem basicProjection_selfAdjoint (g : Glob G Gf) (hg : Γ = latticeImage g) [ν.IsInvInvariant] {c c' : Frm G Gf ι} (hc : Form S Γ Lc c) (hc' : Form S Γ Lc c')
    (hcc : Continuous c) (hcc' : Continuous c') (hcp : HasCompactSupportMod Γ c ∨ HasCompactSupportMod Γ c') :
    formInnerProduct₂ g (CentralProjectionForm z f ζ ν c) c' = formInnerProduct₂ g c (CentralProjectionForm z f ζ ν c') := by
  subst hg
  let c2 : Frm G Gf ι := fun y => proj z.z *ᵥ c' y
  have e1 : formInnerProduct₂ g (CentralProjectionForm z f ζ ν c) c' = formInnerProduct₂ g (AveragedForm f ζ ν c) c2 := by
    simp only [formInnerProduct_eq_integral₂]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact hermitianPairing_proj_mulVec z.orth _ _
  have e2 : CentralProjectionForm z f ζ ν c' = AveragedForm f ζ ν c2 := funext fun x => mulVec_average ν _ x (D.int hc' x)
  have c2c : Continuous c2 := (mvL (proj z.z)).continuous.comp hcc'
  have i2 : ∀ γ ∈ latticeImage g, ∀ x, c2 (γ * x) = c2 x := fun γ hγ x => by
    show proj z.z *ᵥ _ = proj z.z *ᵥ _
    rw [hc'.1.inv γ hγ]
  have hcp2 : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c2 := hcp.imp id fun ⟨Q, hQ, hs⟩ =>
    ⟨Q, hQ, fun x hx => hs x fun e => hx (by simp [c2, e])⟩
  rw [e1, e2]
  exact averagedForm_selfAdjoint ν g D.hΛ D.hB D.cen hcc c2c hc.1.inv i2 hcp2
theorem exists_linearMap_basicProjection : ∃ pr : Frm G Gf ι →ₗ[ℂ] Frm G Gf ι, ∀ c, Form S Γ Lc c → pr c = CentralProjectionForm z f ζ ν c := by
  let W : Submodule ℂ (Frm G Gf ι) :=
    { carrier := {c | ∀ x, Integrable (fun t => f t • c (x * ζ t)) ν}
      add_mem' := fun {a b} ha hb x => ((ha x).add (hb x)).congr (.of_forall fun t => by simp [smul_add])
      zero_mem' := fun x => by simp
      smul_mem' := fun s a ha x => ((ha x).smul s).congr (.of_forall fun t => by simp [smul_comm s (f t)]) }
  let F : W →ₗ[ℂ] Frm G Gf ι :=
    { toFun := fun c => CentralProjectionForm z f ζ ν c.1
      map_add' := fun a b => funext fun x => by
        have e : AveragedForm f ζ ν (a.1 + b.1) x = AveragedForm f ζ ν a.1 x + AveragedForm f ζ ν b.1 x := by
          simp only [AveragedForm]
          rw [← integral_add (a.2 x) (b.2 x)]
          exact integral_congr_ae (.of_forall fun t => by simp [smul_add])
        show proj z.z *ᵥ _ = proj z.z *ᵥ _ + proj z.z *ᵥ _
        rw [show (a + b).1 = a.1 + b.1 from rfl, e, mulVec_add]
      map_smul' := fun s a => funext fun x => by
        have e : AveragedForm f ζ ν (s • a.1) x = s • AveragedForm f ζ ν a.1 x := by
          simp only [AveragedForm]
          rw [← integral_smul]
          exact integral_congr_ae (.of_forall fun t => by simp [smul_comm s (f t)])
        show proj z.z *ᵥ _ = s • (proj z.z *ᵥ _)
        rw [show (s • a).1 = s • a.1 from rfl, e, mulVec_smul] }
  obtain ⟨pr, hp⟩ := LinearMap.exists_extend F
  exact ⟨pr, fun c hc => LinearMap.congr_fun hp ⟨c, fun x => D.int hc x⟩⟩
end
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open scoped NumberField Matrix Topology ComplexConjugate Pointwise Matrix.Norms.Operator
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open ArithmeticGroupCohomology (prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
@[reducible] def idelesBorel (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : MeasurableSpace (AutomorphicRepresentationsGL.IdeleGroup₃ E) := borel _
attribute [local instance] idelesBorel
instance bIA : BorelSpace (AutomorphicRepresentationsGL.IdeleGroup₃ E) := ⟨rfl⟩
def RationalTimesPowersOfTwo (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ E) :=
  (AutomorphicRepresentationsGL.principalIdele₂ E).range ⊔ Subgroup.zpowers (AutomorphicRepresentationsGL.aI (Real.log 2))
theorem mem_Lt {l : AutomorphicRepresentationsGL.IdeleGroup₃ E} : l ∈ RationalTimesPowersOfTwo E ↔ ∃ (q : Eˣ) (k : ℤ), l = AutomorphicRepresentationsGL.principalIdele₂ E q * AutomorphicRepresentationsGL.aI (Real.log 2) ^ k := by
  constructor
  · intro h
    obtain ⟨a, ⟨q, rfl⟩, b, ⟨k, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 h
    exact ⟨q, k, rfl⟩
  · rintro ⟨q, k, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left ⟨q, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
theorem scalar_mem_lattice_of_mem {n : ℕ} {l : AutomorphicRepresentationsGL.IdeleGroup₃ E} (h : l ∈ RationalTimesPowersOfTwo E) : (AutomorphicRepresentationsGL.scA l : AutomorphicRepresentationsGL.GA E (Fin n)) ∈ Gam E n (Real.log 2) := by
  obtain ⟨q, k, rfl⟩ := mem_Lt.1 h
  have e : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.principalIdele₂ E q * AutomorphicRepresentationsGL.aI (Real.log 2) ^ k) : AutomorphicRepresentationsGL.GA E (Fin n)) =
      AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (GeneralLinearGroup.scalar _ q) * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ k := by
    rw [AutomorphicRepresentationsGL.adelicScalar_mul, AutomorphicRepresentationsGL.adelicScalar_principalIdele]
    congr 1
    exact map_zpow (AutomorphicRepresentationsGL.scH (K := E) (ι := Fin n)) _ k
  rw [e]
  exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
theorem disc_Lt : IsFiniteInCompacts (RationalTimesPowersOfTwo E) := fun W hW => by
  have hS := SimpleTraceFormula.soft E 1
  have lg := hS.lgA
  have fin := hS.disc one_pos (Real.log 2) (Real.log_pos one_lt_two) _ (hW.image (AutomorphicRepresentationsGL.continuous_adelicScalar (ι := Fin 1)))
  have inj : Function.Injective fun l : RationalTimesPowersOfTwo E => (AutomorphicRepresentationsGL.scA l.1 : AutomorphicRepresentationsGL.GA E (Fin 1)) := fun a b e =>
    Subtype.ext (by rw [← AutomorphicRepresentationsGL.adelicDet_adelicScalar_fin_one a.1, ← AutomorphicRepresentationsGL.adelicDet_adelicScalar_fin_one b.1]; exact congrArg AutomorphicRepresentationsGL.adelicDet e)
  refine (fin.preimage inj.injOn).subset fun l hl => ?_
  exact ⟨⟨_, hl, rfl⟩, scalar_mem_lattice_of_mem l.2⟩
theorem aI_int_mul (k : ℤ) (t : ℝ) : (AutomorphicRepresentationsGL.aI (k * t) : AutomorphicRepresentationsGL.IdeleGroup₃ E) = AutomorphicRepresentationsGL.aI t ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using AutomorphicRepresentationsGL.aI_nat_mul_eq_pow n t
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, AutomorphicRepresentationsGL.aI_neg_eq_inv, AutomorphicRepresentationsGL.aI_nat_mul_eq_pow, _root_.zpow_neg, zpow_natCast]
theorem cov_Lt : ∃ C : Set (AutomorphicRepresentationsGL.IdeleGroup₃ E), IsCompact C ∧ ∀ z, ∃ l : RationalTimesPowersOfTwo E, (l : AutomorphicRepresentationsGL.IdeleGroup₃ E) * z ∈ C := by
  obtain ⟨C, hC, h⟩ := AutomorphicRepresentationsGL.idele_cpt (K := E)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C * AutomorphicRepresentationsGL.aI '' Set.Icc (-Real.log 2) 0, hC.mul (isCompact_Icc.image AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele), fun z => ?_⟩
  obtain ⟨q, τ, hq⟩ := h z
  let k : ℤ := ⌊τ / Real.log 2⌋
  have k1 : (k : ℝ) * Real.log 2 ≤ τ := (le_div_iff₀ h2).1 (Int.floor_le _)
  have k2 : τ < (k + 1) * Real.log 2 := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one _)
  refine ⟨⟨AutomorphicRepresentationsGL.principalIdele₂ E q * AutomorphicRepresentationsGL.aI (Real.log 2) ^ k, mem_Lt.2 ⟨q, k, rfl⟩⟩, _, hq, AutomorphicRepresentationsGL.aI (k * Real.log 2 - τ),
    ⟨_, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  rw [sub_eq_add_neg, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.aI_neg_eq_inv, aI_int_mul]
  show AutomorphicRepresentationsGL.principalIdele₂ E q * AutomorphicRepresentationsGL.aI τ * z * (AutomorphicRepresentationsGL.aI (Real.log 2) ^ k * (AutomorphicRepresentationsGL.aI τ)⁻¹) = AutomorphicRepresentationsGL.principalIdele₂ E q * AutomorphicRepresentationsGL.aI (Real.log 2) ^ k * z
  rw [mul_comm (AutomorphicRepresentationsGL.aI (Real.log 2) ^ k), ← mul_assoc, mul_right_comm _ (AutomorphicRepresentationsGL.aI τ) z, mul_inv_cancel_right, mul_right_comm]
theorem ex_fν : ∃ (f : AutomorphicRepresentationsGL.IdeleGroup₃ E → ℝ) (ν : Measure (AutomorphicRepresentationsGL.IdeleGroup₃ E)), ν.IsHaarMeasure ∧ ν.IsInvInvariant ∧ IsBruhatFunction₂ (RationalTimesPowersOfTwo E) f ∧ ∫ t, f t ∂ν = 1 := by
  obtain ⟨C, hC, hc⟩ := cov_Lt (E := E)
  obtain ⟨f, hB⟩ := exists_bruhatFunction disc_Lt hC hc
  let ν₀ : Measure (AutomorphicRepresentationsGL.IdeleGroup₃ E) := Measure.haar
  have hne : ∃ t, f t ≠ 0 := by
    by_contra hn
    push Not at hn
    have := hB.sum 1
    simp [hn] at this
  obtain ⟨t₀, ht⟩ := hne
  have hV : 0 < ∫ t, f t ∂ν₀ := hB.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hB.cpt hB.nn ht
  set V := ∫ t, f t ∂ν₀ with hVd
  let c : ENNReal := ENNReal.ofReal V⁻¹
  have c0 : c ≠ 0 := by simp [c, hV]
  have c1 : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : (c • ν₀).IsHaarMeasure := Measure.IsHaarMeasure.smul _ c0 c1
  have h2 : (c • ν₀).Regular := Measure.Regular.smul c1
  refine ⟨f, c • ν₀, h1, inferInstance, hB, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hV).le, smul_eq_mul, ← hVd]
  exact inv_mul_cancel₀ hV.ne'
variable [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def zT (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : AutomorphicRepresentationsGL.IdeleGroup₃ E →* GiTwo E × GLTwoFiniteAdelic E :=
  (UnitaryTraceFormula.eH E 1).toMulEquiv.toMonoidHom.comp AutomorphicRepresentationsGL.scH
theorem zT_eq_eH_scA (z : AutomorphicRepresentationsGL.IdeleGroup₃ E) : zT E z = UnitaryTraceFormula.eH E 1 (AutomorphicRepresentationsGL.scA z) := rfl
theorem cen_T (u : GLTwoHarmonicDatum E) : Cen u.Γ (RationalTimesPowersOfTwo E) (zT E) where
  cont := (UnitaryTraceFormula.eH E 1).continuous.comp AutomorphicRepresentationsGL.continuous_adelicScalar
  comm z x := by
    obtain ⟨y, rfl⟩ := (UnitaryTraceFormula.eH E 1).surjective x
    rw [zT_eq_eH_scA, ← map_mul, ← map_mul, AutomorphicRepresentationsGL.adelicScalar_comm]
  lat l hl := ⟨AutomorphicRepresentationsGL.scA l, scalar_mem_lattice_of_mem hl, rfl⟩
theorem sc_val {R : Type} [CommRing R] (a : Rˣ) : (GeneralLinearGroup.scalar (Fin (1 + 1)) a).val = (a : R) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [GeneralLinearGroup.scalar, h, one_apply, diagonal]
theorem zT_snd_eq_scalar (z : AutomorphicRepresentationsGL.IdeleGroup₃ E) : (zT E z).2 = (UnitaryTraceFormula.e0 E (1 + 1)).symm (GeneralLinearGroup.scalar _ z.2) := rfl
theorem zT_fst_eq_sw_scalar (z : AutomorphicRepresentationsGL.IdeleGroup₃ E) (i : (UnitaryTraceFormula.A0 E 1).I) :
    (zT E z).1 i = UnitaryBaseChange.MatrixLatticeDatum.sw (UnitaryTraceFormula.A0 E 1) i (GeneralLinearGroup.scalar _ (z.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) i))) := by
  show UnitaryBaseChange.MatrixLatticeDatum.eI (UnitaryTraceFormula.A0 E 1) 1 (AutomorphicRepresentationsGL.scA z).1 i = _
  rw [UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply]
  simp
  rfl
theorem exists_sw_scalar_eq_smul_one (i : (UnitaryTraceFormula.A0 E 1).I) (a : ℂˣ) : ∃ b : ℂˣ, ‖(b : ℂ)‖ = ‖(a : ℂ)‖ ∧ (UnitaryBaseChange.MatrixLatticeDatum.sw (UnitaryTraceFormula.A0 E 1) i (GeneralLinearGroup.scalar _ a)).val = (b : ℂ) • 1 ∧
    ((a : ℂ).im = 0 → (b : ℂ) = a) := by
  unfold UnitaryBaseChange.MatrixLatticeDatum.sw
  split_ifs
  · exact ⟨a, rfl, sc_val a, fun _ => rfl⟩
  · refine ⟨Units.map (starRingEnd ℂ).toMonoidHom a, by simp, ?_, fun h => ?_⟩
    · ext i j
      by_cases h : i = j <;> simp [UnitaryBaseChange.MatrixLatticeDatum.cj, GeneralLinearGroup.scalar, h, one_apply, diagonal]
    · simp [Complex.conj_eq_iff_im.2 h]
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open scoped NumberField Matrix Topology ComplexConjugate Pointwise Matrix.Norms.Operator
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open ArithmeticGroupCohomology (prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
attribute [local instance] idelesBorel
theorem sc_center {R : Type} [CommRing R] (a : Rˣ) : GeneralLinearGroup.scalar (Fin 2) a ∈ Subgroup.center (GL (Fin 2) R) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨a, rfl⟩
theorem mk_center {R : Type} [CommRing R] {g : GL (Fin 2) R} (h : g ∈ Subgroup.center (GL (Fin 2) R)) : ProjGenLinGroup.mk g = 1 :=
  (QuotientGroup.eq_one_iff g).2 h
theorem mem_Z (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (τ : AutomorphicRepresentationsGL.IdeleGroup₃ E) : (zT E τ).2 ∈ (levelWithCentre J).K := by
  have : projPGLTwo E (zT E τ).2 = 1 := by
    show ProjGenLinGroup.mk (UnitaryTraceFormula.e0 E (1 + 1) ((UnitaryTraceFormula.e0 E (1 + 1)).symm _)) = 1
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact mk_center (sc_center _)
  show projPGLTwo E _ ∈ prodSubgroupPGL J
  rw [this]
  exact one_mem _
theorem dir_T (u : GLTwoHarmonicDatum E) (j : Fin (Fintype.card (AutomorphicRepresentationsGL.CP E))) (t : ℝ) : ∃ τ, zT E τ = (u.S.ex (u.z.Z j) t, 1) := by
  have hx : u.S.ex (u.z.Z j) t ∈ u.z.CentralFlowSubgroup := Subgroup.subset_closure ⟨j, t, rfl⟩
  choose s s0 hs using (u.zc _).1 hx
  have ne : ∀ i, (s i : ℂ) ≠ 0 := fun i => by exact_mod_cast (s0 i).ne'
  refine ⟨((fun _ => 1, fun w => Units.mk0 (s (UnitaryBaseChange.MatrixLatticeDatum.ix (UnitaryTraceFormula.A0 E 1) w) : ℂ) (ne _)), 1), Prod.ext (funext fun i => Units.ext ?_) ?_⟩
  · rw [zT_fst_eq_sw_scalar, hs]
    obtain ⟨b, -, hb, hr⟩ := exists_sw_scalar_eq_smul_one i (Units.mk0 (s (UnitaryBaseChange.MatrixLatticeDatum.ix (UnitaryTraceFormula.A0 E 1) (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) i)) : ℂ) (ne _))
    refine hb.trans ?_
    rw [hr (by simp)]
    simp [UnitaryBaseChange.MatrixLatticeDatum.archIndex_archPlace]
  · rw [zT_snd_eq_scalar]
    simp
theorem exists_zT_fst_eq_mul_mem_center (u : GLTwoHarmonicDatum E) (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (τ : AutomorphicRepresentationsGL.IdeleGroup₃ E) :
    ∃ s ∈ u.z.CentralFlowSubgroup, ∃ k ∈ u.S.K, (zT E τ).1 = s * k ∧ k ∈ Subgroup.center (GiTwo E) ∧ u.S.adp k = 1 ∧ (zT E τ).2 ∈ (levelWithCentre J).K := by
  choose b hb1 hb2 hb3 using fun i => exists_sw_scalar_eq_smul_one i (τ.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) i))
  have n0 : ∀ i, ‖(b i : ℂ)‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (b i).ne_zero
  have n1 : ∀ i, ((‖(b i : ℂ)‖ : ℝ) : ℂ) ≠ 0 := fun i => by exact_mod_cast n0 i
  have p0 : ∀ i, (b i : ℂ) / ‖(b i : ℂ)‖ ≠ 0 := fun i => div_ne_zero (b i).ne_zero (n1 i)
  let sG : GiTwo E := fun i => GeneralLinearGroup.scalar _ (Units.mk0 _ (n1 i))
  let kG : GiTwo E := fun i => GeneralLinearGroup.scalar _ (Units.mk0 _ (p0 i))
  have sv : ∀ i, (sG i).val = ((‖(b i : ℂ)‖ : ℝ) : ℂ) • 1 := fun i => sc_val _
  have kv : ∀ i, (kG i).val = ((b i : ℂ) / ‖(b i : ℂ)‖) • 1 := fun i => sc_val _
  have hK : kG ∈ u.S.K := (u.K kG).2 fun i => by
    rw [kv, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    have : star ((b i : ℂ) / ‖(b i : ℂ)‖) * ((b i : ℂ) / ‖(b i : ℂ)‖) = 1 := by
      have h1 := Complex.conj_mul' (b i : ℂ)
      show (starRingEnd ℂ) _ * _ = 1
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, h1, sq, div_self (mul_ne_zero (n1 i) (n1 i))]
    rw [this, one_smul]
  have hZ : kG ∈ Subgroup.center (GiTwo E) := Subgroup.mem_center_iff.2 fun g => funext fun i =>
    Subgroup.mem_center_iff.1 (sc_center _) (g i)
  refine ⟨sG, (u.zc sG).2 fun i => ⟨_, (norm_pos_iff.2 (b i).ne_zero), sv i⟩, kG, hK, ?_, hZ, WedgeContractionCliffordRelations.adp_eq_one_of_mem_center u.S hK hZ, mem_Z J τ⟩
  refine funext fun i => Units.ext ?_
  rw [zT_fst_eq_sw_scalar, hb2, Pi.mul_apply, Units.val_mul, sv, kv, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_div_cancel₀ _ (n1 i)]
theorem exists_zT_fst_eq_mul (u : GLTwoHarmonicDatum E) (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (τ : AutomorphicRepresentationsGL.IdeleGroup₃ E) :
    ∃ s ∈ u.z.CentralFlowSubgroup, ∃ k ∈ u.S.K, (zT E τ).1 = s * k ∧ u.S.adp k = 1 ∧ (zT E τ).2 ∈ (levelWithCentre J).K :=
  let ⟨s, a, k, b, c, _, d, e⟩ := exists_zT_fst_eq_mul_mem_center u J τ
  ⟨s, a, k, b, c, d, e⟩
theorem lvl_T (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (x : GLTwoFiniteAdelic E) (hx : x ∈ (levelWithCentre J).K) :
    ∃ τ, ∃ k ∈ (compactLevel J).K, (zT E τ).1 = 1 ∧ x = (zT E τ).2 * k := by
  obtain ⟨k, hk, e⟩ : ∃ k ∈ prodGL J, ProjGenLinGroup.mk k = projPGLTwo E x := hx
  have h1 : k⁻¹ * UnitaryTraceFormula.e0 E (1 + 1) x ∈ Subgroup.center (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := QuotientGroup.eq.1 e
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h1
  obtain ⟨a, ha⟩ := h1
  refine ⟨((1, 1), a), (UnitaryTraceFormula.e0 E (1 + 1)).symm k, ?_, ?_, ?_⟩
  · show UnitaryTraceFormula.e0 E (1 + 1) _ ∈ prodGL J
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hk
  · refine funext fun i => ?_
    rw [zT_fst_eq_sw_scalar]
    simp
  · rw [zT_snd_eq_scalar]
    apply (UnitaryTraceFormula.e0 E (1 + 1)).injective
    rw [map_mul, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    show _ = GeneralLinearGroup.scalar _ a * k
    have h2 : k * GeneralLinearGroup.scalar (Fin 2) a = GeneralLinearGroup.scalar (Fin 2) a * k := Subgroup.mem_center_iff.1 (sc_center a) k
    have h3 : UnitaryTraceFormula.e0 E (1 + 1) x = k * GeneralLinearGroup.scalar (Fin 2) a := by rw [ha, mul_inv_cancel_left]
    exact h3.trans h2
theorem isOpen_levelSubgroup₂ (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) : IsOpen ((compactLevel J).K : Set (GLTwoFiniteAdelic E)) := by
  have h := TwistedTraceFormula.J.J0_open u.d.hS (J := J) hJ
  exact h.preimage (UnitaryTraceFormula.e0 E (1 + 1)).continuous
theorem isCompact_levelSubgroup (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) : IsCompact ((compactLevel J).K : Set (GLTwoFiniteAdelic E)) := by
  have h := TwistedTraceFormula.J.J0_compact u.d.hS (J := J) hJ
  exact (UnitaryTraceFormula.e0 E (1 + 1)).toHomeomorph.isCompact_preimage.2 h
theorem dat_T (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) {f : AutomorphicRepresentationsGL.IdeleGroup₃ E → ℝ} {ν : Measure (AutomorphicRepresentationsGL.IdeleGroup₃ E)}
    (hB : IsBruhatFunction₂ (RationalTimesPowersOfTwo E) f) (h1 : ∫ t, f t ∂ν = 1) : Dat u.z u.Γ (compactLevel J) (levelWithCentre J) ν (RationalTimesPowersOfTwo E) f (zT E) where
  hΛ := disc_Lt
  hB := hB
  cen := cen_T u
  one := h1
  opn := isOpen_levelSubgroup₂ u hJ
  cc _ := rfl
  cz _ := rfl
  dir := dir_T u
  lvl := lvl_T J
  ctr := exists_zT_fst_eq_mul u J
theorem exists_selfAdjoint_basicProjection (hC : Calc) (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) :
    ∃ pr : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι →ₗ[ℂ] Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι, ∀ c, Form u.S u.Γ (compactLevel J) c →
    Form u.S u.Γ (levelWithCentre J) (pr c) ∧ u.z.Bas (pr c) ∧ dExt u.S (pr c) = pr (dExt u.S c) ∧ dCod u.S (pr c) = pr (dCod u.S c) ∧
    (∀ k, HasDegree₂ k c → HasDegree₂ k (pr c)) ∧ (HasCompactSupportMod u.Γ c → HasCompactSupportMod u.Γ (pr c)) ∧ (Form u.S u.Γ (levelWithCentre J) c → u.z.Bas c → pr c = c) ∧
    ∀ c', Form u.S u.Γ (compactLevel J) c' → HasCompactSupportMod u.Γ c ∨ HasCompactSupportMod u.Γ c' → formInnerProduct₂ u.d.g (pr c) c' = formInnerProduct₂ u.d.g c (pr c') := by
  obtain ⟨f, ν, h1, h2, hB, hone⟩ := ex_fν (E := E)
  have D := dat_T u hJ hB hone
  obtain ⟨pr, hp⟩ := exists_linearMap_basicProjection (ι := u.ι) D
  have hO : OpenLev (compactLevel (E := E) J) := ⟨fun _ => by show ‖((1 : ℂˣ) : ℂ)‖ = 1; simp, _, isOpen_levelSubgroup₂ u hJ, isCompact_levelSubgroup u hJ, le_rfl, fun _ _ => rfl⟩
  have hK := hC _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.Γ (compactLevel J)
  have cts : ∀ c, Form u.S u.Γ (compactLevel J) c → Continuous c := fun c hc => hK.2.2.1 hO c ⟨hc.1, fun y => (hc.2 y).cont⟩
  refine ⟨pr, fun c hc => ?_⟩
  have hcc := cts c hc
  have Bc := hK.2.1 c hc
  rw [hp c hc]
  refine ⟨form_basicProjection D hc hcc, basicProjection_isBasic D hc hcc, ?_, ?_, fun k h => hasDegree_basicProjection D hc h, basicProjection_compactSupport D, basicProjection_eq_self D, fun c' hc' hcp => ?_⟩
  · rw [hp _ Bc.1]
    exact dExt_basicProjection D hc hcc
  · rw [hp _ Bc.2.1]
    exact dCod_basicProjection D hc hcc
  · rw [hp c' hc']
    exact basicProjection_selfAdjoint D u.d.g rfl hc hc' hcc (cts c' hc') hcp
end LocallySymmetricDeRham.DiscreteBruhatBound
end
end
section
open scoped NumberField Matrix Topology ComplexConjugate Pointwise Matrix.Norms.Operator
open MeasureTheory Filter Matrix LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open ArithmeticGroupCohomology (prodSubgroupPGL prodGL IsLev PGq PGa rationalToAdelicPGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DiscreteBruhatBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
attribute [local instance] idelesBorel
theorem cen_E {b : GL (Fin 2) E} (h : GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) b ∈ Subgroup.center (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :
    b ∈ Subgroup.center (GL (Fin 2) E) := by
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 h
  have inj : Function.Injective (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective
  have e : ∀ i j, algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (b.val i j) = (Matrix.scalar (Fin 2) a) i j := fun i j => by rw [ha]; rfl
  refine Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨b.val 0 0, ?_⟩
  refine Matrix.ext fun i j => ?_
  have e0 := e 0 0
  by_cases hij : i = j
  · subst hij
    have := e i i
    simp only [Matrix.scalar_apply, diagonal_apply_eq] at this e0
    simp only [Matrix.scalar_apply, diagonal_apply_eq]
    exact inj (e0.trans this.symm)
  · have := e i j
    simp only [Matrix.scalar_apply, diagonal_apply_ne _ hij] at this ⊢
    exact (inj (this.trans (map_zero _).symm)).symm
theorem rat_inj : Function.Injective (rationalToAdelicPGL E) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  obtain ⟨b, rfl⟩ := ProjGenLinGroup.mk_surjective x
  have h1 : ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) b) = 1 := hx
  exact mk_center (cen_E ((QuotientGroup.eq_one_iff _).1 h1))
theorem finitePart_rational_mul_scalar_zpow (b : GL (Fin 2) E) (k : ℤ) :
    UnitaryTraceFormula.e0 E (1 + 1) (UnitaryTraceFormula.eH E 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ k)).2 = GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) b := by
  rw [UnitaryTraceFormula.adelicEquiv_snd, ContinuousMulEquiv.apply_symm_apply]
  have h : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin (1 + 1))).2 = 1 := map_one (GeneralLinearGroup.scalar (Fin (1 + 1)))
  show (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b).2 * (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin (1 + 1))).2 ^ k = _
  rw [h, _root_.one_zpow, mul_one]
  rfl
theorem Γ_form (u : GLTwoHarmonicDatum E) (γ : u.Γ) : ∃ (b : GL (Fin 2) E) (k : ℤ), γ.1 = UnitaryTraceFormula.eH E 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ k) := by
  obtain ⟨g, hg, e⟩ := γ.2
  obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 hg
  exact ⟨p.1, p.2, e.symm⟩
theorem q_rat (u : GLTwoHarmonicDatum E) (γ : u.Γ) : projPGLTwo E γ.1.2 ∈ (rationalToAdelicPGL E).range := by
  obtain ⟨b, k, e⟩ := Γ_form u γ
  refine ⟨ProjGenLinGroup.mk b, ?_⟩
  show ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) b) = ProjGenLinGroup.mk (UnitaryTraceFormula.e0 E (1 + 1) γ.1.2)
  rw [e, finitePart_rational_mul_scalar_zpow]
def qT (u : GLTwoHarmonicDatum E) : u.Γ →* PGa E := (projPGLTwo E).comp ((MonoidHom.snd _ _).comp u.Γ.subtype)
def piT (u : GLTwoHarmonicDatum E) : u.Γ →* PGq E :=
  (MonoidHom.ofInjective rat_inj).symm.toMonoidHom.comp ((qT u).codRestrict (rationalToAdelicPGL E).range (q_rat u))
theorem rationalToAdelicPGL_eq_projPGLTwo (u : GLTwoHarmonicDatum E) (γ : u.Γ) : rationalToAdelicPGL E (piT u γ) = projPGLTwo E γ.1.2 :=
  congrArg Subtype.val ((MonoidHom.ofInjective rat_inj).apply_symm_apply ((qT u).codRestrict (rationalToAdelicPGL E).range (q_rat u) γ))
theorem pos_T (r : (UnitaryTraceFormula.A0 E 1).I → ℝ) (r0 : ∀ i, 0 < r i) :
    ∃ τ : AutomorphicRepresentationsGL.IdeleGroup₃ E, (∀ i, ((zT E τ).1 i).val = (r i : ℂ) • 1) ∧ τ.2 = 1 := by
  have ne : ∀ i, (r i : ℂ) ≠ 0 := fun i => by exact_mod_cast (r0 i).ne'
  refine ⟨((fun _ => 1, fun w => Units.mk0 (r (UnitaryBaseChange.MatrixLatticeDatum.ix (UnitaryTraceFormula.A0 E 1) w) : ℂ) (ne _)), 1), fun i => ?_, rfl⟩
  rw [zT_fst_eq_sw_scalar]
  obtain ⟨b, -, hb, hr⟩ := exists_sw_scalar_eq_smul_one i (Units.mk0 (r (UnitaryBaseChange.MatrixLatticeDatum.ix (UnitaryTraceFormula.A0 E 1) (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) i)) : ℂ) (ne _))
  refine hb.trans ?_
  rw [hr (by simp)]
  simp [UnitaryBaseChange.MatrixLatticeDatum.archIndex_archPlace]
theorem fin_T (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : (zT E ((1, 1), a)).1 = 1 := funext fun i => by
  rw [zT_fst_eq_sw_scalar]
  simp
theorem projPGLTwo_zT_snd (τ : AutomorphicRepresentationsGL.IdeleGroup₃ E) : projPGLTwo E (zT E τ).2 = 1 := by
  show ProjGenLinGroup.mk (UnitaryTraceFormula.e0 E (1 + 1) ((UnitaryTraceFormula.e0 E (1 + 1)).symm _)) = 1
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact mk_center (sc_center _)
theorem prop_T (u : GLTwoHarmonicDatum E) (π : u.Γ →* PGq E) (hπ : ∀ γ : u.Γ, rationalToAdelicPGL E (π γ) = projPGLTwo E γ.1.2) (Q : Set (GiTwo E × GLTwoFiniteAdelic E)) (hQ : IsCompact Q) :
    {γ₀ | ∃ γ, π γ = γ₀ ∧ ∃ q ∈ Q, ∃ q' ∈ Q, ∃ s ∈ u.z.CentralFlowSubgroup, γ.1.1 * q.1 = q'.1 * s ∧ projPGLTwo E (γ.1.2 * q.2) = projPGLTwo E q'.2}.Finite := by
  obtain ⟨C, hC, hc⟩ := cov_Lt (E := E)
  have descentField1 := cen_T u
  let Q₂ : Set (GiTwo E × GLTwoFiniteAdelic E) := (Q * Q⁻¹) * (zT E '' C)⁻¹
  have hQ₂ : IsCompact Q₂ := (hQ.mul hQ.inv).mul (hC.image descentField1.cont).inv
  have fT : {γ : u.Γ | γ.1 ∈ Q₂}.Finite := by
    have f1 := u.d.g.disc (u.d.g.e.symm '' Q₂) (hQ₂.image u.d.g.e.symm.continuous)
    have inj : Function.Injective fun γ : u.Γ => u.d.g.e.symm γ.1 := fun a b e => Subtype.ext (u.d.g.e.symm.injective e)
    refine (f1.preimage inj.injOn).subset fun γ hγ => ⟨⟨_, hγ, rfl⟩, ?_⟩
    obtain ⟨g, hg, e⟩ := γ.2
    have e2 : u.d.g.e.symm γ.1 = g := by rw [← e]; exact u.d.g.e.symm_apply_apply g
    show u.d.g.e.symm γ.1 ∈ (u.d.g.Γ : Set _)
    rw [e2]
    exact hg
  refine (fT.image π).subset ?_
  rintro _ ⟨γ, rfl, q, hq, q', hq', s, hs, e1, e2⟩
  have c1 : (UnitaryTraceFormula.e0 E (1 + 1) (γ.1.2 * q.2))⁻¹ * UnitaryTraceFormula.e0 E (1 + 1) q'.2 ∈ Subgroup.center (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := QuotientGroup.eq.1 e2
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at c1
  obtain ⟨a, ha⟩ := c1
  choose r r0 hr using (u.zc _).1 (inv_mem hs)
  obtain ⟨τ₁, t1, t2⟩ := pos_T r r0
  let τ₂ : AutomorphicRepresentationsGL.IdeleGroup₃ E := τ₁ * ((1, 1), a)
  have z1 : (zT E τ₂).1 = s⁻¹ := by
    rw [map_mul, Prod.fst_mul, fin_T, mul_one]
    exact funext fun i => Units.ext ((t1 i).trans (hr i).symm)
  have z0 : (zT E τ₁).2 = 1 := by
    rw [zT_snd_eq_scalar, t2]
    simp
  have z2 : (zT E τ₂).2 = (UnitaryTraceFormula.e0 E (1 + 1)).symm (GeneralLinearGroup.scalar _ a) := by
    rw [map_mul, Prod.snd_mul, z0, one_mul]
    rfl
  have z3 : γ.1.2 * q.2 * (zT E τ₂).2 = q'.2 := by
    apply (UnitaryTraceFormula.e0 E (1 + 1)).injective
    rw [map_mul, z2, ContinuousMulEquiv.apply_symm_apply]
    exact (congrArg (UnitaryTraceFormula.e0 E (1 + 1) (γ.1.2 * q.2) * ·) ha).trans (mul_inv_cancel_left _ _)
  have z4 : γ.1 * q * zT E τ₂ = q' := Prod.ext (by
    show γ.1.1 * q.1 * (zT E τ₂).1 = q'.1
    rw [z1, e1, mul_inv_cancel_right]) z3
  obtain ⟨l, hl⟩ := hc τ₂
  let lm : u.Γ := ⟨zT E (l : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹, descentField1.lat _ (inv_mem l.2)⟩
  refine ⟨γ * lm, ?_, ?_⟩
  · show γ.1 * zT E (l : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹ ∈ Q₂
    refine ⟨q' * q⁻¹, ⟨q', hq', q⁻¹, Set.inv_mem_inv.2 hq, rfl⟩, (zT E (l * τ₂))⁻¹, Set.inv_mem_inv.2 ⟨_, hl, rfl⟩, ?_⟩
    have hq2 : q * zT E τ₂ * q⁻¹ = zT E τ₂ := by rw [← descentField1.comm, mul_inv_cancel_right]
    have h3 : γ.1 * q * zT E τ₂ * q⁻¹ = γ.1 * zT E τ₂ := by rw [mul_assoc γ.1, mul_assoc γ.1, hq2]
    show q' * q⁻¹ * (zT E (l * τ₂))⁻¹ = _
    have h5 : ∀ g A B : GiTwo E × GLTwoFiniteAdelic E, g * A * (B * A)⁻¹ = g * B⁻¹ := fun g A B => by group
    rw [← z4, h3, map_mul (zT E) (l : AutomorphicRepresentationsGL.IdeleGroup₃ E) τ₂, h5, map_inv]
  · rw [map_mul]
    have : π lm = 1 := rat_inj (by rw [hπ, map_one]; exact projPGLTwo_zT_snd _)
    rw [this, mul_one]
theorem scalarMatrix_zpow {n : ℕ} (c : ℝ) (k : ℤ) : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c ^ k) : AutomorphicRepresentationsGL.GA E (Fin n)) = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ k :=
  map_zpow (AutomorphicRepresentationsGL.scH (K := E) (ι := Fin n)) _ k
theorem levC_le (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) : (compactLevel (E := E) J).K ≤ (levelWithCentre J).K := fun x hx => ⟨_, hx, rfl⟩
theorem quot_T (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) :
    ∃ π : u.Γ →* PGq E, Quot u.Γ u.z (rationalToAdelicPGL E) (projPGLTwo E) π (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)) := by
  refine ⟨piT u, fun x => ?_, fun x => ?_, rationalToAdelicPGL_eq_projPGLTwo u, fun x hx => ?_, fun γ hγ => ?_, ?_, ?_, prop_T u _ (rationalToAdelicPGL_eq_projPGLTwo u)⟩
  · obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
    refine ⟨(UnitaryTraceFormula.e0 E (1 + 1)).symm g, ?_⟩
    show ProjGenLinGroup.mk (UnitaryTraceFormula.e0 E (1 + 1) ((UnitaryTraceFormula.e0 E (1 + 1)).symm g)) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
  · obtain ⟨b, rfl⟩ := ProjGenLinGroup.mk_surjective x
    have hm : UnitaryTraceFormula.eH E 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ (0 : ℤ)) ∈ u.Γ :=
      ⟨_, mul_mem (Subgroup.mem_sup_left ⟨b, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ 0)), rfl⟩
    refine ⟨⟨_, hm⟩, rat_inj ?_⟩
    rw [rationalToAdelicPGL_eq_projPGLTwo]
    show ProjGenLinGroup.mk (UnitaryTraceFormula.e0 E (1 + 1) _) = ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) b)
    rw [finitePart_rational_mul_scalar_zpow]
  · have c : UnitaryTraceFormula.e0 E (1 + 1) x ∈ Subgroup.center (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := (QuotientGroup.eq_one_iff _).1 hx
    refine Subgroup.mem_center_iff.2 fun g => (UnitaryTraceFormula.e0 E (1 + 1)).injective ?_
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.1 c _
  · obtain ⟨b, k, e⟩ := Γ_form u γ
    have h1 : projPGLTwo E γ.1.2 = 1 := by rw [← rationalToAdelicPGL_eq_projPGLTwo, hγ, map_one]
    have h2 : ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) b) = 1 := by
      rw [← finitePart_rational_mul_scalar_zpow b k, ← e]
      exact h1
    have h3 := cen_E ((QuotientGroup.eq_one_iff _).1 h2)
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h3
    obtain ⟨a, rfl⟩ := h3
    have h4 : γ.1 = zT E (AutomorphicRepresentationsGL.principalIdele₂ E a * AutomorphicRepresentationsGL.aI (Real.log 2) ^ k) := by
      rw [e, zT_eq_eH_scA, AutomorphicRepresentationsGL.adelicScalar_mul, AutomorphicRepresentationsGL.adelicScalar_principalIdele, scalarMatrix_zpow]
    obtain ⟨s, hs, q, hq, e1, hz, -, -⟩ := exists_zT_fst_eq_mul_mem_center u J (AutomorphicRepresentationsGL.principalIdele₂ E a * AutomorphicRepresentationsGL.aI (Real.log 2) ^ k)
    exact ⟨s, hs, q, hq, by rw [h4, e1], hz⟩
  · exact ⟨fun _ => by show ‖((1 : ℂˣ) : ℂ)‖ = 1; simp, _, isOpen_levelSubgroup₂ u hJ, isCompact_levelSubgroup u hJ, levC_le J, fun _ _ => rfl⟩
  · refine ⟨_, isCompact_levelSubgroup u hJ, fun x hx => ?_⟩
    obtain ⟨k, hk, e⟩ : ∃ k ∈ prodGL J, ProjGenLinGroup.mk k = projPGLTwo E x := hx
    refine ⟨(UnitaryTraceFormula.e0 E (1 + 1)).symm k, ?_, ?_⟩
    · show UnitaryTraceFormula.e0 E (1 + 1) _ ∈ prodGL J
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hk
    · show _ = ProjGenLinGroup.mk (UnitaryTraceFormula.e0 E (1 + 1) ((UnitaryTraceFormula.e0 E (1 + 1)).symm k))
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact e.symm
end LocallySymmetricDeRham.DiscreteBruhatBound
namespace LocallySymmetricDeRham
open DiscreteBruhatBound
theorem DiscreteBruhatBound.avg2_aux : LevelAveragingGLTwo := fun hC E _ _ _ _ u J hJ =>
  ⟨⟨fun _ => by show ‖((1 : ℂˣ) : ℂ)‖ = 1; simp, _, isOpen_levelSubgroup₂ u hJ, isCompact_levelSubgroup u hJ, le_rfl, fun _ _ => rfl⟩, isCompact_levelSubgroup u hJ, levC_le J,
    fun x hx => Subgroup.map_mono (iInf_mono fun w => Subgroup.comap_mono (hJ.1 w).2) hx, quot_T u hJ, exists_selfAdjoint_basicProjection hC u hJ⟩
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
theorem gTwoEx_holds : GTwoEx := DiscreteBruhatBound.gTwoEx_aux
theorem avg2_holds : LevelAveragingGLTwo := DiscreteBruhatBound.avg2_aux
end LocallySymmetricDeRham
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
open LocallySymmetricDeRham.ConstantTermHeckeRecurrence
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoLocalTorus
section main
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def pV (u : GLTwoHarmonicDatum E) (v : Pl E) : GLv (Fin 2) v →* u.d.g.H where
  toFun y := u.d.g.e.symm (1, localToFiniteAdelicHom v y)
  map_one' := by rw [map_one]; exact map_one u.d.g.e.symm
  map_mul' a b := by
    rw [← map_mul u.d.g.e.symm, map_mul]
    congr 1
    exact Prod.ext (mul_one _).symm rfl
variable (u : GLTwoHarmonicDatum E) (v : Pl E)
theorem aH_eq_localEmbedding_inv : aH u v = pV u v (UnitaryTraceFormula.tk v 2 1)⁻¹ := rfl
theorem e_localEmbedding (y) : u.d.g.e (pV u v y) = (1, localToFiniteAdelicHom v y) := ContinuousMulEquiv.apply_symm_apply _ _
theorem e_mul (g : u.d.g.H) (y) : u.d.g.e (g * pV u v y) = ((u.d.g.e g).1, (u.d.g.e g).2 * localToFiniteAdelicHom v y) := by
  rw [map_mul, e_localEmbedding]; exact Prod.ext (mul_one _) rfl
theorem heckeT_apply (φ : GLTwoFiniteAdelic E → ℂ) (y : GLTwoFiniteAdelic E) : ArithmeticGroupCohomology.transl ℂ (heckeT v) φ y =
    ∑ᶠ h ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) ((UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)),
      φ (y * localToFiniteAdelicHom v (Quotient.out h)) := by
  have hf := CyclicBaseChange.A.DistinguishedPeriods.orbit_fin (K := SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open (UnitaryTraceFormula.tk v 2 1)
  rw [heckeT, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, finsum_mem_eq_finite_toFinset_sum _ hf,
    LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ArithmeticGroupCohomology.transl_single, one_smul]
theorem hecke_relation_pointwise : ∃ R : Finset (Fv E v), (R.card : ℝ) = SymplecticTransfer.qv v ∧ (∀ r ∈ R, ‖r‖ ≤ 1) ∧
    ∀ (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (s : ℝ) (f : GiTwo E × GLTwoFiniteAdelic E → ℂ), Ctx u J v s f → ∀ g : u.d.g.H,
      (s : ℂ) * f (u.d.g.e g) = ∑ b ∈ R, f (u.d.g.e (g * pV u v (heckeCosetRep v b))) + f (u.d.g.e (g * pV u v (dLow v))) := by
  obtain ⟨R, c, h1, hS⟩ := sum_orb v
  refine ⟨R, c, h1, fun J s f C g => ?_⟩
  obtain ⟨-, hv, -, -, hinv, hT⟩ := C
  have e1 := hT (u.d.g.e g)
  rw [heckeT_apply, hS (fun y => f ((u.d.g.e g).1, (u.d.g.e g).2 * localToFiniteAdelicHom v y)) (fun y k hk => by
    have := hinv (localToFiniteAdelicHom v k) (lev_K (hv ▸ hk)) ((u.d.g.e g).1, (u.d.g.e g).2 * localToFiniteAdelicHom v y)
    simpa [mul_assoc] using this)] at e1
  rw [← e1]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) ?_ <;> rw [e_mul]
theorem upperUnipotent_mem_radical (b : Fv E v) : SymplecticTransfer.Rad (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) (nUp v b).val := fun i j h => by
  fin_cases i <;> fin_cases j
  · rfl
  · simp at h
  · rfl
  · rfl
theorem rad_loc {wt : Fin 2 → ℤ} {x : GLv (Fin 2) v} (h : SymplecticTransfer.Rad wt x.val) : SymplecticTransfer.Rad wt (ArithmeticGroupCohomology.localToAdelicGL v x).val := fun a b hab =>
  AutomorphicRepresentationsGL.ext_ev fun w => by
    show (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL v x)).val a b = _
    by_cases e : w = v
    · subst e
      rw [cmp_loc, h a b hab]
      simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
    · rw [cmp_loc_ne e]
      simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
theorem rad_mem {U : Subgroup u.d.g.H} (hU : U ∈ u.d.g.𝒩) (b : Fv E v) : pV u v (nUp v b) ∈ U := by
  obtain ⟨c, ⟨d, hcd⟩, rfl⟩ := hU
  have c0 : c = 0 := Fin.ext (by have := d.2; have : c.val < d.val := hcd; simp; omega)
  subst c0
  have e1 : (pV u v (nUp v b) : AutomorphicRepresentationsGL.GA E (Fin 2)).1 = 1 := map_one (UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1).symm
  have e2 : (pV u v (nUp v b) : AutomorphicRepresentationsGL.GA E (Fin 2)).2 = ArithmeticGroupCohomology.localToAdelicGL v (nUp v b) := ContinuousMulEquiv.apply_symm_apply _ _
  refine AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.2 ⟨fun w => ?_, fun w => ?_, ?_⟩
  · rw [e1]; exact SymplecticTransfer.Rad.one _
  · rw [e1]; exact SymplecticTransfer.Rad.one _
  · rw [e2]; exact rad_loc v (upperUnipotent_mem_radical v b)
theorem loc_cpt {U : Subgroup u.d.g.H} (hU : U ∈ u.d.g.𝒩) : LocallyCompactSpace U := by
  obtain ⟨c, ⟨d, hcd⟩, rfl⟩ := hU
  exact (UnitaryWhittaker.AdelicProductDensity.isClosed_radA _).isClosedEmbedding_subtypeVal.locallyCompactSpace
variable {u v}
theorem constantTerm_right {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {f : GiTwo E × GLTwoFiniteAdelic E → ℂ}
    (hinv : ∀ y ∈ (levelWithCentre (E := E) J).K, ∀ x : GiTwo E × GLTwoFiniteAdelic E, f (x.1, x.2 * y) = f x) {U : Subgroup u.d.g.H} (ν : Measure U) (D : Set U)
    {z : GLv (Fin 2) v} (hz : localToFiniteAdelicHom v z ∈ (levelWithCentre J).K) (g : u.d.g.H) :
    cT (fun x => f (u.d.g.e x)) ν D (g * pV u v z) = cT (fun x => f (u.d.g.e x)) ν D g := by
  simp only [cT]
  refine integral_congr_ae (.of_forall fun w => ?_)
  show f (u.d.g.e (w.1 * (g * pV u v z))) = f (u.d.g.e (w.1 * g))
  rw [← mul_assoc, e_mul]
  exact hinv _ hz _
theorem x_comm {x : u.d.g.H} (hx : x ∈ CentralAtPlacePoints u v) (y) : x * pV u v y = pV u v y * x := by
  refine u.d.g.e.injective ?_
  rw [e_mul, map_mul, e_localEmbedding]
  exact Prod.ext (one_mul _).symm (hx y).symm
theorem aH_zpow_eq_localEmbedding (m : ℤ) : aH u v ^ m = pV u v (UnitaryTraceFormula.tk v 2 1 ^ (-m)) := by
  rw [aH_eq_localEmbedding_inv, ← map_zpow, inv_zpow']
theorem term_one {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {f : GiTwo E × GLTwoFiniteAdelic E → ℂ}
    (hl : ∀ γ ∈ u.d.g.Γ, ∀ g, f (u.d.g.e (γ * g)) = f (u.d.g.e g))
    {U : Subgroup u.d.g.H} (hU : U ∈ u.d.g.𝒩) {ν : Measure U} {D : Set U} (q : SymplecticTransfer.IsQ u.d.g.Γ U ν D) {x : u.d.g.H} (hx : x ∈ CentralAtPlacePoints u v) (m : ℤ) (b : Fv E v) :
    cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ m * x * pV u v (heckeCosetRep v b)) = cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ (m - 1) * x) := by
  have := loc_cpt u hU
  obtain ⟨c', hc⟩ := conj_t v b (-m)
  have g1 : UnitaryTraceFormula.tk v 2 1 ^ (-m) * (nUp v b * UnitaryTraceFormula.tk v 2 1) = nUp v c' * UnitaryTraceFormula.tk v 2 1 ^ (-(m - 1)) := by
    rw [← hc, neg_sub, sub_eq_add_neg, add_comm, _root_.zpow_add, zpow_one]
    simp only [mul_assoc, inv_mul_cancel_left]
  have e : aH u v ^ m * x * pV u v (heckeCosetRep v b) = pV u v (nUp v c') * (aH u v ^ (m - 1) * x) := by
    rw [aH_zpow_eq_localEmbedding, aH_zpow_eq_localEmbedding]
    calc _ = pV u v (UnitaryTraceFormula.tk v 2 1 ^ (-m)) * pV u v (nUp v b * UnitaryTraceFormula.tk v 2 1) * x := by
          rw [heckeCosetRep_eq, mul_assoc, x_comm hx, mul_assoc]
      _ = pV u v (nUp v c') * pV u v (UnitaryTraceFormula.tk v 2 1 ^ (-(m - 1))) * x := by rw [← map_mul, g1, map_mul]
      _ = _ := mul_assoc _ _ _
  rw [e]
  exact constantTerm_left_invariant q hl (rad_mem u v hU c') _
theorem term_two {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {f : GiTwo E × GLTwoFiniteAdelic E → ℂ}
    (hinv : ∀ y ∈ (levelWithCentre (E := E) J).K, ∀ x : GiTwo E × GLTwoFiniteAdelic E, f (x.1, x.2 * y) = f x)
    {U : Subgroup u.d.g.H} (ν : Measure U) (D : Set U) {x : u.d.g.H} (hx : x ∈ CentralAtPlacePoints u v) (m : ℤ) :
    cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ m * x * pV u v (dLow v)) = cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ (m + 1) * x) := by
  have hc : dLow v * UnitaryTraceFormula.tk v 2 1 = UnitaryTraceFormula.tk v 2 1 * dLow v := mul_right_cancel (b := UnitaryTraceFormula.tk v 2 1) (by
    rw [dLow_t, mul_assoc (UnitaryTraceFormula.tk v 2 1), dLow_t]; exact zCen_comm v _)
  have g1 : UnitaryTraceFormula.tk v 2 1 ^ (-m) * dLow v = UnitaryTraceFormula.tk v 2 1 ^ (-(m + 1)) * zCen v := by
    rw [← dLow_t, neg_add, _root_.zpow_add, _root_.zpow_neg_one, hc]
    simp only [mul_assoc, inv_mul_cancel_left]
  have e : aH u v ^ m * x * pV u v (dLow v) = aH u v ^ (m + 1) * x * pV u v (zCen v) := by
    rw [aH_zpow_eq_localEmbedding, aH_zpow_eq_localEmbedding]
    calc _ = pV u v (UnitaryTraceFormula.tk v 2 1 ^ (-m)) * pV u v (dLow v) * x := by rw [mul_assoc, x_comm hx, mul_assoc]
      _ = pV u v (UnitaryTraceFormula.tk v 2 1 ^ (-(m + 1))) * pV u v (zCen v) * x := by rw [← map_mul, g1, map_mul]
      _ = _ := by rw [mul_assoc, ← x_comm hx, mul_assoc]
  rw [e]
  exact constantTerm_right hinv ν D (lev_Z (zCen_comm v)) _
theorem hecke_step {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {s : ℝ} {f : GiTwo E × GLTwoFiniteAdelic E → ℂ} (C : Ctx u J v s f)
    {U : Subgroup u.d.g.H} (hU : U ∈ u.d.g.𝒩) {ν : Measure U} {D : Set U} (q : SymplecticTransfer.IsQ u.d.g.Γ U ν D) {x : u.d.g.H} (hx : x ∈ CentralAtPlacePoints u v) (m : ℤ) :
    (s : ℂ) * cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ m * x) =
      (SymplecticTransfer.qv v : ℂ) * cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ (m - 1) * x) +
        cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ (m + 1) * x) := by
  have := loc_cpt u hU
  obtain ⟨R, c, h1, hid⟩ := hecke_relation_pointwise u v
  have idg := hid J s f C
  obtain ⟨-, hv, -, hC, hinv, -⟩ := C
  have key := constantTerm_finite_relation q hC.1 (s : ℂ) (aH u v ^ m * x) R (fun b => pV u v (heckeCosetRep v b)) (pV u v (dLow v)) idg
  have c' : (R.card : ℂ) = (SymplecticTransfer.qv v : ℂ) := by rw [← c]; norm_cast
  rw [key, Finset.sum_congr rfl fun b _ => term_one (J := J) hC.2.1 hU q hx m b, term_two hinv ν D hx m,
    Finset.sum_const, nsmul_eq_mul, c']
theorem x_mem (g : u.d.g.H) (Y : GLv (Fin 2) v) (hY : Y = ArithmeticGroupCohomology.localComponentGL v (e0 E (1 + 1) (u.d.g.e g).2)) : g * (pV u v Y)⁻¹ ∈ CentralAtPlacePoints u v := by
  intro y
  have eB : (u.d.g.e (g * (pV u v Y)⁻¹)).2 = (u.d.g.e g).2 * (localToFiniteAdelicHom v Y)⁻¹ := by
    rw [← map_inv, e_mul, map_inv]
  have e1 : ∀ a, e0 E (1 + 1) (localToFiniteAdelicHom v a) = ArithmeticGroupCohomology.localToAdelicGL v a := fun a => ContinuousMulEquiv.apply_symm_apply _ _
  rw [eB, locEl_eq]
  refine (e0 E (1 + 1)).injective ?_
  have e2 : e0 E (1 + 1) ((u.d.g.e g).2 * (localToFiniteAdelicHom v Y)⁻¹) = e0 E (1 + 1) (u.d.g.e g).2 * (ArithmeticGroupCohomology.localToAdelicGL v Y)⁻¹ := by
    rw [map_mul, map_inv, e1]
  rw [map_mul (e0 E (1 + 1)) (localToFiniteAdelicHom v y), map_mul (e0 E (1 + 1)) _ (localToFiniteAdelicHom v y), e1 y, e2]
  refine (comm_of (g := ArithmeticGroupCohomology.localToAdelicGL v y) (g' := e0 E (1 + 1) (u.d.g.e g).2 * (ArithmeticGroupCohomology.localToAdelicGL v Y)⁻¹) fun w => ?_).eq
  by_cases e : w = v
  · subst e
    rw [map_mul, map_inv, cmp_loc, cmp_loc, ← hY, mul_inv_cancel]
    exact Commute.one_right _
  · rw [cmp_loc_ne e]; exact Commute.one_left _
theorem cover_step {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {s : ℝ} {f : GiTwo E × GLTwoFiniteAdelic E → ℂ} (C : Ctx u J v s f)
    {U : Subgroup u.d.g.H} (hU : U ∈ u.d.g.𝒩) {ν : Measure U} {D : Set U} (q : SymplecticTransfer.IsQ u.d.g.Γ U ν D) (g : u.d.g.H) :
    ∃ x ∈ CentralAtPlacePoints u v, ∃ m : ℤ, cT (fun x => f (u.d.g.e x)) ν D g = cT (fun x => f (u.d.g.e x)) ν D (aH u v ^ m * x) := by
  have := loc_cpt u hU
  obtain ⟨-, hv, -, hC, hinv, -⟩ := C
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ArithmeticGroupCohomology.localComponentGL v (e0 E (1 + 1) (u.d.g.e g).2) := ⟨_, rfl⟩
  obtain ⟨c, i, j, κ, hκ, eY⟩ := iwasawa_decomposition_gl_two v Y
  have hX := x_mem g Y hY
  obtain ⟨X, hXe⟩ : ∃ X, X = g * (pV u v Y)⁻¹ := ⟨_, rfl⟩
  rw [← hXe] at hX
  refine ⟨X, hX, -i, ?_⟩
  have hz : localToFiniteAdelicHom v (zCen v ^ j * κ) ∈ (levelWithCentre J).K := by
    rw [map_mul, map_zpow]
    exact mul_mem (zpow_mem (lev_Z (zCen_comm v)) _) (lev_K (hv ▸ hκ))
  have hg : g = pV u v (nUp v c) * (aH u v ^ (-i) * X) * pV u v (zCen v ^ j * κ) := by
    have e1 : g = X * pV u v Y := by rw [hXe, inv_mul_cancel_right]
    rw [aH_zpow_eq_localEmbedding, neg_neg]
    calc g = X * (pV u v (nUp v c * UnitaryTraceFormula.tk v 2 1 ^ i) * pV u v (zCen v ^ j * κ)) := by
          rw [e1, eY, ← map_mul]; simp only [mul_assoc]
      _ = pV u v (nUp v c * UnitaryTraceFormula.tk v 2 1 ^ i) * X * pV u v (zCen v ^ j * κ) := by
          rw [← mul_assoc, x_comm hX]
      _ = _ := by rw [map_mul]; simp only [mul_assoc]
  conv_lhs => rw [hg]
  rw [constantTerm_right hinv ν D hz]
  exact constantTerm_left_invariant q hC.2.1 (rad_mem u v hU c) _
end main
end GLTwoLocalTorus
open GLTwoLocalTorus
theorem heckeP_holds : HeckeP := by
  intro E _ _ _ _ u J v s f C U hU ν F q x hx m
  exact hecke_step C hU q hx m
theorem coverP_holds : CoverP := by
  intro E _ _ _ _ u J v s f C U hU ν F q g
  exact cover_step C hU q g
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoArchimedeanDatum
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}
  (C : Cusps u.S u.Γ (KfTwo E) 1)

theorem rmap_mul {ν : Type} [Fintype ν] (P Q : Matrix ν ν ℝ) :
    (P * Q).map Complex.ofReal = P.map Complex.ofReal * Q.map Complex.ofReal := Matrix.map_mul (f := Complex.ofRealHom)

theorem B_apply : ∀ {n : ℕ} (M : Fin n → Matrix u.ι u.ι ℝ) (χ : Fin n → ℂ) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (x),
    (List.ofFn fun j => Aop C (M j) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) (χ j)).prod c x =
    (List.ofFn fun j => (Lam ((u.S.adp ((C.par 0).kk x.1))ᵀ * M j * u.S.adp ((C.par 0).kk x.1))).map Complex.ofReal -
      algebraMap ℂ (Matrix (Finset u.ι) (Finset u.ι) ℂ) (χ j)).prod *ᵥ c x
  | 0, M, χ, c, x => by simp
  | n + 1, M, χ, c, x => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Module.End.mul_apply, ← Matrix.mulVec_mulVec,
      ← B_apply (fun j => M j.succ) (fun j => χ j.succ) c x, Matrix.sub_mulVec, LinearMap.sub_apply, Pi.sub_apply, Aop_apply,
      Module.algebraMap_end_apply, Pi.smul_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem B_zero (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × Fin (1 + 1) × Fin (1 + 1)) {n : ℕ} (e : Fin n ≃ Finset u.ι) (z : Fin n → AutomorphicRepresentationsGL.CP E → ℂˣ)
    (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :
    (List.ofFn fun j => Aop C (TorusScalingTransposeProduct u (z j)) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι))
      (chI (mP w (e j)) (mQ w (e j)) (z j))).prod c = 0 := by
  funext x
  obtain ⟨q, hq, hk, hx⟩ := exists_parabolic_mul_compact_part (C.par 0) x.1
  obtain ⟨G₀, hG⟩ := exists_right_inverse_Ph_transpose w
  rw [B_apply]
  set k := u.S.adp ((C.par 0).kk x.1) with hkd
  set K₁ : Matrix u.ι u.ι ℂ := k.map Complex.ofReal with hK
  have hT : kᵀ.map Complex.ofReal = K₁ᵀ := rfl
  have hkt : K₁ᵀ * K₁ = 1 := by
    rw [← hT, hK, ← rmap_mul, u.S.adjointP_orthogonal _ hk]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hkt' : K₁ * K₁ᵀ = 1 := mul_eq_one_comm.1 hkt
  have hz := lam_prod_zero e (fun j => kᵀ * TorusScalingTransposeProduct u (z j) * k) (fun j => lm w (z j)) (K₁ᵀ * (FrameEntryMatrix w)ᵀ) (G₀ * K₁)
    (by rw [mul_assoc, ← mul_assoc _ G₀, hG, one_mul, hkt]) (fun j => by
      rw [rmap_mul, rmap_mul, hT, ← hK]
      calc _ = K₁ᵀ * (TorusScalingTransposeProduct u (z j)).map Complex.ofReal * (K₁ * K₁ᵀ) * (FrameEntryMatrix w)ᵀ := by simp only [mul_assoc]
        _ = K₁ᵀ * ((TorusScalingTransposeProduct u (z j)).map Complex.ofReal * (FrameEntryMatrix w)ᵀ) := by rw [hkt', mul_one, mul_assoc]
        _ = _ := by rw [Me_mul_Ph_transpose, mul_assoc])
  simp only [archCharacter_eq_prod]
  rw [hz, Matrix.zero_mulVec]
  rfl

theorem cl_sub {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {Γ : Subgroup (ArchimedeanTimesFiniteGL2 E)} {b : ArchimedeanTimesFiniteGL2 E → ℝ} (H : Lin u.S Γ L) {a a' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι}
    (s : ℂ) (h : Form u.S Γ L a) (h' : Form u.S Γ L a') (hc : ClN u.S b a) (hc' : ClN u.S b a') : ClN u.S b (a - s • a') := by
  obtain ⟨T, hT⟩ := hc
  obtain ⟨T', hT'⟩ := hc'
  refine ⟨max T T', fun x hx => ?_⟩
  rw [(H.sub h (H.smul s h').1).2, (H.smul s h').2, Pi.sub_apply, Pi.smul_apply, hT x (lt_of_le_of_lt (le_max_left _ _) hx),
    hT' x (lt_of_le_of_lt (le_max_right _ _) hx)]
  simp

variable (u) in
abbrev TorusTranslateSubScalar (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (χ : ℂ) : Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :=
  formLeftTranslation (aH E ((1, z), 1)) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) χ

theorem T_good {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} (FL : GeodesicActionProperties) (hC : u.IsCuspGL2 C) (H : Lin u.S (RationalBorelAdelicUnipotent u C) L)
    (hL : ∀ s c, Form u.S (RationalBorelAdelicUnipotent u C) L c → Form u.S (RationalBorelAdelicUnipotent u C) L (formLeftTranslation (aH E s) c))
    (hb : ∀ s, ∃ c₀ : ℝ, ∀ x, C.b 0 (aH E s * x) = C.b 0 x + c₀) (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (χ : ℂ)
    (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c) (hcl : ClN u.S (C.b 0) c) :
    Form u.S (RationalBorelAdelicUnipotent u C) L (TorusTranslateSubScalar u z χ c) ∧
    Form u.S (RationalBorelAdelicUnipotent u C) L ((Aop C (TorusScalingTransposeProduct u z) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) χ) c) ∧
    ClN u.S (C.b 0) (TorusTranslateSubScalar u z χ c) ∧
    IsExactNearCusp u.S (RationalBorelAdelicUnipotent u C) L (C.b 0) (TorusTranslateSubScalar u z χ c -
      (Aop C (TorusScalingTransposeProduct u z) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) χ) c) := by
  have hco := core C FL hC H hL hb z hc hcl
  have f1 := hL ((1, z), 1) c hc
  obtain ⟨c₀, h0⟩ := hb ((1, z), 1)
  simp only [TorusTranslateSubScalar, LinearMap.sub_apply, Module.algebraMap_end_apply]
  rw [sub_sub_sub_cancel_right]
  rw [adelicTorus_arch_eq] at f1 h0 ⊢
  exact ⟨(H.sub f1 (H.smul χ hc).1).1, (H.sub hco.1 (H.smul χ hc).1).1, cl_sub H χ f1 hc (clN_leftTranslate h0 hcl) hcl, hco.2⟩

theorem T_ex {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} (hC : u.IsCuspGL2 C) (H : Lin u.S (RationalBorelAdelicUnipotent u C) L)
    (hL : ∀ s c, Form u.S (RationalBorelAdelicUnipotent u C) L c → Form u.S (RationalBorelAdelicUnipotent u C) L (formLeftTranslation (aH E s) c))
    (hb : ∀ s, ∃ c₀ : ℝ, ∀ x, C.b 0 (aH E s * x) = C.b 0 x + c₀) (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (χ : ℂ)
    (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (hc : IsExactNearCusp u.S (RationalBorelAdelicUnipotent u C) L (C.b 0) c) :
    IsExactNearCusp u.S (RationalBorelAdelicUnipotent u C) L (C.b 0) (TorusTranslateSubScalar u z χ c) := by
  obtain ⟨γ, hγ, hn⟩ := hc
  have f1 := hL ((1, z), 1) γ hγ
  obtain ⟨c₀, h0⟩ := hb ((1, z), 1)
  obtain ⟨T₁, h1⟩ := near_leftTranslateForm h0 hn
  obtain ⟨T₂, h2⟩ := hn
  have hs := H.sub f1 (H.smul χ hγ).1
  refine ⟨_, hs.1, max T₁ T₂, fun x hx => ?_⟩
  rw [hs.2, (H.smul χ hγ).2, dExt_leftTranslate, TorusTranslateSubScalar, LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, h1 x (lt_of_le_of_lt (le_max_left _ _) hx), h2 x (lt_of_le_of_lt (le_max_right _ _) hx)]

theorem arch_main : Arch := by
  intro CA FL HB E _ _ _ _ u C hC
  have hw : Nonempty (u.ι ≃ AutomorphicRepresentationsGL.CP E × Fin (1 + 1) × Fin (1 + 1)) := ⟨Fintype.equivOfCardEq (by
    simp [u.dim, mul_comm])⟩
  obtain ⟨w⟩ := hw
  let e : Fin (Fintype.card (Finset u.ι)) ≃ Finset u.ι := (Fintype.equivFin _).symm
  refine ⟨_, fun j => mP w (e j), fun j => mQ w (e j), fun L hL z c hc hcl => ?_⟩
  have H := lin_of CA u.glTwoFiniteAdelicGroupProperty u.S (RationalBorelAdelicUnipotent u C) L
  have hb := (HB E u C hC).2
  have hlip : Lip (C.b 0) := fun Q hQ => (C.lip Q hQ).imp fun B h x q hq => h 0 x q hq
  have := (list_step H hlip
    (fun j => TorusTranslateSubScalar u (z j) (chI (mP w (e j)) (mQ w (e j)) (z j)))
    (fun j => Aop C (TorusScalingTransposeProduct u (z j)) - algebraMap ℂ _ (chI (mP w (e j)) (mQ w (e j)) (z j)))
    (fun j c hc hcl => T_good C FL hC H hL hb _ _ c hc hcl) (fun j c hc => T_ex C hC H hL hb _ _ c hc) c hc hcl).2.2
  rwa [B_zero C w e z c, sub_zero] at this
end GLTwoArchimedeanDatum
namespace GLTwoDatum
theorem arch_holds : Arch := GLTwoArchimedeanDatum.arch_main
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
open GLTwoDatum in
theorem eis2_holds : EisensteinAnnihilatorExactNearCusps :=
  eisenstein_gl2_of_reduction leftFlowCartanFormula_holds periodAverageHomotopy_holds redQ_holds cut_holds htB_holds nEx_holds partN_holds arch_holds torusHeckeOnInvariantForms_holds algH_holds
end LocallySymmetricDeRham
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConstantTermBasicForms
open GLTwoDatum GLTwoDatum.HeckeBoundaryAction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem rad_iff {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    SymplecticTransfer.Rad (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) M ↔ M 1 0 = 0 ∧ M 0 0 = 1 ∧ M 1 1 = 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0 (by simp), by simpa using h 0 0 le_rfl, by simpa using h 1 1 le_rfl⟩
  · rintro ⟨a, b, c⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all
theorem conj_mem_unipotent {R : Type} [CommRing R] (y : GL (Fin 2) R) (hy : y.val 1 0 = 0) {n : GL (Fin 2) R} (hn : n ∈ UnitriangularSubgroup₂ R) :
    y * n * y⁻¹ ∈ UnitriangularSubgroup₂ R := by
  obtain ⟨n1, n2, n3⟩ := hn
  have hd : IsUnit (y.val 0 0 * y.val 1 1) := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 y.isUnit
    rwa [Matrix.det_fin_two, hy, mul_zero, sub_zero] at this
  have ua : IsUnit (y.val 0 0) := isUnit_of_mul_isUnit_left hd
  have ud : IsUnit (y.val 1 1) := isUnit_of_mul_isUnit_right hd
  have hm : (y * n * y⁻¹).val * y.val = y.val * n.val := by
    rw [← Units.val_mul, ← Units.val_mul]; simp
  have e := fun i j => congrFun (congrFun hm i) j
  have e1 := e 1 0
  have e2 := e 0 0
  have e3 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hy, n1, n2, n3, mul_zero, add_zero, zero_mul, mul_one] at e1 e2 e3
  have m1 : (y * n * y⁻¹).val 1 0 = 0 := ua.mul_left_eq_zero.1 e1
  rw [m1, zero_mul, zero_add] at e3
  exact ⟨m1, ua.mul_right_cancel (by rw [e2, one_mul]), ud.mul_right_cancel (by rw [e3, one_mul, zero_add])⟩
theorem conj_mem_adelic_unipotent {y n : ArchimedeanTimesFiniteGL2 E} (hy : UpTri y) (hn : n ∈ AdelicUnipotentSubgroup E) : y * n * y⁻¹ ∈ AdelicUnipotentSubgroup E := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hn
  refine Subgroup.mem_prod.2 ⟨fun i _ => conj_mem_unipotent (y.1 i) (hy.1 i) (h1 i (Set.mem_univ i)), ?_⟩
  show e0 E (1 + 1) ((y * n * y⁻¹).2) ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  have e : e0 E (1 + 1) ((y * n * y⁻¹).2) = e0 E (1 + 1) y.2 * e0 E (1 + 1) n.2 * (e0 E (1 + 1) y.2)⁻¹ := by
    simp only [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv]
  rw [e]
  exact conj_mem_unipotent _ hy.2 h2
theorem eH_one_fst_apply (w : AutomorphicRepresentationsGL.GA E (Fin (1 + 1))) (i : AutomorphicRepresentationsGL.CP E) : (UnitaryTraceFormula.eH E 1 w).1 i = w.1.2 i := by
  have hw : UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E 1) i = i := Subtype.ext (by simp [UnitaryBaseChange.MatrixLatticeDatum.wI, UnitaryTraceFormula.A0, AutomorphicRepresentationsGL.coE])
  have hs : UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E 1) (N := 1 + 1) i = MonoidHom.id _ := by
    unfold UnitaryBaseChange.MatrixLatticeDatum.sw
    rw [if_pos]
    rw [hw]; rfl
  have h3 : UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E 1) i (w.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E 1) i)) = w.1.2 i := by rw [hs, hw]; rfl
  refine (UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply (A0 E 1) 1 w.1 i).trans ?_
  show (1 : GL (Fin (1 + 1)) ℂ) * UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E 1) i (w.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E 1) i)) * (1 : GL (Fin (1 + 1)) ℂ)⁻¹ = _
  rw [one_mul, inv_one, mul_one]
  exact h3
theorem memU (u : GLTwoHarmonicDatum E) {U : Subgroup u.d.g.H} (hU : U ∈ u.d.g.𝒩) (w : u.d.g.H) : w ∈ U ↔ u.d.g.e w ∈ AdelicUnipotentSubgroup E := by
  obtain ⟨c, ⟨d, hcd⟩, rfl⟩ := hU
  have c0 : c = 0 := Fin.ext (by have := d.2; have : c.val < d.val := hcd; simp; omega)
  subst c0
  have r0 : ∀ r : AutomorphicRepresentationsGL.RP E, False := fun r => absurd (IsTotallyComplex.isComplex r.1) (InfinitePlace.not_isComplex_iff_isReal.2 r.2)
  rw [AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun ⟨_, h2, h3⟩ => Subgroup.mem_prod.2 ⟨fun i _ => ?_, ?_⟩, fun h => ?_⟩
  · show (u.d.g.e w).1 i ∈ UnitriangularSubgroup₂ ℂ
    have : (u.d.g.e w).1 i = w.1.2 i := eH_one_fst_apply w i
    rw [this]
    exact (rad_iff _).1 (h2 i)
  · show e0 E (1 + 1) ((u.d.g.e w).2) ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
    have : e0 E (1 + 1) ((u.d.g.e w).2) = w.2 := ContinuousMulEquiv.apply_symm_apply _ _
    rw [this]
    exact (rad_iff _).1 h3
  · obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 h
    refine ⟨fun r => (r0 r).elim, fun i => ?_, ?_⟩
    · have : (u.d.g.e w).1 i = w.1.2 i := eH_one_fst_apply w i
      have a := h1 i (Set.mem_univ i)
      rw [this] at a
      exact (rad_iff _).2 a
    · have : e0 E (1 + 1) ((u.d.g.e w).2) = w.2 := ContinuousMulEquiv.apply_symm_apply _ _
      have a : e0 E (1 + 1) ((u.d.g.e w).2) ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := h2
      rw [this] at a
      exact (rad_iff _).2 a
end ConstantTermBasicForms
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConstantTermBasicForms
open GLTwoDatum GLTwoDatum.HeckeBoundaryAction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def frameFunctionStabiliser {X : Type} (f : ArchimedeanTimesFiniteGL2 E → X) : Subgroup (ArchimedeanTimesFiniteGL2 E) where
  carrier := {g | ∀ x, f (g * x) = f x}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by rw [mul_assoc, ha, hb]
  inv_mem' {a} ha x := by rw [← ha (a⁻¹ * x), mul_inv_cancel_left]
set_option maxHeartbeats 1000000 in
theorem ctF_proof : CtF := by
  intro cal E _ _ _ _ u C hu J hJ U hU ν F q c hF hB hP
  have := u.d.g.cnt
  have : LocallyCompactSpace U := (u.d.g.closed U hU).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨-, -, hN⟩ := nEx_holds E u C hu
  obtain ⟨-, ⟨opn, -⟩, -⟩ := hN J hJ
  obtain ⟨-, Jo, oJ, -, hJK, hχ⟩ := opn
  have ok : Ok u.S c := ⟨hF.2, Jo, oJ, fun x y j hj => by
    have := hF.1.lev ⟨j, hJK hj⟩ (x, y)
    rw [hχ j hj] at this
    simpa using this⟩
  have hi : ∀ γ ∈ u.d.g.Γ, ∀ y, c (u.d.g.e γ * y) = c y := fun γ hγ y => hF.1.inv _ ⟨γ, hγ, rfl⟩ y
  have e1 : constantTermForm u ν F c = ctG u.d.g.e ν F c := rfl
  rw [e1]
  have hG : RationalBorelAdelicUnipotent u C ≤ frameFunctionStabiliser (ctG u.d.g.e ν F c) := sup_le (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := hx.1
      have up := upperTriangular_of_mem_rationalBorel hu hx
      have up' := upperTriangular_of_mem_rationalBorel hu (inv_mem hx)
      intro y
      refine constantTerm_invariant_of_normalizes u.d.g.e q hi hb (fun w => ?_) y
      rw [memU u hU, memU u hU]
      have e2 : u.d.g.e (b⁻¹ * w * b⁻¹⁻¹) = (u.d.g.e b)⁻¹ * u.d.g.e w * ((u.d.g.e b)⁻¹)⁻¹ := by simp
      rw [e2]
      refine ⟨conj_mem_adelic_unipotent up', fun h => ?_⟩
      have e3 : u.d.g.e w = u.d.g.e b * ((u.d.g.e b)⁻¹ * u.d.g.e w * ((u.d.g.e b)⁻¹)⁻¹) * (u.d.g.e b)⁻¹ := by group
      rw [e3]
      exact conj_mem_adelic_unipotent up h)
    (fun n hn y => by
      have := constantTerm_left_invariant₂ u.d.g.e q hi ((memU u hU (u.d.g.e.symm n)).2 (by simpa using hn)) y
      simpa using this)
  refine ⟨⟨⟨constantTerm_equivariant_compact u.d.g.e q ok hF.1.eqK, fun γ hγ x => hG hγ x, fun v x => constantTerm_right_translate_eq_smul u.d.g.e (hF.1.lev v) x⟩, isSmoothForm_constantTerm u.d.g.e q ok⟩,
    constantTerm_basic u.d.g.e u.z q ok hB, fun w x => ⟨sum_dRight_constantTerm_eq_zero u.d.g.e q ok _ _ _ (fun x => (hP w x).1) x, sum_dRight_constantTerm_eq_zero u.d.g.e q ok _ _ _ (fun x => (hP w x).2) x⟩,
    fun τ x P => ?_⟩
  simp only [map_mul]
  exact (integrableOn_heck_and_integral_eq_heck_ctG u.d.g.e q ok τ _ P).2
end ConstantTermBasicForms
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
theorem ctF_holds : CtF := ConstantTermBasicForms.ctF_proof
theorem eis3Of_holds : Eis3Of := ConstantTermBasicForms.eis3Of_holds₂
end LocallySymmetricDeRham
end
section
namespace LocallySymmetricDeRham
theorem exTwo_holds : ExTwo :=
  gTwoEx_holds UnitaryBaseChange.aut eulerPoincareProperties_holds SimpleTraceFormula.cuspidalModelComparison_holds UnitaryBaseChange.arc CyclicBaseChange.Top.inn.smo CyclicBaseChange.Top.inn.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2
theorem temperedL2EigenfunctionIsCuspidal_holds : TemperedL2EigenfunctionIsCuspidal := TemperedEigenfunctionCuspidal.temperedL2EigenfunctionIsCuspidal_of_rest heckeP_holds coverP_holds sumP_holds
theorem inTwo_of (h : ArchimedeanCentralAction.ArchCoch) : InTwo :=
  ⟨deRhamInputs_holds₂, deRhamIsomorphism_holds₂, poincareLemmaSymmetricSpace_holds, res_holds, retractAcyclic_holds, injC_holds, exTwo_holds, cmp_holds, cusp2_holds, avg2_holds, temperedL2EigenfunctionIsCuspidal_holds,
    eis2_holds, rng2_holds, weightStatementGL2_holds, arch2_of_harmonic_cochain h, nonEisensteinHarmonicEigenvector_of_ph CodifferentialOrthogonal.invariant_bump_statement_holds, TwistedTraceFormula.C.deg1, TwistedTraceFormula.C.deg2, UnitaryTraceFormula.localInputs, UnitaryTraceFormula.hL0, UnitaryTraceFormula.localTraceProperties_holds,
    UnitaryBaseChange.fla⟩
theorem a2o_of (h : ArchimedeanCentralAction.ArchCoch) : DerivedPatching.A2o := classToCuspFormTransfer_holds (a2outOf_holds (inTwo_of h)) UnitaryTraceFormula.galoisAlgebraicCharacter_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
theorem a2i_of (h : ArchimedeanCentralAction.ArchCoch) : DerivedPatching.A2i := parabolicStepImplication_holds₃ (cuspFormToClassOfInputs_holds₂ (inTwo_of h)) UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
end LocallySymmetricDeRham
end
section
namespace LocallySymmetricDeRham
theorem a2outP_of (h : ArchimedeanTorusAlgebraicCharacters) : A2outP := a2outPOf_holds (inTwo_of archCoch_holds)
  (eis3Of_holds calc_holds h ctF_holds GLTwoDatum.torusHeckeOnInvariantForms_holds GLTwoDatum.algH_holds cusp2_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2) harmonicStatementGL2_holds
theorem classToCuspFormWithoutTemperedness_of (h : ArchimedeanTorusAlgebraicCharacters) : ClassToCuspFormWithoutTemperedness := classToCuspFormWithoutTemperedOfInputs_holds (a2outP_of h) UnitaryTraceFormula.galoisAlgebraicCharacter_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
end LocallySymmetricDeRham
end
section
namespace LocallySymmetricDeRham
theorem a2outP_holds : A2outP := a2outP_of archH_holds
theorem classToCuspFormWithoutTemperedness_holds : ClassToCuspFormWithoutTemperedness := classToCuspFormWithoutTemperedness_of archH_holds
end LocallySymmetricDeRham
end
