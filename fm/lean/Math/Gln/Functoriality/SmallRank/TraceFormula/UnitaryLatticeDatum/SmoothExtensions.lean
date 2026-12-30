import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.HaarSplitting
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.RapidDecay
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelSets
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.CocompactLatticeData
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.ComponentStatements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CartanBruhatDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LevelChoice
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.RegularSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.CosetIntegrals
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.WeakIntegrals
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.AdelicSplitting
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.ProductComponents
section
open scoped NumberField Matrix Topology Classical Manifold ContDiff
open NumberField MeasureTheory Matrix Filter
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
open LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
section ext
variable {G A' : Type} [TopologicalSpace G] [T2Space G] [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
theorem ext_smooth {r : G → A'} (hr : Topology.IsEmbedding r) {a : G → ℂ} (cs : HasCompactSupport a)
    (sm : ∀ x, ∃ F : A' → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, a y = F (r y)) :
    ∃ F : A' → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ y, a y = F (r y) := by
  choose F hF ev using sm
  have ex : ∀ x, ∃ O : Set A', IsOpen O ∧ r x ∈ O ∧ ∀ y, r y ∈ O → a y = F x (r y) := fun x => by
    have := ev x
    rw [hr.nhds_eq_comap, eventually_comap] at this
    obtain ⟨O, hO, Oo, hx⟩ := eventually_nhds_iff.1 this
    exact ⟨O, Oo, hx, fun y hy => hO _ hy y rfl⟩
  choose O Oo Ox hO using ex
  set s := r '' tsupport a
  have sc : IsClosed s := (cs.isCompact.image hr.continuous).isClosed
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, A') sc O Oo (by
    rintro _ ⟨x, -, rfl⟩; exact Set.mem_iUnion.2 ⟨x, Ox x⟩)
  refine ⟨fun m => ∑ᶠ i, f i m • F i m, ?_, fun y => ?_⟩
  · have := f.contMDiff_finsum_smul (n := (⊤ : ℕ∞)) (g := F) fun i x _ => (hF i).contMDiff.contMDiffAt
    exact this.contDiff
  · have e : ∀ i, f i (r y) • F i (r y) = f i (r y) • a y := fun i => by
      by_cases h : f i (r y) = 0
      · simp [h]
      · rw [hO i y (hf i (subset_tsupport _ h))]
    simp_rw [e]
    rw [← finsum_smul]
    by_cases hy : y ∈ tsupport a
    · rw [f.sum_eq_one ⟨y, hy, rfl⟩, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
end ext
section lc
variable {X Y : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
theorem clopen_btw (lg : HasCompactOpenSubgroupBasis X) {Q O : Set X} (hQ : IsCompact Q) (hO : IsOpen O) (h : Q ⊆ O) :
    ∃ U, IsClopen U ∧ Q ⊆ U ∧ U ⊆ O := by
  have ex : ∀ x ∈ Q, ∃ U, IsClopen U ∧ x ∈ U ∧ U ⊆ O := fun x hx => by
    have : (fun y => x * y) ⁻¹' O ∈ 𝓝 (1 : X) :=
      (hO.preimage (continuous_const_mul x)).mem_nhds (by simpa using h hx)
    obtain ⟨J, Jo, -, hJ⟩ := lg _ this
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' J, ?_, ?_, fun y hy => ?_⟩
    · exact (IsClopen.preimage ⟨J.isClosed_of_isOpen Jo, Jo⟩ (continuous_const_mul _))
    · simp [J.one_mem]
    · have := hJ hy
      simpa using this
  choose! U Uc Ux UO using ex
  obtain ⟨t, ht, hc⟩ := hQ.elim_nhds_subcover U fun x hx => (Uc x hx).isOpen.mem_nhds (Ux x hx)
  refine ⟨⋃ x ∈ t, U x, ?_, hc, Set.iUnion₂_subset fun x hx => UO x (ht x hx)⟩
  exact t.finite_toSet.isClopen_biUnion fun x hx => Uc x (ht x hx)
theorem lcI {U : Set X} (hU : IsClopen U) (z : ℂ) : IsLocallyConstant (U.indicator fun _ => z) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases h : x ∈ U
    · filter_upwards [hU.isOpen.mem_nhds h] with y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem h]
    · filter_upwards [hU.compl.isOpen.mem_nhds h] with y hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem h]
theorem ext_lc {Y : Type} [TopologicalSpace Y] (lg : HasCompactOpenSubgroupBasis X) {i : Y → X} (hi : Topology.IsClosedEmbedding i) {f : Y → ℂ}
    (hf : IsLocallyConstant f) (cs : HasCompactSupport f) : ∃ b : X → ℂ, IsLocallyConstant b ∧ ∀ y, b (i y) = f y := by
  set K := tsupport f
  have Kc : IsCompact K := cs
  have op : ∀ z : ℂ, IsClopen (f ⁻¹' {z}) := fun z =>
    ⟨isClosed_singleton.preimage hf.continuous, hf.isOpen_fiber z⟩
  obtain ⟨t, ht, hcov⟩ := Kc.elim_nhds_subcover (fun y => f ⁻¹' {f y}) fun y _ => (op (f y)).isOpen.mem_nhds rfl
  have ex : ∀ z : ℂ, z ≠ 0 → ∃ U, IsClopen U ∧ ∀ y, i y ∈ U ↔ f y = z := fun z hz => by
    have hP : IsCompact (f ⁻¹' {z}) := Kc.of_isClosed_subset (op z).isClosed fun y hy =>
      subset_tsupport f (by rw [Function.mem_support, show f y = z from hy]; exact hz)
    obtain ⟨O, Oo, hO⟩ := hi.isInducing.isOpen_iff.1 (op z).isOpen
    obtain ⟨U, Uc, h1, h2⟩ := clopen_btw lg (hP.image hi.continuous) Oo (by
      rintro _ ⟨y, hy, rfl⟩; rw [← hO] at hy; exact hy)
    refine ⟨U, Uc, fun y => ⟨fun h => ?_, fun h => h1 ⟨y, h, rfl⟩⟩⟩
    have : y ∈ i ⁻¹' O := h2 h
    rw [hO] at this; exact this
  choose! U Uc hU using ex
  set vals := (t.image f).filter (· ≠ 0)
  have lc : ∀ s : Finset ℂ, (∀ z ∈ s, z ≠ 0) → IsLocallyConstant fun x => ∑ z ∈ s, (U z).indicator (fun _ => z) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact IsLocallyConstant.const _
    | insert a s ha ih =>
      intro h
      have e : (fun x => ∑ z ∈ insert a s, (U z).indicator (fun _ => z) x) =
          fun x => (U a).indicator (fun _ => a) x + ∑ z ∈ s, (U z).indicator (fun _ => z) x :=
        funext fun x => Finset.sum_insert ha
      rw [e]
      exact (lcI (Uc a (h a (Finset.mem_insert_self _ _))) a).add
        (ih fun z hz => h z (Finset.mem_insert_of_mem hz))
  refine ⟨fun x => ∑ z ∈ vals, (U z).indicator (fun _ => z) x, lc _ fun z hz => (Finset.mem_filter.1 hz).2, fun y => ?_⟩
  have e : ∀ z ∈ vals, (U z).indicator (fun _ => z) (i y) = if z = f y then z else 0 := fun z hz => by
    have h0 := (Finset.mem_filter.1 hz).2
    by_cases h : z = f y
    · rw [if_pos h, Set.indicator_of_mem ((hU z h0 y).2 h.symm)]
    · rw [if_neg h, Set.indicator_of_notMem (fun c => h ((hU z h0 y).1 c).symm)]
  show ∑ z ∈ vals, (U z).indicator (fun _ => z) (i y) = f y
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  by_cases h0 : f y = 0
  · rw [if_neg fun c => by have := (Finset.mem_filter.1 c).2; exact this h0, h0]
  · have hy : y ∈ K := subset_tsupport f h0
    obtain ⟨y', hy', hm⟩ := Set.mem_iUnion₂.1 (hcov hy)
    have : f y ∈ vals := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨y', hy', (show f y = f y' from hm).symm⟩, h0⟩
    rw [if_pos this]
end lc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)}
  (c : A.I → GL (Fin (2 * n + 1)) ℂ) (hc : ∀ i, (c i).valᴴ * (c i).val = 1)
  (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val)
  {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
theorem tensor_mem_unitaryTestFunctions₂ {r : A.ArchimedeanUnitaryProduct → A'} (hr : Topology.IsEmbedding r) (L : (OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) →ₗ[ℝ] A')
    (hL : ∀ g : UnitaryLift.AdelicOddUnitary E n, r (eU c hc hS g).1 = L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) {a : A.ArchimedeanUnitaryProduct → ℂ} {f : FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) → ℂ}
    (hcs : HasCompactSupport a) (hsm : ∀ x, ∃ F : A' → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, a y = F (r y))
    (hf : IsLocallyConstantCompactSupport₂ f) (lg : HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E))) [IsTopologicalGroup (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E))]
    (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) : Set (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)))) :
    (fun x : UnitaryLift.AdelicOddUnitary E n => a (eU c hc hS x).1 * f (eU c hc hS x).2) ∈ UnitaryWhittaker.UnitaryTestFunctions (OddFormMatrix n (AdeleRingProduct E)) := by
  obtain ⟨F, hF, hF'⟩ := ext_smooth hr hcs hsm
  obtain ⟨b, hb, hb'⟩ := ext_lc lg (i := (Subtype.val : FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) → FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)))
    hcl.isClosedEmbedding_subtypeVal hf.1 hf.2
  refine Submodule.subset_span ⟨?_, F ∘ L.toContinuousLinearMap, b ∘ (AdelicUnitarySplitting.hM E n).symm,
    hF.comp L.toContinuousLinearMap.contDiff, hb.comp_continuous (AdelicUnitarySplitting.hM E n).symm.continuous, fun g => ?_⟩
  · have h0 : HasCompactSupport fun p : A.ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) => a p.1 * f p.2 :=
      HasCompactSupport.intro (hcs.isCompact.prod hf.2.isCompact) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport a
        · have h2 : p.2 ∉ tsupport f := fun h2 => hp ⟨h1, h2⟩
          rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    exact h0.comp_homeomorph (eU c hc hS).toHomeomorph
  · have e1 : (AdelicUnitarySplitting.hM E n).symm (LocalHarmonicAnalysis.FlathNumberField.pF g.1) = (eU c hc hS g).2.1 := by
      rw [ContinuousMulEquiv.symm_apply_eq]
      exact (AdelicUnitarySplitting.hM_eS_snd_eq_fS g).symm
    show _ = F (L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) * b ((AdelicUnitarySplitting.hM E n).symm (LocalHarmonicAnalysis.FlathNumberField.pF g.1))
    rw [e1, hb', ← hL, ← hF']
section smt
open UnitaryWhittaker UnitaryLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)}
  (c : A.I → GL (Fin (2 * n + 1)) ℂ) (hc : ∀ i, (c i).valᴴ * (c i).val = 1)
  (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val)
  [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))] (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n))
  {A' ι κ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] (S : Sym A.ArchimedeanUnitaryProduct A' ι κ)
theorem latticeDatum_smooth_of_isClosed (L : (OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) →ₗ[ℝ] A')
    (hL : ∀ g : UnitaryLift.AdelicOddUnitary E n, S.r (eU c hc hS g).1 = L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) (hU : UnitaryLift.Unr E) (lg : HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)))
    [IsTopologicalGroup (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E))] (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) : Set (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)))) :
    (gU c hc hS m hM hDc).SmoothedCuspFormsBounded₃ S := by
  intro a f hcs hsm hf φ hφ
  have hT := tensor_mem_unitaryTestFunctions₂ c hc hS S.emb L hL hcs hsm hf lg hcl
  have hφ' : φ ∈ SymplecticTransfer.C2 (ΓU (OddFormMatrix n (AdeleRingProduct E))) (unitaryDatumG E n).𝒩 m.μ m.D := by
    rw [← Pl.ΓG_eq, ← Pl.𝒩G_eq]; exact hφ
  have hD : SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU (OddFormMatrix n (AdeleRingProduct E))) m.D m.μ := by rw [← Pl.ΓG_eq]; exact m.fd
  obtain ⟨K2, hK2, H⟩ := (hDc m.μ m.haar).1 _ hT
  obtain ⟨Ω, c', hΩ, hcov⟩ := tSieg E (OddUnitaryIndex n) _ (unitaryDatumG E n) hU
  obtain ⟨C2, r, C20, hl2⟩ := (hDc m.μ m.haar).2.1 m.D hD K2 hK2
  obtain ⟨C, hC⟩ := H Ω c' r 0 hΩ
  refine ⟨C * (C2 * (eLpNorm φ 2 (m.μ.restrict m.D)).toReal), fun (y : UnitaryLift.AdelicOddUnitary E n) => ?_⟩
  obtain ⟨γ, hγ, t, ht⟩ := hcov y
  have aut : UnitaryWhittaker.Aut φ := ⟨hφ'.1, hφ'.2.1⟩
  have := hC φ _ (by positivity) aut (hl2 φ aut hφ'.2.2.1) hφ'.2.2.2 (γ * y) t ht
  rw [show LocalHarmonicAnalysis.CuspFormDecay.cv m.μ (fun x => a (eU c hc hS x).1 * f (eU c hc hS x).2) φ (γ * y) =
      LocalHarmonicAnalysis.CuspFormDecay.cv m.μ (fun x => a (eU c hc hS x).1 * f (eU c hc hS x).2) φ y by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, aut.2 γ hγ]] at this
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
  exact this
end smt
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE Ov Split)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace LatticeDatumSpectrum
open LocalHarmonicAnalysis SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)}
def ArchimedeanMatricesLinearMap (c : A.I → GL (Fin (2 * n + 1)) ℂ) :
    (OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E) →ₗ[ℝ] (A.I → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) where
  toFun := fun x i => (c i).val * Matrix.of (fun a b => (x ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) * ((c i)⁻¹).val
  map_add' := fun x y => by
    funext i
    have : Matrix.of (fun a b => ((x + y) ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) =
        Matrix.of (fun a b => (x ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) +
        Matrix.of (fun a b => (y ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) := by
      ext a b; rfl
    show (c i).val * Matrix.of (fun a b => ((x + y) ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) * ((c i)⁻¹).val =
      (c i).val * Matrix.of (fun a b => (x ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) * ((c i)⁻¹).val +
      (c i).val * Matrix.of (fun a b => (y ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) * ((c i)⁻¹).val
    rw [this, Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun t x => by
    funext i
    have : Matrix.of (fun a b => ((t • x) ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) =
        t • Matrix.of (fun a b => (x ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) := by
      ext a b; rfl
    show (c i).val * Matrix.of (fun a b => ((t • x) ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) * ((c i)⁻¹).val =
      t • ((c i).val * Matrix.of (fun a b => (x ((ixE n).symm a) ((ixE n).symm b)).2 (UnitaryCoefficientWeight.pl (A.φ i))) * ((c i)⁻¹).val)
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
theorem hyp_of (hEG : UnitaryWhittaker.EndGlob) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n)) (ψ : UnitaryLift.UnramifiedTraceCharacter E)
    (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) : UnitaryWhittaker.FlathDecomposition.Hyp ψ m :=
  have G := (hEG E n ψ hU hn).2 m
  have pl := G.1
  ⟨pl, G.2.2.2.1, ⟨fun v => UnitaryLift.tWh E n v _ hn (pl.2.2.2.2.2.2.1 v),
    pl.2.2.2.2.2.2.2.1.mono fun v h => (UnitaryLift.sphOne E n v _ hn (pl.2.2.2.2.2.2.1 v) h).1⟩, hM, hDc, hn⟩
end LatticeDatumSpectrum
open LocalHarmonicAnalysis SimpleTraceFormula LatticeDatumSpectrum
theorem globalUnitary_of_parts (hCF : IsotypicAlongFactors) (hCU : TestFunctionsCuspidalAlongRadicals) (hII : ArchComponentFactors) (hLP : LocalComponentOfMap) : UnitaryLatticeDatum₂ := by
  intro hSoft hTS hSCO hAP hTM hTD hEG hAdm hFLA hGS E _ _ _ n m A Z q l hU hn hα hφ hS hZ
  have hN : 0 < 2 * n + 1 := by omega
  obtain ⟨-, hstar, lgH, lgG, lgpH, lgpG, -⟩ := hSoft E (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1) A hN
  refine ⟨ConjSelfDualComponents.locallyCompactGroup_archLinear A, ConjSelfDualComponents.locallyCompactGroup_archUnitary A, ?_⟩
  intro _ ι κ δ _ _ _ _ _ _ S w hsym hr
  have hc := q.gi_unit
  have hS' : ∀ i, A.S i = (q.gi i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((q.gi i)⁻¹).val := hS
  have hM := hTM E (OddUnitaryIndex n) _ (UnitaryWhittaker.unitaryDatumG E n) hU
  have hDc := hTD E (OddUnitaryIndex n) _ (UnitaryWhittaker.unitaryDatumG E n) hU
  haveI := lgH
  haveI := lgG
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) : Set (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E))) := AdelicMatching.isClosed_unitary_of_continuous_star hstar
  have hL : ∀ g : UnitaryLift.AdelicOddUnitary E n, S.r (eU q.gi hc hS' g).1 = ArchimedeanMatricesLinearMap q.gi (LocalHarmonicAnalysis.FlathNumberField.matL g.1) := fun g => funext fun i => by
    refine (hr _ i).trans ?_
    rw [eU_fst_apply]
    rfl
  have sm : (gU q.gi hc hS' m hM hDc).SmoothedCuspFormsBounded₃ S := latticeDatum_smooth_of_isClosed q.gi hc hS' m hM hDc S (ArchimedeanMatricesLinearMap q.gi) hL hU lgpH hcl
  refine ⟨gU q.gi hc hS' m hM hDc,
    { set := unitaryTraceSetup_of_symmetricSpaceAlgebraic q hc hS' hα hφ m hM hDc l hsym
      smoothnessCondition := sm
      cusp := hCU hSoft hTS E n A Z q q.gi hc hS' m hM hDc hU hn hZ
      θ := fun _ => rfl
      finiteAdelicGroupCondition := lgpG
      comp := fun Zs hZs => ?_
      dg := fun M i I h Zs X hZs hX o D hD y hy => cochain_eq_zero_of_card_ne_degree lgpG h hZs o D hD y hy
      nv := fun M i I h Zs X hZs hX o hcc => part_ne_bot_of_harmonicCochain lgpG h hZs o hcc
      int := fun M i I h κ ψ σ0 σ 𝒲 z hT => ?_ }⟩
  · obtain ⟨X, hX, o⟩ := comp_ lgpG hZs
    exact ⟨X, hX, o, fun j => hCF E n A ι κ S _ hr sm lgpG Zs X hZs o j⟩
  · have H := hyp_of hEG hM hDc ψ m hU hn
    have hσ := hT.1
    have hg := hT.2.1
    have hco := hT.2.2.1
    obtain ⟨R, hR, hK⟩ := H.rp
    haveI := m.haar
    haveI := rinv m hM
    refine ⟨IrreducibleSubspaceOfRep q.gi hc hS' m hM hDc σ, fwd_irr hσ m.fd (Γfin hM), fun X hX o j Y hY hI lam hl =>
      hII E n m A q.gi hc hS' hM hDc lgpG hU hn hφ κ ψ σ0 σ 𝒲 z hT X hX o j Y hY hI lam hl, fun N hN hE => ⟨fun v hs w' hw => ?_, fun v hv h' => ?_⟩⟩
    · obtain ⟨j, j0, jN, jE⟩ := j_exists q.gi hc hS' m hM hDc H hσ hg hco h hN hE hR hK v (hco.1 v).1.1
      exact (hLP hSoft E n A Z q hU hn hZ R hR v (𝒲 v) (hco.1 v).1 M N j j0 jN jE).1 hs w' hw
    · obtain ⟨j, j0, jN, jE⟩ := j_exists q.gi hc hS' m hM hDc H hσ hg hco h hN hE hR hK v (hco.1 v).1.1
      exact (hLP hSoft E n A Z q hU hn hZ R hR v (𝒲 v) (hco.1 v).1 M N j j0 jN jE).2 hv h'
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary ixE)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitarySmoothExtensions
theorem rad_comm {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {wt : ι → ℤ} (h01 : ∀ a, wt a = 0 ∨ wt a = 1)
    {A B : Matrix ι ι R} (hA : SymplecticTransfer.Rad wt A) (hB : SymplecticTransfer.Rad wt B) : A * B = B * A := by
  have z : ∀ {X Y : Matrix ι ι R}, SymplecticTransfer.Rad wt X → SymplecticTransfer.Rad wt Y → (X - 1) * (Y - 1) = 0 := by
    intro X Y hX hY
    ext a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : wt a ≤ wt k
    · rw [Matrix.sub_apply X, hX a k h1, sub_self, zero_mul]
    · by_cases h2 : wt k ≤ wt b
      · rw [Matrix.sub_apply Y, hY k b h2, sub_self, mul_zero]
      · rcases h01 a with e | e <;> rcases h01 k with e' | e' <;> rcases h01 b with e'' | e'' <;> omega
  have e : A * B - B * A = (A - 1) * (B - 1) - (B - 1) * (A - 1) := by noncomm_ring
  rw [z hA hB, z hB hA, sub_self] at e
  exact sub_eq_zero.1 e
theorem locallyCompactGroup_of_isClosed {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] (U : Subgroup X)
    (hU : IsClosed (U : Set X)) : LG U :=
  have : LocallyCompactSpace U := hU.isClosedEmbedding_subtypeVal.locallyCompactSpace
  {}
theorem unimodularHaar_of_comm {T : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] (hc : ∀ a b : T, a * b = b * a)
    (ν : Measure T) [ν.IsHaarMeasure] : IsTwoSidedHaarMeasure ν := by
  have : ν.IsMulRightInvariant := ⟨fun g => by
    have e : (fun x => x * g) = (fun x => g * x) := funext fun x => hc x g
    rw [e]; exact map_mul_left_eq_self ν g⟩
  exact LatticeDatumSpectrum.unimodularHaar_of_isMulRightInvariant ν
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem maximalParabolicWeight_le_of_borelWeight_le (j : ℕ) (hj : j ≤ n) (a b : UnitaryLift.OddUnitaryIndex n) (h : UnitaryLift.wG (SymplecticTransfer.wtB n) a ≤ UnitaryLift.wG (SymplecticTransfer.wtB n) b) :
    UnitaryLift.wG (SymplecticTransfer.maximalParabolicWeight n j) a ≤ UnitaryLift.wG (SymplecticTransfer.maximalParabolicWeight n j) b := by
  rw [UnitaryLift.borelWeight_eq_sub_indexEquiv, UnitaryLift.borelWeight_eq_sub_indexEquiv] at h
  rw [UnitaryLift.S0.wG_wtQ_apply j hj, UnitaryLift.S0.wG_wtQ_apply j hj]
  have : (ixE n b : ℕ) ≤ ixE n a := by omega
  split_ifs <;> omega
variable {v : V E} (w : Ov v) (hs : Split v)
def singlePlaceEmbeddingHom : GL (Fin (2 * n + 1)) (Fv E w.1) →* UnitaryLift.AdelicOddUnitary E n :=
  (UnitaryWhittaker.Pl.localGroupEmbeddingHom v).comp (UnitaryLift.splitPlaceGLEquiv hs w).symm.toMulEquiv.toMonoidHom
theorem pV_jT_self (t) : UnitaryLift.pV v (singlePlaceEmbeddingHom (n := n) w hs t) = (UnitaryLift.splitPlaceGLEquiv hs w).symm t := UnitaryWhittaker.Pl.pV_localGroupEmbeddingHom v _
theorem pV_jT_of_ne {v' : V E} (h : v' ≠ v) (t) : UnitaryLift.pV v' (singlePlaceEmbeddingHom (n := n) w hs t) = 1 := UnitaryWhittaker.Pl.pV_localGroupEmbeddingHom_of_ne h _
theorem pC_jT_apply (u : AutomorphicRepresentationsGL.CP E) (t) : UnitaryLift.archimedeanProjection u (singlePlaceEmbeddingHom (n := n) w hs t) = 1 := UnitaryWhittaker.Pl.pC_localGroupEmbeddingHom v u _
theorem jVh_closed : Topology.IsClosedEmbedding (UnitaryWhittaker.Pl.localGroupEmbeddingHom (E := E) (n := n) v) :=
  Function.LeftInverse.isClosedEmbedding (f := UnitaryLift.pV v) (fun g => UnitaryWhittaker.Pl.pV_localGroupEmbeddingHom v g) (UnitaryWhittaker.Pl.continuous_localProjection₃ v) (UnitaryWhittaker.Pl.jVh_cont v)
theorem isClosedEmbedding_jT : Topology.IsClosedEmbedding (singlePlaceEmbeddingHom (n := n) w hs) :=
  (jVh_closed (E := E) (n := n) (v := v)).comp (UnitaryLift.splitPlaceGLEquiv hs w).symm.toHomeomorph.isClosedEmbedding
theorem jT_mem_radical_of_mem_Nc {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) {t : GL (Fin (2 * n + 1)) (Fv E w.1)}
    (ht : t ∈ MaximalUnipotentRadical w.1 (⟨j - 1, by omega⟩ : Fin (2 * n + 1))) : singlePlaceEmbeddingHom (n := n) w hs t ∈ UnitaryLift.UQ n j (AdeleRingProduct E) := by
  refine UnitaryConverseTheorem.CosetIntegralVanishing.localGroupEmbeddingHom_mem_radical v j ((UnitaryLift.toGL_rad w (UnitaryLift.wG_wtQ_sw_eq_neg j)).1 ?_)
  show SymplecticTransfer.Rad _ (UnitaryLift.splitPlaceGLEquiv hs w ((UnitaryLift.splitPlaceGLEquiv hs w).symm t)).val
  rw [ContinuousMulEquiv.apply_symm_apply]
  intro p q hpq
  refine SymplecticTransfer.mem_unipotentRadicalGL.1 ht p q ?_
  simp only [Function.comp, UnitaryLift.S0.wG_wtQ_apply j h2, Equiv.apply_symm_apply] at hpq
  simp only [Fin.le_def]
  split_ifs at hpq ⊢ <;> omega
theorem unipotentColumn_mul_comm (c : Fin (2 * n + 1)) (a b : MaximalUnipotentRadical w.1 c) : a * b = b * a := by
  refine Subtype.ext (Units.ext ?_)
  exact rad_comm (wt := fun a => if a ≤ c then 1 else 0) (fun x => by by_cases h : x ≤ c <;> simp [h]) (SymplecticTransfer.mem_unipotentRadicalGL.1 a.2) (SymplecticTransfer.mem_unipotentRadicalGL.1 b.2)
theorem core {φ : UnitaryLift.AdelicOddUnitary E n → ℂ} (hφ : Continuous φ) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n))
    (hin : ∀ c : Fin (2 * n + 1), (∃ b, c < b) → ∀ (ν : Measure (MaximalUnipotentRadical w.1 c)), ν.IsHaarMeasure → ∀ X Y,
      ∫ t, φ (X * singlePlaceEmbeddingHom (n := n) w hs t.1 * Y) ∂ν = 0) : CuspFn (UnitaryLift.𝒩G E n) φ := by
  intro U hU ν hν x y
  obtain ⟨j, h1, h2, rfl⟩ := hU
  let c₀ : Fin (2 * n + 1) := ⟨j - 1, by omega⟩
  have Uc : IsClosed (UnitaryLift.UQ n j (AdeleRingProduct E) : Set (UnitaryLift.AdelicOddUnitary E n)) := LatticeDatumSpectrum.closedN _ ⟨j, h1, h2, rfl⟩
  have lU : LG (UnitaryLift.UQ n j (AdeleRingProduct E)) := locallyCompactGroup_of_isClosed _ Uc
  have lT : LG (MaximalUnipotentRadical w.1 c₀) := by
    have : LG (AutomorphicComparison.GLv (Fin (2 * n + 1)) w.1) := SimpleTraceFormula.Soft.locallyCompactGroup_localGL w.1
    exact locallyCompactGroup_of_isClosed _ (SymplecticTransfer.isClosed_unipotentRadicalGL _)
  have hR : ν.IsMulRightInvariant := (hM.2.2.2.2 (UnitaryLift.wG (SymplecticTransfer.maximalParabolicWeight n j)) (fun i => UnitaryLift.wG_wtQ_sw_eq_neg j i)
    (fun a b h => maximalParabolicWeight_le_of_borelWeight_le j h2 a b h)).2 ν hν
  have : IsTwoSidedHaarMeasure ν := LatticeDatumSpectrum.unimodularHaar_of_isMulRightInvariant ν
  let ν' : Measure (MaximalUnipotentRadical w.1 c₀) := Measure.haar
  have : ν'.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (MaximalUnipotentRadical w.1 c₀)).IsHaarMeasure
  have : IsTwoSidedHaarMeasure ν' := unimodularHaar_of_comm (unipotentColumn_mul_comm w c₀) ν'
  let i : MaximalUnipotentRadical w.1 c₀ →* UnitaryLift.UQ n j (AdeleRingProduct E) := ((singlePlaceEmbeddingHom (n := n) w hs).comp (MaximalUnipotentRadical w.1 c₀).subtype).codRestrict _
    fun t => jT_mem_radical_of_mem_Nc w hs h1 h2 t.2
  have hi : Topology.IsClosedEmbedding i := by
    have e : Topology.IsClosedEmbedding (Subtype.val ∘ i) :=
      (isClosedEmbedding_jT w hs).comp (SymplecticTransfer.isClosed_unipotentRadicalGL _).isClosedEmbedding_subtypeVal
    exact (Topology.IsClosedEmbedding.of_comp_iff Uc.isClosedEmbedding_subtypeVal).1 e
  obtain ⟨-, -, -, -, h5, -⟩ := SimpleTraceFormula.qm' _ _ ν' ν i hi
  let f : UnitaryLift.UQ n j (AdeleRingProduct E) → ℂ := fun u => φ (x * u.1 * y)
  have mf : Measurable f :=
    (hφ.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).measurable
  by_cases hI : Integrable f ν
  · show ∫ u, f u ∂ν = 0
    rw [← (h5 f mf hI).2]
    have z : ∀ u : UnitaryLift.UQ n j (AdeleRingProduct E), ∫ t, f (i t * u) ∂ν' = 0 := fun u => by
      have := hin c₀ ⟨⟨j, by omega⟩, by show j - 1 < j; omega⟩ ν' inferInstance x (u.1 * y)
      simpa only [f, i, mul_assoc, Subgroup.coe_mul, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype] using this
    simp [z]
  · exact integral_undef hI
end UnitaryBaseChange.UnitarySmoothExtensions
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary ixE)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitarySmoothExtensions
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {Z : Fr E n (MatrixAlgebraWithInvolution₂ n E)}
theorem frame_finitePart_component_eq_toGL (hZ : ∀ v hv x, (Z.pr v hv x).val.m = (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v)) {v : V E}
    (hv : ∀ u ∈ v.1, u ∉ Z.SB) (u : Ov v) (y : UnitaryLift.AdelicOddUnitary E n) :
    Z.gl (hv u.1 u.2) (prW u.1 (AdelicUnitarySplitting.eS E n y).2.1) = UnitaryLift.toGL u (UnitaryLift.pV v y) := by
  have e : MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AdelicUnitarySplitting.eS E n y).2.1.1 = (UnitaryLift.mat y).map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    congrArg Units.val (AdelicUnitarySplitting.hM_eS_snd_eq_fS y)
  have e2 : (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AdelicUnitarySplitting.eS E n y).2.1.1).map (UnitaryLift.prf v) = (UnitaryLift.pV v y).1.val := by
    rw [e, Matrix.map_map]; rfl
  refine Units.ext ?_
  rw [RegularElementLinearAlgebra.gl_val, ← Z.pr_eq v hv u, hZ, e2]
  ext a b
  rfl
variable {v : V E} (w : Ov v) (hs : Split v) (hZ : ∀ v hv x, (Z.pr v hv x).val.m = (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v))
  (hn : ∀ u, u ∉ Z.SB)
include hZ hn in
theorem placeProj_adelicSplitting_of_not_mem {u : Pl E} (hu : u ∉ v.1) (t) : prW u (AdelicUnitarySplitting.eS E n (singlePlaceEmbeddingHom (n := n) w hs t)).2.1 = 1 := by
  have h : Z.gl (hn u) (prW u (AdelicUnitarySplitting.eS E n (singlePlaceEmbeddingHom (n := n) w hs t)).2.1) = UnitaryLift.toGL (UnitaryLift.atO u) (UnitaryLift.pV (UnitaryLift.orb u) (singlePlaceEmbeddingHom (n := n) w hs t)) :=
    frame_finitePart_component_eq_toGL hZ (v := UnitaryLift.orb u) (fun u _ => hn u) (UnitaryLift.atO u) _
  have ne : UnitaryLift.orb u ≠ v := fun e => hu (e ▸ (UnitaryLift.atO u).2)
  rw [pV_jT_of_ne w hs ne, map_one] at h
  rw [← RegularElementLinearAlgebra.ai_gl_eq_self Z (hn u) (prW u _), h]
  exact map_one (RegularElementLinearAlgebra.ai Z (hn u))
include hZ hn in
theorem placeProj_adelicSplitting_self (t) : prW w.1 (AdelicUnitarySplitting.eS E n (singlePlaceEmbeddingHom (n := n) w hs t)).2.1 = RegularElementLinearAlgebra.ai Z (hn w.1) t := by
  have h : Z.gl (hn w.1) (prW w.1 (AdelicUnitarySplitting.eS E n (singlePlaceEmbeddingHom (n := n) w hs t)).2.1) = UnitaryLift.toGL w (UnitaryLift.pV v (singlePlaceEmbeddingHom (n := n) w hs t)) :=
    frame_finitePart_component_eq_toGL hZ (fun u _ => hn u) w _
  rw [pV_jT_self, ← UnitaryLift.splitPlaceGLEquiv_apply hs, ContinuousMulEquiv.apply_symm_apply] at h
  rw [← RegularElementLinearAlgebra.ai_gl_eq_self Z (hn w.1) (prW w.1 _), h]
variable {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)
include hZ hn in
theorem inner (hv1 : ∀ u ∈ v.1, u = w.1 ∨ u = cP w.1) (cu : τ.Cusp w.1) (c : Fin (2 * n + 1)) (hb : ∃ b, c < b)
    (ν : Measure (MaximalUnipotentRadical w.1 c)) (hν : ν.IsHaarMeasure) (b : ℂ) (G1 G2 : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    ∫ t, b * τ.f (G1 * (AdelicUnitarySplitting.eS E n (singlePlaceEmbeddingHom (n := n) w hs t.1)).2.1 * G2) ∂ν = 0 := by
  have wW := cu.1
  have hw : cP w.1 ≠ w.1 := (W.spec w.1).2 (.inl wW)
  have fix : ∀ u, cP u = u → u ∉ v.1 := fun u e hu => by
    rcases hv1 u hu with r | r
    · exact hw (r ▸ e)
    · rw [r] at e
      exact hw ((AutomorphyLiftingStatement.cPl_cPl w.1).symm.trans e).symm
  have key : ∀ t : GL (Fin (2 * n + 1)) (Fv E w.1), τ.f (G1 * (AdelicUnitarySplitting.eS E n (singlePlaceEmbeddingHom (n := n) w hs t)).2.1 * G2) =
      if ∀ v' (hv' : ¬ Split v'), Z.prI hv' (G1 * G2) ∈ DoubleCosetSet₃ (L.Jv v' ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (τ.t v')) then
        τ.F (G1 * RegularElementLinearAlgebra.localGLInclusion Z (hn w.1) t * G2) else 0 := fun t => by
    unfold LevelTestFunction.f
    refine if_congr (forall_congr' fun v' => forall_congr' fun hv' => ?_) ?_ rfl
    · rw [RegularElementLinearAlgebra.inertProjection_congr Z hv' (y := G1 * G2) fun u e => by
        simp only [map_mul, placeProj_adelicSplitting_of_not_mem w hs hZ hn (fix u e), mul_one]]
    · refine τ.dep _ _ fun u hu => ?_
      by_cases e : u = w.1
      · subst e
        simp only [map_mul, placeProj_adelicSplitting_self w hs hZ hn, RegularElementLinearAlgebra.placeProj_localGLInclusion]
      · have hu' : u ∉ v.1 := fun m => by
          rcases hv1 u m with r | r
          · exact e r
          · exact W.disj w.1 wW (show cP w.1 ∈ W.W from r ▸ hu)
        simp only [map_mul, placeProj_adelicSplitting_of_not_mem w hs hZ hn hu', RegularElementLinearAlgebra.placeProj_localGLInclusion_of_ne Z (hn w.1) _ e]
  simp only [key]
  by_cases hP : ∀ v' (hv' : ¬ Split v'), Z.prI hv' (G1 * G2) ∈ DoubleCosetSet₃ (L.Jv v' ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (τ.t v'))
  · simp only [if_pos hP]
    rw [integral_const_mul]
    have := RegularElementLinearAlgebra.F_cusp (hn w.1) τ cu G1 G2 c hb ν hν 1 1
    simp only [one_mul, mul_one] at this
    rw [this, mul_zero]
  · simp only [if_neg hP, mul_zero, integral_zero]
end UnitaryBaseChange.UnitarySmoothExtensions
namespace UnitaryBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem UnitarySmoothExtensions.cusp_at {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)} {Z : Fr E n (MatrixAlgebraWithInvolution₂ n E)} (c : A.I → GL (Fin (2 * n + 1)) ℂ)
    (hc : ∀ i, (c i).valᴴ * (c i).val = 1) (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (UnitaryLift.OddFormMatrix n ℂ) * ((c i)⁻¹).val)
    [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))] (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n))
    (hZ : ∀ v hv x, (Z.pr v hv x).val.m = (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v)) (hn : ∀ u, u ∉ Z.SB)
    {a : A.ArchimedeanUnitaryProduct → ℂ} (ac : Continuous a) {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W) {v : V E} (w : Ov v) (hs : Split v)
    (hv1 : ∀ u ∈ v.1, u = w.1 ∨ u = cP w.1) (cu : τ.Cusp w.1) :
    CuspFn (LatticeDatumSpectrum.gU c hc hS m hM hDc).𝒩 ((LatticeDatumSpectrum.gU c hc hS m hM hDc).tensorTestFunction₂ a fun x => τ.f x.1) := by
  have lcf : IsLocallyConstant (fun g : FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) => τ.f g.1) :=
    AdelicMatching.lc_of_right (K := L.U) ((AdelicMatching.level_isOpen_and_isCompact L).1.preimage continuous_subtype_val) fun k hk x => ((AdelicMatching.biU τ) k hk x).2
  let e := LatticeDatumSpectrum.eU c hc hS
  let φ : UnitaryLift.AdelicOddUnitary E n → ℂ := fun x => a (e x).1 * τ.f (e x).2.1
  have hφ : Continuous φ := (ac.comp (continuous_fst.comp e.continuous)).mul
    (lcf.continuous.comp (continuous_snd.comp e.continuous))
  refine UnitarySmoothExtensions.core (φ := φ) w hs hφ hM fun c' hb ν hν X Y => ?_
  have e1 : ∀ t : MaximalUnipotentRadical w.1 c', φ (X * UnitarySmoothExtensions.singlePlaceEmbeddingHom (n := n) w hs t.1 * Y) =
      a ((e X).1 * (e Y).1) * τ.f ((e X).2.1 * (AdelicUnitarySplitting.eS E n (UnitarySmoothExtensions.singlePlaceEmbeddingHom (n := n) w hs t.1)).2.1 * (e Y).2.1) := fun t => by
    set J := UnitarySmoothExtensions.singlePlaceEmbeddingHom (n := n) w hs t.1 with hJ
    have f1 : (e J).1 = 1 := by
      have : (AdelicUnitarySplitting.eS E n J).1 = 1 := funext fun u => (AdelicUnitarySplitting.eS_fst_eq_pC J u).trans (UnitarySmoothExtensions.pC_jT_apply w hs u _)
      show LatticeDatumSpectrum.archimedeanProductEquiv c hc hS (AdelicUnitarySplitting.eS E n J).1 = 1
      rw [this, map_one]
    show a (e (X * J * Y)).1 * τ.f (e (X * J * Y)).2.1 = _
    rw [map_mul, map_mul, Prod.fst_mul, Prod.fst_mul, f1, mul_one]
    rfl
  simp only [e1]
  exact UnitarySmoothExtensions.inner w hs hZ hn τ hv1 cu c' hb ν hν _ _ _
theorem cuspidal_unitary : TestFunctionsCuspidalAlongRadicals := by
  intro hSoft hSF E _ _ _ n A Z q c hc hS _ _ m hM hDc hU hn hZ a ac as W u c' L τ ok hne
  obtain ⟨w₀, hw₀⟩ := hne
  have cu := ok.2 w₀ hw₀
  exact UnitarySmoothExtensions.cusp_at c hc hS m hM hDc hZ (fun u => by rw [q.SB]; simp) ac τ (UnitaryLift.atO w₀)
    ((UnitaryLift.split_orb w₀).2 ((W.spec w₀).2 (.inl cu.1))) (fun u hu => by
      have h : u = w₀ ∨ u = cP w₀ := by simpa [UnitaryLift.orb] using hu
      exact h) cu
end UnitaryBaseChange

end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE Ov Split)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace LocalComponentExtension
open LocalHarmonicAnalysis SimpleTraceFormula LatticeDatumSpectrum
section good
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
theorem good_comp {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ H Y} (h : SymplecticTransfer.Smooth π ∧ SymplecticTransfer.Irred π)
    (f : G →* H) (hc : Continuous f) (hs : Function.Surjective f) :
    SymplecticTransfer.Smooth (π.comp f) ∧ SymplecticTransfer.Irred (π.comp f) :=
  ⟨fun y => (h.1 y).preimage hc, h.2.1, fun W hW => h.2.2 W fun s y hy => by
    obtain ⟨g, rfl⟩ := hs s
    exact hW g y hy⟩
end good
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem finiteAdelicToUnitaryHom_eq_eFin (h : UnitaryLift.FiniteAdelicSubgroup E n) : finiteAdelicToUnitaryHom E n h = AdelicUnitarySplitting.eFin E n h :=
  Subtype.ext ((AdelicUnitarySplitting.hM E n).injective (by
    rw [AdelicUnitarySplitting.hM_eFin_eq_fS]
    exact AdelicUnitarySplitting.hM_eS_snd_eq_fS h.1))

theorem finiteAdelicToUnitaryHom_eFin_symm (g : FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E)) : finiteAdelicToUnitaryHom E n ((AdelicUnitarySplitting.eFin E n).symm g) = g := by
  rw [finiteAdelicToUnitaryHom_eq_eFin]
  exact (AdelicUnitarySplitting.eFin E n).apply_symm_apply g

theorem gl_ext {v : V E} {x y : UnitaryLift.LocalOddUnitary n v} (h : ∀ w : Ov v, UnitaryLift.toGL w x = UnitaryLift.toGL w y) : x = y := by
  refine Subtype.ext (Units.ext (Matrix.ext fun a b => UnitaryLift.localAlgebra_ext fun w => ?_))
  have := congrArg (fun t : GL (Fin (2 * n + 1)) _ => t.val (ixE n a) (ixE n b)) (h w)
  simpa only [UnitaryLift.toGL_apply_indexEquiv] using this

variable {Z : Fr E n (MatrixAlgebraWithInvolution₂ n E)}
  (hZ : ∀ v hv x, (Z.pr v hv x).val.m = (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v))
include hZ

theorem pr_finiteAdelicToUnitaryHom (v : V E) (hv : ∀ w ∈ v.1, w ∉ Z.SB) (h : UnitaryLift.FiniteAdelicSubgroup E n) : (Z.pr v hv (finiteAdelicToUnitaryHom E n h).1).val.m = (UnitaryLift.pV v h.1).1.val := by
  have e : MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (finiteAdelicToUnitaryHom E n h).1.val = (UnitaryLift.mat h.1).map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    congrArg Units.val (AdelicUnitarySplitting.hM_eS_snd_eq_fS h.1)
  rw [hZ, e, Matrix.map_map]
  rfl

theorem toGL_eq_frame_finiteAdelicToUnitaryHom (v : V E) (hv : ∀ w ∈ v.1, w ∉ Z.SB) (w : Ov v) (h : UnitaryLift.FiniteAdelicSubgroup E n) :
    UnitaryLift.toGL w (UnitaryLift.pV v h.1) = Z.gl (hv _ w.2) (prW w.1 (finiteAdelicToUnitaryHom E n h).1) := Units.ext (by
  have := Z.pr_eq v hv w (finiteAdelicToUnitaryHom E n h).1
  rw [pr_finiteAdelicToUnitaryHom hZ] at this
  exact this)

theorem core (hS : Z.SB = ∅) {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => UnitaryLift.LocalOddUnitary n v) (UnitaryLift.FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = UnitaryLift.pV v h.1)
    {v : V E} {g : FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E)} {s : UnitaryLift.LocalOddUnitary n v} (h1 : ∀ u ∉ v.1, prW u g.1 = 1)
    (h2 : UnitaryLift.pV v ((AdelicUnitarySplitting.eFin E n).symm g).1 = s) : finiteAdelicToUnitaryHom E n (R.emb v s) = g := by
  have hn : ∀ (v' : V E), ∀ u ∈ v'.1, u ∉ Z.SB := fun v' u _ => by simp [hS]
  have : (AdelicUnitarySplitting.eFin E n).symm g = R.emb v s := R.ext _ _ fun v' => by
    by_cases e : v' = v
    · subst e
      rw [R.ev_emb, hR, h2]
    · rw [R.ev_ne v v' s e, hR]
      refine gl_ext fun w => ?_
      have hw : w.1 ∉ v.1 := fun hw => e ((UnitaryLift.orb_val w).symm.trans (UnitaryLift.orb_val ⟨w.1, hw⟩))
      rw [toGL_eq_frame_finiteAdelicToUnitaryHom hZ v' (hn v') w, finiteAdelicToUnitaryHom_eFin_symm, h1 _ hw, map_one, map_one]
  rw [← this, finiteAdelicToUnitaryHom_eFin_symm]

end LocalComponentExtension
open LocalComponentExtension
theorem localComponent_of_map : LocalComponentOfMap := by
  intro _ E _ _ _ n A Z q _ _ hZ R hR v 𝒲 hI M N j j0 jN hj
  have hG : SymplecticTransfer.Smooth (AutomorphicComparison.invariantSubrepresentation 𝒲 hI.1).π ∧ SymplecticTransfer.Irred (AutomorphicComparison.invariantSubrepresentation 𝒲 hI.1).π :=
    AutomorphicComparison.good_sub hI.1 hI.2.2.1 hI.2.1 hI.2.2.2.1
  have hn : ∀ (v' : V E), ∀ u ∈ v'.1, u ∉ Z.SB := fun v' u _ => by simp [q.SB]
  refine ⟨fun hs w hw => ?_, fun hv h => ?_⟩
  · let ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (AdelicSymplecticBasics.Fv E w.1)) :=
      ⟨𝒲, (AutomorphicComparison.invariantSubrepresentation 𝒲 hI.1).π.comp (UnitaryLift.splitPlaceGLEquiv hs w).symm.toMulEquiv.toMonoidHom⟩
    have h1 := good_comp hG (UnitaryLift.splitPlaceGLEquiv hs w).symm.toMulEquiv.toMonoidHom (UnitaryLift.splitPlaceGLEquiv hs w).symm.continuous
      (UnitaryLift.splitPlaceGLEquiv hs w).symm.surjective
    have h2 := good_comp h1 (Z.gl hw) (RegularElementLinearAlgebra.gl_cont Z hw) fun s => ⟨RegularElementLinearAlgebra.ai Z hw s, RegularElementLinearAlgebra.frame_frameSection Z hw s⟩
    refine ⟨ρ, ⟨𝒲.subtype, Subtype.val_injective, Submodule.range_subtype _, fun g y => ?_⟩, h2.1, h2.2, j, j0, jN, fun g hg y => ?_⟩
    · show SymplecticTransfer.rt ((UnitaryLift.splitPlaceGLEquiv hs w).symm (UnitaryLift.toGL w g)) y.1 = SymplecticTransfer.rt g y.1
      rw [← UnitaryLift.splitPlaceGLEquiv_apply hs, ContinuousMulEquiv.symm_apply_apply]
    · have e := core hZ q.SB hR (v := v) (g := g) (s := (UnitaryLift.splitPlaceGLEquiv hs w).symm (Z.gl hw (prW w.1 g.1)))
        (fun u hu => hg u (fun e => hu (e ▸ w.2)) fun e => hu (by
          have : UnitaryLift.orb u = v := by rw [e, UnitaryLift.orbit_conjPlace₂, UnitaryLift.orb_val]
          rw [← this]
          simp [UnitaryLift.orb])) (by
          rw [ContinuousMulEquiv.eq_symm_apply, UnitaryLift.splitPlaceGLEquiv_apply]
          have := toGL_eq_frame_finiteAdelicToUnitaryHom hZ v (hn v) w ((AdelicUnitarySplitting.eFin E n).symm g)
          rwa [finiteAdelicToUnitaryHom_eFin_symm] at this)
      have e2 := hj ((UnitaryLift.splitPlaceGLEquiv hs w).symm (Z.gl hw (prW w.1 g.1))) y
      rw [e] at e2
      exact e2
  · have h2 : SymplecticTransfer.Smooth (AutomorphicComparison.invariantSubrepresentation 𝒲 h).π ∧ SymplecticTransfer.Irred (AutomorphicComparison.invariantSubrepresentation 𝒲 h).π := hG
    refine ⟨h2.1, h2.2, j, j0, jN, fun g s h1 h3 y => ?_⟩
    have e := core hZ q.SB hR (v := v) (g := g) (s := s) h1 (by
      have e1 := pr_finiteAdelicToUnitaryHom hZ v (Z.nS hv) ((AdelicUnitarySplitting.eFin E n).symm g)
      rw [finiteAdelicToUnitaryHom_eFin_symm] at e1
      refine Subtype.ext (Units.ext ?_)
      rw [← e1]
      show (Z.prI hv g.1).val.m = _
      rw [h3]
      rfl)
    have e2 := hj s y
    rw [e] at e2
    exact e2
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE)
open SymplecticTransfer
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ArchFactorIntertwining
open UnitaryBaseChange.LatticeDatumSpectrum
def pull {H K : Type} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K] (σ : URep H) (f : K ≃ₜ* H) : URep K where
  E := σ.E
  ρ := σ.ρ.comp f.toMulEquiv.toMonoidHom
  cont x := (σ.cont x).comp f.continuous
  nontriv := σ.nontriv
  irr W hW h := σ.irr W hW fun g x hx => by
    have := h (f.symm g) x hx
    have e : f (f.symm g) = g := f.apply_symm_apply g
    rw [← e]
    exact this
theorem powerSum_reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] (ε : ι ≃ ι') (lam : ι' → ℂ) (k : ℕ) :
    UnitaryWhittaker.pp lam k = UnitaryWhittaker.pp (fun t => lam (ε t)) k := by
  simp only [UnitaryWhittaker.pp]
  rw [Fintype.card_congr ε]
  rw [← Equiv.prod_comp ε]
section cm
variable {n : ℕ} {c : GL (Fin (2 * n + 1)) ℂ} (hc : c.valᴴ * c.val = 1) {S : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ}
  (hS : S = c.val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * (c⁻¹).val)
include hc hS
theorem cM_unit (x : UnitaryLift.RealOddUnitary n) : UnitaryWhittaker.mat (cM hc hS x) * (UnitaryWhittaker.mat (cM hc hS x))ᴴ = 1 ↔ UnitaryWhittaker.mat x * (UnitaryWhittaker.mat x)ᴴ = 1 := by
  have h1 : (c⁻¹).val * c.val = 1 := c.inv_val
  have h2 : c.val * (c⁻¹).val = 1 := c.val_inv
  have e1 : c.valᴴ = (c⁻¹).val := by
    calc c.valᴴ = c.valᴴ * (c.val * (c⁻¹).val) := by rw [h2, Matrix.mul_one]
      _ = (c⁻¹).val := by rw [← Matrix.mul_assoc, hc, Matrix.one_mul]
  have e2 : (c⁻¹).valᴴ = c.val := by rw [← e1, conjTranspose_conjTranspose]
  have hv : UnitaryWhittaker.mat (cM hc hS x) = c.val * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x) * (c⁻¹).val := rfl
  have hR : (MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x))ᴴ = MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x)ᴴ := by
    simp only [MatrixAlgebraFrames.Rx, Matrix.coe_reindexAlgEquiv, Matrix.conjTranspose_reindex]
  have key : UnitaryWhittaker.mat (cM hc hS x) * (UnitaryWhittaker.mat (cM hc hS x))ᴴ = c.val * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x * (UnitaryWhittaker.mat x)ᴴ) * (c⁻¹).val := by
    rw [hv, conjTranspose_mul, conjTranspose_mul, e1, e2, hR, map_mul]
    calc _ = c.val * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x) * ((c⁻¹).val * c.val) * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x)ᴴ * (c⁻¹).val := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [key]
  constructor
  · intro h
    have h3 : (c⁻¹).val * (c.val * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x * (UnitaryWhittaker.mat x)ᴴ) * (c⁻¹).val) * c.val = (c⁻¹).val * 1 * c.val := by rw [h]
    have h4 : MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x * (UnitaryWhittaker.mat x)ᴴ) = 1 := by
      calc _ = ((c⁻¹).val * c.val) * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x * (UnitaryWhittaker.mat x)ᴴ) * ((c⁻¹).val * c.val) := by
            rw [h1, Matrix.one_mul, Matrix.mul_one]
        _ = (c⁻¹).val * 1 * c.val := by rw [← h3]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_one, h1]
    exact (MatrixAlgebraFrames.Rx n ℂ).injective (h4.trans (map_one _).symm)
  · intro h
    rw [h, map_one, Matrix.mul_one, h2]
theorem mat_symm (g : UnitaryWhittaker.UC S) : UnitaryWhittaker.mat ((cM hc hS).symm g) = Th (ixE n) c (UnitaryWhittaker.mat g) := by
  obtain ⟨x, rfl⟩ := (cM hc hS).surjective g
  have h1 : (c⁻¹).val * c.val = 1 := c.inv_val
  have hv : UnitaryWhittaker.mat (cM hc hS x) = c.val * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x) * (c⁻¹).val := rfl
  rw [ContinuousMulEquiv.symm_apply_apply, Th_apply, hv]
  have : (c⁻¹).val * (c.val * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x) * (c⁻¹).val) * c.val = MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x) := by
    calc _ = ((c⁻¹).val * c.val) * MatrixAlgebraFrames.Rx n ℂ (UnitaryWhittaker.mat x) * ((c⁻¹).val * c.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [this]
  ext a b
  simp [MatrixAlgebraFrames.Rx]
theorem cM_symm_mem_KC {k : UnitaryWhittaker.UC S} (hk : k ∈ UnitaryWhittaker.RealUnitaryMaximalCompact S) : (cM hc hS).symm k ∈ UnitaryWhittaker.RealUnitaryMaximalCompact (OddFormMatrix n ℂ) := by
  have : UnitaryWhittaker.RealUnitaryMaximalCompact S ≤ (UnitaryWhittaker.RealUnitaryMaximalCompact (OddFormMatrix n ℂ)).comap (cM hc hS).symm.toMulEquiv.toMonoidHom :=
    (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ((cM_unit hc hS _).1 (by
      have t : UnitaryWhittaker.mat g * (UnitaryWhittaker.mat g)ᴴ = 1 := hg
      have e : cM hc hS ((cM hc hS).symm g) = g := (cM hc hS).apply_symm_apply g
      rw [← e] at t
      exact t))
  exact this hk
theorem cM_mem_KC {k : UnitaryLift.RealOddUnitary n} (hk : k ∈ UnitaryWhittaker.RealUnitaryMaximalCompact (OddFormMatrix n ℂ)) : cM hc hS k ∈ UnitaryWhittaker.RealUnitaryMaximalCompact S := by
  have : UnitaryWhittaker.RealUnitaryMaximalCompact (OddFormMatrix n ℂ) ≤ (UnitaryWhittaker.RealUnitaryMaximalCompact S).comap (cM hc hS).toMulEquiv.toMonoidHom :=
    (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ((cM_unit hc hS _).2 hg)
  exact this hk
end cm
section jc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)}
  (c : A.I → GL (Fin (2 * n + 1)) ℂ) (hc : ∀ i, (c i).valᴴ * (c i).val = 1)
  (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val)
theorem pV_eq_one_of_eS_snd_eq_one {x : UnitaryLift.AdelicOddUnitary E n} (h : (AdelicUnitarySplitting.eS E n x).2 = 1) (v : V E) : UnitaryLift.pV v x = 1 := by
  have e : MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AdelicUnitarySplitting.eS E n x).2.1.1 = (UnitaryLift.mat x).map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    congrArg Units.val (AdelicUnitarySplitting.hM_eS_snd_eq_fS x)
  have e2 : ((UnitaryLift.mat x).map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).map (UnitaryLift.prf v) = (UnitaryLift.pV v x).1.val := by
    rw [Matrix.map_map]; rfl
  rw [← e, h] at e2
  refine Subtype.ext (Units.ext (e2.symm.trans ?_))
  show (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) 1).map (UnitaryLift.prf v) = 1
  rw [map_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)
theorem eU_symm_mulSingle (j : A.I) (y : UnitaryWhittaker.UC (A.S j)) : (eU c hc hS).symm (Pi.mulSingle j y, 1) =
    UnitaryLift.archimedeanInclusion₂ (UnitaryCoefficientWeight.pl (A.φ j)) ((cM (hc j) (hS j)).symm y) := by
  set x := (eU c hc hS).symm (Pi.mulSingle j y, 1) with hxd
  have hx : eU c hc hS x = (Pi.mulSingle j y, 1) := by rw [hxd]; simp
  have f1 : ∀ i, cM (hc i) (hS i) (UnitaryLift.archimedeanProjection (UnitaryCoefficientWeight.pl (A.φ i)) x) = (Pi.mulSingle j y : A.ArchimedeanUnitaryProduct) i := fun i => by
    rw [← eU_fst_apply, hx]
  refine UnitaryLift.eq_complexPlaceIncl_of_components ?_ (fun w' hw => ?_) (fun v => ?_)
  · apply (cM (hc j) (hS j)).injective
    rw [f1]; simp
  · have hne : ixA A w' ≠ j := fun e => hw (by rw [← e, ixA_place_eq_self])
    have t := f1 (ixA A w')
    rw [Pi.mulSingle_eq_of_ne hne] at t
    have t2 := (map_eq_one_iff (cM (hc (ixA A w')) (hS (ixA A w'))) (cM (hc (ixA A w')) (hS (ixA A w'))).injective).1 t
    rwa [ixA_place_eq_self] at t2
  · exact pV_eq_one_of_eS_snd_eq_one (by rw [← eU_snd_eq_eS_snd c hc hS, hx]) v
end jc
end UnitaryBaseChange.ArchFactorIntertwining
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE)
open SymplecticTransfer
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open LocalHarmonicAnalysis SimpleTraceFormula LatticeDatumSpectrum ArchFactorIntertwining
theorem archComponent_factors : ArchComponentFactors := by
  intro E _ _ _ n m A c hc hS _ _ hM hDc lg hU hn hφ κ ψ σ0 σ 𝒲 z hT X hX o j Y hY hIso lam hl
  obtain ⟨hcus, -, -, hCont, -⟩ := hT
  obtain ⟨φ, hφ', u, u0, h⟩ := hCont (UnitaryCoefficientWeight.pl (A.φ j))
  let f := (cM (hc j) (hS j)).symm
  let Y' : URep (UnitaryWhittaker.UC (A.S j)) := pull (σ0.re (UnitaryCoefficientWeight.pl (A.φ j))) f
  have hH : BoundedIntertwiners Y' (ur X) (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (A.S i)) j) ≠ ⊥ :=
    hom_coef (gU c hc hS m hM hDc) lg hcus o Y' _ hφ' (u := u) u0 fun y => by
      have e : (gU c hc hS m hM hDc).j1 (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (A.S i)) j y) =
          UnitaryLift.archimedeanInclusion₂ (UnitaryCoefficientWeight.pl (A.φ j)) (f y) := eU_symm_mulSingle c hc hS j y
      rw [e]
      exact h (f y)
  obtain ⟨R, hR, R0⟩ := (Submodule.ne_bot_iff _).1 hH
  obtain ⟨e, he⟩ : UEq Y Y' := unitaryEquiv_of_ne_zero_of_dense_isotypic X _ Y Y' hR R0 hIso
  have s1 : UnitaryWhittaker.InfChar Y' lam :=
    infChar_tr (ixE n) (c j) (f : UnitaryWhittaker.UC (A.S j) →* UnitaryLift.RealOddUnitary n) (mat_symm (hc j) (hS j))
      (fun k hk => cM_symm_mem_KC (hc j) (hS j) hk)
      (fun k hk => ⟨cM (hc j) (hS j) k, cM_mem_KC (hc j) (hS j) hk, by simp [f]⟩)
      (σ := σ0.re (UnitaryCoefficientWeight.pl (A.φ j))) (σ' := Y') (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
      (lam := fun t => lam (ixE n t)) (lam' := lam) (fun k => powerSum_reindex (ixE n) lam k) hl
  refine infChar_tr (Equiv.refl _) 1 (MonoidHom.id _) (fun g => ?_) (fun k hk => hk) (fun k hk => ⟨k, hk, rfl⟩)
    (σ := Y') (σ' := Y) e.symm (fun g x => ?_) (lam := lam) (lam' := lam) (fun _ => rfl) s1
  · simp [Th_apply]
  · apply e.injective
    rw [he, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
end UnitaryBaseChange
end
end
section
namespace UnitaryBaseChange
theorem globalUnitary_holds : UnitaryLatticeDatum₂ := globalUnitary_of_parts isotypicAlongFactors_holds cuspidal_unitary archComponent_factors localComponent_of_map
end UnitaryBaseChange
end
