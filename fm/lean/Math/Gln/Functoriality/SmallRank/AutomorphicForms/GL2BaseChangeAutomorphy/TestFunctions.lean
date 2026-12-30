import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.WhittakerCoefficient
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialSections
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GammaFactorGrowth
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.LocalMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.ComplexPrincipalSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
variable {K : Type} [Field K] [NumberField K]
theorem chr_ev {v : Pl K} {c : (Fv K v)ˣ →* ℂˣ} (hc : Continuous c) : ∀ᶠ b in 𝓝 1, c b = 1 := by
  have d : Continuous (GeneralLinearGroup.scalar (Fin 1) : (Fv K v)ˣ → _) :=
    Continuous.units_map _ (continuous_pi fun i => continuous_pi fun j => by
      rw [Subsingleton.elim i j]; exact continuous_id.congr fun x => (diagonal_apply_eq (fun _ => x) j).symm)
  refine mem_of_superset (((LocalCoefficients.BaseChangeRankOne.ker_open hc).preimage d).mem_nhds (by simp)) fun b hb => ?_
  have : c (GeneralLinearGroup.scalar (Fin 1) b).det = 1 := hb
  rwa [show (GeneralLinearGroup.scalar (Fin 1) b).det = b from Units.ext (by simp [GeneralLinearGroup.scalar])] at this
def un {w : Pl K} (η : (Fv K w)ˣ →* ℂˣ) (n : ℤ) (x : Fv K w) : ℂ :=
  if h : ‖x‖ = (qv w)⁻¹ ^ n ∧ x ≠ 0 then (η (Units.mk0 _ h.2 / unif w ^ n) : ℂ) else 0
theorem isLocallyConstant_un {w : Pl K} {η : (Fv K w)ˣ →* ℂˣ} (hc : Continuous η) (n : ℤ) : IsLocallyConstant (un η n) := by
  have r0 : (qv w)⁻¹ ^ n ≠ 0 := zpow_ne_zero _ (inv_ne_zero (SymplecticTransfer.residueCard_ne_zero₄ w))
  have cl := IsUltrametricDist.isClopen_sphere (0 : Fv K w) r0
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases h : ‖x‖ = (qv w)⁻¹ ^ n
  · have x0 : x ≠ 0 := fun e => r0 (by rw [← h, e, norm_zero])
    obtain ⟨x, rfl⟩ : ∃ y : (Fv K w)ˣ, y.val = x := ⟨Units.mk0 x x0, rfl⟩
    have e1 := cl.isOpen.mem_nhds (mem_sphere_zero_iff_norm.2 h)
    rw [← Units.isOpenEmbedding_val.map_nhds_eq] at e1 ⊢
    rw [eventually_map]
    have e2 : ∀ᶠ y in 𝓝 x, η (y / x) = 1 :=
      ((continuous_id.div' continuous_const).tendsto' x 1 (by simp)).eventually (chr_ev hc)
    filter_upwards [mem_map.1 e1, e2] with y h1 h2
    have h1 : ‖y.val‖ = _ := mem_sphere_zero_iff_norm.1 h1
    rw [map_div, div_eq_one] at h2
    simp only [un, dif_pos (And.intro h1 y.ne_zero), dif_pos (And.intro h x.ne_zero), Units.mk0_val, map_div, h2]
  · filter_upwards [cl.compl.isOpen.mem_nhds (fun e => h (mem_sphere_zero_iff_norm.1 e))] with y hy
    rw [un, un, dif_neg fun e => hy (mem_sphere_zero_iff_norm.2 e.1), dif_neg fun e => h e.1]
def IsLocallyConstantBoundedSupport {w : Pl K} (g : (Fin 2 → Fv K w) → ℂ) : Prop := IsLocallyConstant g ∧ ∃ d : (Fv K w)ˣ, ∀ x, g x ≠ 0 → ∀ i, ‖x i‖ ≤ ‖d.val‖
theorem isLocallyConstantBoundedSupport_un_mul {w : Pl K} {η : (Fv K w)ˣ →* ℂˣ} (hc : Continuous η) (n : ℤ) : IsLocallyConstantBoundedSupport fun x => un η n (x 0) * un η 0 (x 1) := by
  refine ⟨((isLocallyConstant_un hc n).comp_continuous (continuous_apply 0)).mul ((isLocallyConstant_un hc 0).comp_continuous (continuous_apply 1)),
    unif w ^ (min n 0), fun x h i => ?_⟩
  have k : ∀ (m : ℤ) y, un η m y ≠ 0 → min n 0 ≤ m → ‖y‖ ≤ ‖(unif w ^ (min n 0)).val‖ := fun m y h e => by
    have : ‖y‖ = (qv w)⁻¹ ^ m := by by_contra c; exact h (dif_neg fun e => c e.1)
    rw [this, SymplecticTransfer.norm_unif_zpow, _root_.inv_zpow']
    exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ w).le (by omega)
  fin_cases i
  · exact k n _ (left_ne_zero_of_mul h) (min_le_left _ _)
  · exact k 0 _ (right_ne_zero_of_mul h) (min_le_right _ _)
theorem lc_ite {X : Type} [TopologicalSpace X] {p : X → Prop} (h : IsClopen {x | p x}) :
    IsLocallyConstant fun x => if p x then (1 : ℂ) else 0 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  by_cases c : p z
  · filter_upwards [h.isOpen.mem_nhds c] with w hw
    rw [if_pos (show p w from hw), if_pos c]
  · filter_upwards [h.compl.isOpen.mem_nhds c] with w hw
    rw [if_neg (show ¬ p w from hw), if_neg c]
theorem lb_one (w : Pl K) : IsLocallyConstantBoundedSupport (unitBallIndicator (ι := Fin 2) w) :=
  ⟨lc_ite (by simpa [Metric.closedBall] using IsUltrametricDist.isClopen_closedBall (0 : Fin 2 → Fv K w) one_ne_zero),
    1, fun x h i => by
      have : ‖x‖ ≤ 1 := by by_contra c; exact h (if_neg c)
      simpa using (norm_le_pi_norm x i).trans this⟩
def ind (A : Finset (Pl K)) (z : FiniteAdeles₄ K) : ℂ := if ∀ v ∉ A, ‖ev v z‖ ≤ 1 then 1 else 0
theorem ind_lc (A : Finset (Pl K)) : IsLocallyConstant (ind A) := by
  let H : AddSubgroup (FiniteAdeles₄ K) := ⨅ v ∉ A, ((Valued.integer (Fv K v)).toAddSubgroup).comap (ev v).toAddMonoidHom
  have e : {z : FiniteAdeles₄ K | ∀ v ∉ A, ‖ev v z‖ ≤ 1} = H := by
    ext z; simp only [H, SetLike.mem_coe, AddSubgroup.mem_iInf, Set.mem_ofPred_eq]
    exact forall₂_congr fun v _ => (SymplecticTransfer.mem_int_iff _).symm
  have o : IsOpen (H : Set (FiniteAdeles₄ K)) := AddSubgroup.isOpen_mono (H₁ := (IntegralFiniteAdeles₃ K).toAddSubgroup) (fun z hz => by
    have : z ∈ (H : Set (FiniteAdeles₄ K)) := e ▸ fun v _ => hz v
    exact this) isOpen_integralFiniteAdeles₄
  exact lc_ite (e ▸ ⟨H.isClosed_of_isOpen o, o⟩)
theorem lc_prod {X ι : Type} [TopologicalSpace X] (A : Finset ι) {f : ι → X → ℂ} (h : ∀ i ∈ A, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∏ i ∈ A, f i x := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const _
  | insert a A ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem finiteSchwartzBruhat_prod_mul_indicator (A : Finset (Pl K)) {g : ∀ v : Pl K, (Fin 2 → Fv K v) → ℂ} (h : ∀ v ∈ A, IsLocallyConstantBoundedSupport (g v)) :
    FiniteSchwartzBruhat fun y : Fin 2 → FiniteAdeles₄ K => (∏ v ∈ A, g v fun i => ev v (y i)) * (ind A (y 0) * ind A (y 1)) := by
  refine ⟨(lc_prod A fun v m => (h v m).1.comp_continuous (continuous_pi fun i => (ev_cont v).comp (continuous_apply i))).mul
    (((ind_lc A).comp_continuous (continuous_apply 0)).mul ((ind_lc A).comp_continuous (continuous_apply 1))), ?_⟩
  choose! d hd using fun v m => (h v m).2
  refine HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin 2 => RankinSelbergTheory.EisensteinWhittakerGL2.isCompact_inv_mul_mem_Ohat (RankinSelbergTheory.EisensteinWhittakerGL2.gU A d)) fun y hy => ?_
  by_contra c
  refine hy fun i _ v => ?_
  rw [map_mul, norm_mul, show ev v (RankinSelbergTheory.EisensteinWhittakerGL2.gU A d)⁻¹.val = if v ∈ A then (d v)⁻¹.val else 1 from rfl]
  split_ifs with m
  · have := hd v m _ (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul c) v m) i
    rw [Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (d v).ne_zero), mul_one]; exact this
  · have c' := right_ne_zero_of_mul c
    have : ind A (y i) ≠ 0 := by
      fin_cases i
      exacts [left_ne_zero_of_mul c', right_ne_zero_of_mul c']
    have : ∀ v ∉ A, ‖ev v (y i)‖ ≤ 1 := by by_contra c; exact this (if_neg c)
    simpa using this v m
theorem finiteSchwartzBruhat_sum {ι : Type} (A : Finset ι) (a : ι → ℂ) {f : ι → (Fin 2 → FiniteAdeles₄ K) → ℂ} (h : ∀ i, FiniteSchwartzBruhat (f i)) :
    FiniteSchwartzBruhat fun y => ∑ i ∈ A, a i * f i y := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨IsLocallyConstant.const _, HasCompactSupport.zero⟩
  | insert b A ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨((IsLocallyConstant.const _).mul (h b).1).add ih.1, (h b).2.mul_left.add ih.2⟩
theorem isAdelicSchwartzBruhat_tensor (a : SchwartzMap (ArchimedeanRowVector K (Fin 2)) ℂ) {b : (Fin 2 → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) : IsAdelicSchwartzBruhat (pureTensor₃ a b) := by
  obtain ⟨N, β, N0, β0, hN⟩ := h.lev
  obtain ⟨M, M0, hM⟩ := h.inv
  have e : ∀ y, (fun x => pureTensor₃ a b (jn x y)) = b y • (a : _ → ℂ) := fun y => funext fun x => mul_comm _ _
  refine ⟨M * N, by positivity, fun p hp i => ?_, fun x y c hc => ?_, fun y => ?_, fun m k => ?_⟩
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) ((hN _).2 (right_ne_zero_of_mul hp) i)
  · have := hM (fun i => N * c i) (fun i => mul_mem (natCast_mem _ _) (hc i)) y
    show a x * b _ = a x * b y
    rw [← this]; congr 2; funext i; simp [fin, jn, mul_assoc]
  · rw [e]; exact (a.smooth _).const_smul (b y)
  · refine ⟨β * (2 ^ k * (Finset.Iic (k, m)).sup (schwartzSeminormFamily ℝ _ ℂ) a), fun x y => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, m)) le_rfl le_rfl a x
    have p : 0 < (1 + ‖x‖) ^ k := by positivity
    rw [e, iteratedFDeriv_const_smul_apply (a.smooth m).contDiffAt, norm_smul, mul_assoc, Real.rpow_neg (by positivity), Real.rpow_natCast]
    refine mul_le_mul (hN y).1 ?_ (norm_nonneg _) β0
    rw [le_mul_inv_iff₀' p]; exact this
def ga (l : ℤ) (z : ℂ) : ℂ := z ^ (-l).toNat * conj z ^ l.toNat * (Real.exp (-(2 * Real.pi * ‖z‖ ^ 2)) : ℝ)
open CyclicBaseChange.I CyclicBaseChange.I.NRAIPg in
theorem exists_schwartzMap_prod_ga {ι : Type} [Fintype ι] (l : ι → ℤ) : ∃ T : SchwartzMap (ι → ℂ) ℂ, ∀ x, T x = ∏ i, ga (l i) (x i) := by
  obtain ⟨T, hT⟩ := parts_lemma117 (Θ := fun x : ι → ℂ => ∏ i, ga (l i) (x i))
    ⟨∏ i, MvPolynomial.X (i, false) ^ (-l i).toNat * MvPolynomial.X (i, true) ^ (l i).toNat, fun x => by
      simp only [ga, I.ev, map_prod, map_mul, map_pow, MvPolynomial.eval_X, Finset.prod_mul_distrib, Finset.mul_sum,
        ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
      simp⟩
  exact ⟨T, fun x => by rw [hT]⟩
def gI (l : CP K → ℤ) (x : ArchimedeanCompletionProduct K) : ℂ := ∏ w, ga (l w) (x.2 w)
variable [IsEmpty (RP K)]
theorem exists_schwartzMap_gI (l : CP K → ℤ) : ∃ T : SchwartzMap (ArchimedeanCompletionProduct K) ℂ, ∀ x, T x = gI l x := by
  obtain ⟨T, hT⟩ := exists_schwartzMap_prod_ga l
  let e : ArchimedeanCompletionProduct K ≃ₗ[ℝ] (CP K → ℂ) := ⟨LinearMap.snd ℝ _ _, fun y => (0, y), fun x => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
  exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv T, fun x => hT _⟩
theorem exists_schwartzMap_gI_mul_gI (l : Fin 2 → CP K → ℤ) : ∃ T : SchwartzMap (ArchimedeanRowVector K (Fin 2)) ℂ, ∀ x, T x = gI (l 0) (x 0) * gI (l 1) (x 1) := by
  obtain ⟨T, hT⟩ := exists_schwartzMap_prod_ga fun j : Fin 2 × CP K => l j.1 j.2
  let e : ArchimedeanRowVector K (Fin 2) ≃ₗ[ℝ] (Fin 2 × CP K → ℂ) := ⟨⟨⟨fun x j => (x j.1).2 j.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun y i => (0, fun w => y (i, w)),
    fun x => funext fun i => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv T, fun x => (hT _).trans ?_⟩
  rw [Fintype.prod_prod_type, Fin.prod_univ_two]; rfl
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
variable {K : Type} [Field K] [NumberField K]
open RankinSelbergTheory.EisensteinWhittakerGL2 (kv norm_ev_eq_zpow_neg_kv ideleValuation_eq_of_norm_eq ideleValuation_mul ideleValuation_inv pw kv_pw_eq_dite mem_unitIdeles_iff_ideleValuation_eq_zero lgV)
theorem fin_cnt (lf : Measure (FiniteAdeles₄ K)ˣ) [lf.IsHaarMeasure] (h1 : lf (IntegralFiniteAdeleUnits K) = 1) (T : Finset (Pl K)) (G : (T → ℤ) → ℂ) :
    ∫ u, (if ∀ v ∉ T, kv v u = 0 then G fun v => kv v.1 u else 0) ∂lf = ∫ p, G p ∂Measure.pi fun _ => Measure.count := by
  let C : (T → ℤ) → Set (FiniteAdeles₄ K)ˣ := fun p => (fun u => (pw T p)⁻¹ * u) ⁻¹' (IntegralFiniteAdeleUnits K)
  have mC : ∀ p u, u ∈ C p ↔ (∀ v ∉ T, kv v u = 0) ∧ ∀ v : T, kv v u = p v := fun p u => by
    show (pw T p)⁻¹ * u ∈ IntegralFiniteAdeleUnits K ↔ _
    rw [mem_unitIdeles_iff_ideleValuation_eq_zero]
    simp only [ideleValuation_mul, ideleValuation_inv, kv_pw_eq_dite]
    constructor
    · intro h
      refine ⟨fun v hv => by simpa [hv] using h v, fun v => ?_⟩
      have := h v.1
      rw [dif_pos v.2] at this
      simp only [Subtype.coe_eta] at this
      omega
    · rintro ⟨h, h'⟩ v
      by_cases hv : v ∈ T
      · simp only [hv, dif_pos]; have := h' ⟨v, hv⟩; simp only at this; omega
      · simp [hv, h v hv]
  have hm : ∀ p, MeasurableSet (C p) := fun p => (isOpen_integralFiniteAdeleUnits.preimage (continuous_const.mul continuous_id)).measurableSet
  have hl : ∀ p, lf (C p) = 1 := fun p => by
    show lf ((fun u => (pw T p)⁻¹ * u) ⁻¹' (IntegralFiniteAdeleUnits K)) = 1
    rw [measure_preimage_mul, h1]
  let U : Set (FiniteAdeles₄ K)ˣ := {u | ∀ v ∉ T, kv v u = 0}
  have mU : MeasurableSet U := by
    have : U = ⋃ p, C p := Set.ext fun u => ⟨fun h => Set.mem_iUnion.2 ⟨fun v => kv v.1 u, (mC _ _).2 ⟨h, fun _ => rfl⟩⟩,
      fun h => by obtain ⟨p, hp⟩ := Set.mem_iUnion.1 h; exact ((mC _ _).1 hp).1⟩
    rw [this]; exact MeasurableSet.iUnion hm
  let κ : (FiniteAdeles₄ K)ˣ → T → ℤ := fun u v => kv v.1 u
  have mκ : Measurable κ := CompatibilityTheory.measurable_pi_lambda _ fun v => measurable_to_countable' fun k => by
    have : (fun u => kv v.1 u) ⁻¹' {k} = {u : (FiniteAdeles₄ K)ˣ | ‖ev v.1 u.val‖ = qv v.1 ^ (-k)} :=
      Set.ext fun u => ⟨fun h => by rw [← show kv v.1 u = k from h]; exact norm_ev_eq_zpow_neg_kv _ _, fun h => ideleValuation_eq_of_norm_eq h⟩
    rw [this]
    exact (isClosed_eq ((ev_cont _).comp Units.continuous_val).norm continuous_const).measurableSet
  have e : (lf.restrict U).map κ = Measure.pi fun _ => Measure.count := Measure.ext_of_singleton fun p => by
    rw [Measure.map_apply mκ (measurableSet_singleton _), Measure.restrict_apply (mκ (measurableSet_singleton _)),
      show κ ⁻¹' {p} ∩ U = C p from Set.ext fun u => by rw [mC, and_comm]; exact and_congr_left' funext_iff, hl, Measure.pi_singleton]
    simp
  rw [← e, integral_map mκ.aemeasurable (measurable_of_countable _).aestronglyMeasurable, ← integral_indicator mU]
  rfl
theorem integral_exp_eq_gammaC_div_four {y : ℂ} (h : 0 < y.re) :
    ∫ a : ℝ, (Real.exp (-(2 * Real.pi * Real.exp (2 * a))) : ℂ) * Complex.exp (2 * y * a) = Complex.Gammaℂ y / 4 := by
  have d : ∀ x : ℝ, HasDerivAt (fun a : ℝ => Real.exp (2 * a)) (Real.exp (2 * x) * 2) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul 2).exp
  have r : (fun a : ℝ => Real.exp (2 * a)) '' Set.univ = Set.Ioi 0 := by
    ext t; refine ⟨by rintro ⟨a, -, rfl⟩; exact Real.exp_pos _, fun h => ⟨Real.log t / 2, trivial, ?_⟩⟩
    simp only; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log h]
  have e := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ (fun x _ => (d x).hasDerivWithinAt)
    (fun a _ b _ e => by simpa using e) (fun t : ℝ => (t : ℂ) ^ (y - 1) * Complex.exp (-((2 * Real.pi : ℝ) * t)))
  rw [r, Complex.integral_cpow_mul_exp_neg_mul_Ioi h (by positivity), setIntegral_univ] at e
  have e2 : ∀ a : ℝ, |Real.exp (2 * a) * 2| • (((Real.exp (2 * a) : ℝ) : ℂ) ^ (y - 1) * Complex.exp (-((2 * Real.pi : ℝ) * (Real.exp (2 * a) : ℝ)))) =
      2 * ((Real.exp (-(2 * Real.pi * Real.exp (2 * a))) : ℂ) * Complex.exp (2 * y * a)) := fun a => by
    rw [abs_of_pos (by positivity), RankinSelbergTheory.EisensteinWhittakerGL2.exp_cpow, Complex.real_smul]
    have : Complex.exp (2 * y * a) = Complex.exp (2 * a) * Complex.exp (((2 * a : ℝ) : ℂ) * (y - 1)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; push_cast; ring
  simp only [e2, integral_const_mul] at e
  rw [Complex.Gammaℂ_def, Complex.cpow_neg, ← Complex.inv_cpow _ _ (by
    rw [show (2 * Real.pi : ℂ) = (2 * Real.pi : ℝ) by simp, Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne)]
  simp only [one_div] at e; push_cast at e ⊢
  linear_combination (-1 / 2 : ℂ) * e
theorem arch_pt (l : ℤ) (u s : ℂ) {z : ℂ} (hz : z ≠ 0) : ga l z * chC l u z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s =
    (Real.exp (-(2 * Real.pi * Real.exp (2 * Real.log ‖z‖))) : ℂ) * Complex.exp (2 * (s + u + (l.natAbs : ℂ) / 2) * Real.log ‖z‖) := by
  have p : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e : ‖z‖ ^ 2 = Real.exp (2 * Real.log ‖z‖) := by rw [two_mul, Real.exp_add, Real.exp_log p, sq]
  have h := CyclicBaseChange.I.PolynomialSections.complexCharacter_mul_complexCharacter (((-l).toNat : ℤ) - l.toNat) l ((((-l).toNat : ℂ) + l.toNat) / 2) u hz
  have a : (((-l).toNat : ℂ) + l.toNat) = l.natAbs := by exact_mod_cast (by omega : (-l).toNat + l.toNat = l.natAbs)
  rw [ga, LocalHarmonicAnalysis.Lr.Z.chC_pow _ _ hz, mul_right_comm _ _ (chC l u z), h, a, show ((-l).toNat : ℤ) - l.toNat + l = 0 by omega, chC, zpow_zero, one_mul,
    e, RankinSelbergTheory.EisensteinWhittakerGL2.exp_cpow, mul_right_comm, mul_comm]
  congr 1
  conv_lhs => rw [← Real.exp_log p, RankinSelbergTheory.EisensteinWhittakerGL2.exp_cpow, ← Complex.exp_add, Real.exp_log p]
  congr 1; push_cast; ring
theorem loc_pt {v : Pl K} {ζ a : (Fv K v)ˣ →* ℂˣ} (h : ∀ u : (Fv K v)ˣ, ‖u.val‖ = 1 → a u * ζ u = 1) (n k : ℤ) (s : ℂ) {y : (Fv K v)ˣ}
    (hy : ‖y.val‖ = qv v ^ (-k)) : un ζ n y.val * (a y * ((qv v ^ (-k) : ℝ) : ℂ) ^ s) =
      if k = n then ((a (unif v) : ℂ) * (qv v : ℂ) ^ (-s)) ^ k else 0 := by
  rw [un]
  by_cases e : k = n
  · subst e
    have := h (y / unif v ^ k) (by
      rw [div_eq_mul_inv, Units.val_mul, norm_mul, ← _root_.zpow_neg, SymplecticTransfer.norm_unif_zpow, hy, ← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ v)]; simp)
    have e2 : a y = a (y / unif v ^ k) * a (unif v) ^ k := by rw [← map_zpow, ← map_mul, div_mul_cancel]
    rw [dif_pos ⟨by rw [hy, _root_.inv_zpow'], y.ne_zero⟩, if_pos rfl, Units.mk0_val, RankinSelbergTheory.EisensteinWhittakerGL2.q_cpow _ (SymplecticTransfer.residueCard_pos₃ v), e2, mul_zpow, ← mul_assoc,
      ← Units.val_mul, ← mul_assoc, mul_comm (ζ _), this, one_mul, Units.val_zpow_eq_zpow_val]
  · rw [if_neg e, dif_neg, zero_mul]
    rw [hy, _root_.inv_zpow']
    exact fun c => e (neg_injective (RankinSelbergTheory.EisensteinWhittakerGL2.q_inj v c.1))
theorem integral_count_ite_eq_zpow (x : ℂ) (n : ℤ) : Integrable (fun k : ℤ => if k = n then x ^ k else 0) Measure.count ∧
    ∫ k : ℤ, (if k = n then x ^ k else 0) ∂Measure.count = x ^ n := by
  have i : Integrable (fun k : ℤ => if k = n then x ^ k else 0) Measure.count :=
    integrable_count_iff.2 (summable_of_ne_finset_zero (s := {n}) fun k hk => by simp at hk; simp [hk])
  refine ⟨i, ?_⟩
  rw [integral_countable i, tsum_eq_single n fun k hk => by simp [hk]]; simp
theorem geo {E : Type} [NormedField E] [CompleteSpace E] {x : E} (h : ‖x‖ < 1) : HasSum (fun k : ℤ => if 0 ≤ k then x ^ k else 0) (1 - x)⁻¹ := by
  refine (Function.Injective.hasSum_iff (g := ((↑) : ℕ → ℤ)) Nat.cast_injective fun k hk => if_neg fun c => hk ⟨k.toNat, by omega⟩).1 ?_
  simpa [Function.comp_def] using hasSum_geometric_of_norm_lt_one h
theorem integral_count_geometric {x : ℂ} (h : ‖x‖ < 1) : Integrable (fun k : ℤ => if 0 ≤ k then x ^ k else 0) Measure.count ∧
    ∫ k : ℤ, (if 0 ≤ k then x ^ k else 0) ∂Measure.count = (1 - x)⁻¹ := by
  have i : Integrable (fun k : ℤ => if 0 ≤ k then x ^ k else 0) Measure.count :=
    integrable_count_iff.2 ((geo (x := ‖x‖) (by simpa using h)).summable.congr fun k => by split_ifs <;> simp)
  refine ⟨i, ?_⟩
  rw [integral_countable i, ← (geo h).tsum_eq]; simp
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open Filter Topology Set Complex
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open CyclicBaseChange.L.PhragmenLindelofStrip SymplecticTransfer.HeightCountXiIntegral LocalFactorsTheory
theorem strip {R K : ℝ} (hR : 0 < R) (g : ℂ → ℂ) (D : ℕ) (hg : Differentiable ℂ g) (hP : ExpStrips g)
    (hK : 0 ≤ K) (hD : (2 : ℝ) ^ D ≤ K)
    (hb : ∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) {s : ℂ}
    (h1 : 1 / 2 - R ≤ s.re) (h2 : s.re ≤ 1 / 2 + R) :
    ‖g s‖ ≤ K ^ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by
  have hp : 0 < ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := pow_pos (lt_of_lt_of_le one_pos (one_le_w h1)) D
  rw [← div_le_iff₀ hp, ← norm_pow, ← norm_div]
  obtain ⟨f, hfdef⟩ : ∃ f : ℂ → ℂ, ∀ z, f z = g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := ⟨_, fun _ => rfl⟩
  have hfe : f = fun z => g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := funext hfdef
  rw [← hfdef]
  have hdiff : ∀ z : ℂ, 1 / 2 - R ≤ z.re → DifferentiableAt ℂ f z := fun z hz => by
    rw [hfe]
    exact (hg z).fun_div ((differentiableAt_id.add_const _).fun_pow D) (pow_ne_zero _ (w_ne hz))
  have hcl : closure (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) ⊆ {z : ℂ | 1 / 2 - R ≤ z.re} :=
    closure_minimal (fun z hz => le_of_lt hz.1) (isClosed_le continuous_const continuous_re)
  have hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) :=
    DifferentiableOn.diffContOnCl fun z hz => (hdiff z (hcl hz)).differentiableWithinAt
  have hc : 0 < Real.pi / (4 * R) := by positivity
  have hlt : Real.pi / (4 * R) < Real.pi / (1 / 2 + R - (1 / 2 - R)) := by
    have : 1 / 2 + R - (1 / 2 - R) = 2 * R := by ring
    rw [this]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hB : ∃ c < Real.pi / (1 / 2 + R - (1 / 2 - R)), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    obtain ⟨C, N, C0, N0, hC⟩ := hP (1 / 2 - R) (1 / 2 + R)
    obtain ⟨c, hcc⟩ : ∃ c, c = Real.pi / (4 * R) := ⟨_, rfl⟩
    rw [← hcc] at hc hlt
    refine ⟨c, hlt, N / c, ?_⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
    have hz1 : 1 / 2 - R ≤ z.re := le_of_lt hz.1
    have hz2 : z.re ≤ 1 / 2 + R := le_of_lt hz.2
    have e1 : N * |z.im| ≤ N / c * Real.exp (c * |z.im|) := by
      have := Real.add_one_le_exp (c * |z.im|)
      calc N * |z.im| = N / c * (c * |z.im|) := by field_simp
        _ ≤ _ := by gcongr; linarith
    rw [Real.norm_eq_abs, Real.abs_exp]
    calc ‖f z‖ ≤ ‖g z‖ := by rw [hfdef]; exact quot_le g D hz1
      _ ≤ _ := hC z hz1 hz2
      _ ≤ _ := by gcongr
  have ha : ∀ z : ℂ, z.re = 1 / 2 - R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 - R - 1 / 2 = -R := by ring
    rw [hfdef]
    exact quot_bd g D hz.ge hK hD (hb z (by rw [hz, e, abs_neg, abs_of_pos hR]))
  have hbb : ∀ z : ℂ, z.re = 1 / 2 + R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 + R - 1 / 2 = R := by ring
    rw [hfdef]
    exact quot_bd g D (by rw [hz]; linarith) hK hD (hb z (by rw [hz, e, abs_of_pos hR]))
  exact PhragmenLindelof.vertical_strip hfd hB ha hbb h1 h2
theorem pl {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hP : ExpStrips g)
    (h : ∀ σ : ℝ, 2 ≤ σ ∨ σ ≤ -1 → HasPolynomialGrowthOnReal fun τ => g (σ + τ * I)) : RankinSelbergTheory.Poly g := fun a b => by
  set R := 2 + |a| + |b| with hR
  have a0 := abs_nonneg a; have b0 := abs_nonneg b
  obtain ⟨C, m, C0, h1⟩ := h (1 / 2 + R) (.inl (by linarith))
  obtain ⟨C', m', C0', h2⟩ := h (1 / 2 - R) (.inr (by linarith))
  have p2 : (0 : ℝ) < 2 ^ (m + m') := by positivity
  have key := fun s => strip (R := R) (K := C + C' + 2 ^ (m + m')) (by linarith) g (m + m') hg hP (by linarith) (by linarith)
    (fun s hs => by
      have t : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
      rcases (abs_eq (by linarith)).1 hs with e | e
      · have := h1 s.im
        rw [show 1 / 2 + R = s.re by linarith] at this
        simp only [re_add_im] at this
        exact this.trans (mul_le_mul (by linarith) (pow_le_pow_right₀ t (by omega)) (by positivity) (by linarith))
      · have := h2 s.im
        rw [show 1 / 2 - R = s.re by linarith] at this
        simp only [re_add_im] at this
        exact this.trans (mul_le_mul (by linarith) (pow_le_pow_right₀ t (by omega)) (by positivity) (by linarith))) (s := s)
  refine ⟨(C + C' + 2 ^ (m + m')) ^ 2 * (2 * R + 2) ^ (m + m'), m + m', fun s s1 s2 => ?_⟩
  have l1 := neg_abs_le a; have l2 := le_abs_self b
  refine (key s (by linarith) (by linarith)).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [w_re, w_im, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg s.im]
theorem ratioC (a c : ℂ) (ha : 0 < a.re) : HasPolynomialGrowthOnReal fun τ => Gammaℂ (a - τ * I) * (Gammaℂ (c + τ * I))⁻¹ := by
  refine ((ratioR a c ha).mul (ratioR (a + 1) (c + 1) (by simp; linarith))).of_norm fun τ => ?_
  rw [← Gammaℝ_mul_Gammaℝ_add_one, ← Gammaℝ_mul_Gammaℝ_add_one, show a - τ * I + 1 = a + 1 - τ * I by ring,
    show c + τ * I + 1 = c + 1 + τ * I by ring, mul_inv]
  congr 1; ring
variable {J : Type} [Fintype J]
def GG (l : J → ℤ) (u : J → ℂ) (s : ℂ) : ℂ := ∏ j, RankinSelbergTheory.iC (l j) (s + u j)
theorem differentiable_GG (l : J → ℤ) (u) : Differentiable ℂ (GG l u) :=
  Differentiable.fun_finsetProd fun _ _ => (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.differentiable_invGammaFactor _).comp (by fun_prop)
theorem GG_ne_zero (l : J → ℤ) {u} (hu : ∀ j, (u j).re = 0) {s : ℂ} (h : 0 < s.re) : GG l u s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.invGammaFactor_ne_zero_of_re_pos _ (by simp [hu, h])
theorem expStrips_GG (l : J → ℤ) (u) : ExpStrips (GG l u) :=
  ExpStrips.prod _ fun j => (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.expStrips_inv_gammaComplex.shift _).shift (u j)
theorem PG_GG_div_GG_of_neg (l : J → ℤ) {u} (hu : ∀ j, (u j).re = 0) {σ : ℝ} (h : σ < 0) :
    HasPolynomialGrowthOnReal fun τ => GG l u (σ + τ * I) / GG l (-u) (1 - (σ + τ * I)) := by
  refine (HasPolynomialGrowthOnReal.prod Finset.univ fun j => ratioC (1 - σ - u j + (l j).natAbs / 2) (σ + u j + (l j).natAbs / 2) ?_).of_norm fun τ => ?_
  · have : (0 : ℝ) ≤ |(l j : ℝ)| / 2 := by positivity
    simp [hu]; linarith
  · rw [GG, GG, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [RankinSelbergTheory.iC, RankinSelbergTheory.iC, div_inv_eq_mul, mul_comm]
    congr 3 <;> simp <;> ring
theorem poly_of_functional_equation {l : J → ℤ} {u} (hu : ∀ j, (u j).re = 0) {E Ed ε : ℂ → ℂ} (d : Differentiable ℂ E) (e : ExpStrips E) (b : BddStrips ε)
    (fe : ∀ s : ℂ, s.re < 0 → E s = GG l u s / GG l (-u) (1 - s) * ε s * Ed (1 - s))
    (bd : ∀ σ : ℝ, 2 ≤ σ → ∃ C, ∀ s : ℂ, s.re = σ → ‖E s‖ ≤ C ∧ ‖Ed s‖ ≤ C) : RankinSelbergTheory.Poly E := by
  refine pl d e fun σ h => h.elim (fun h => ?_) fun h => ?_
  · obtain ⟨C, hC⟩ := bd σ h
    exact HasPolynomialGrowthOnReal.bdd fun τ => (hC _ (by simp)).1
  · obtain ⟨C, hC⟩ := bd (1 - σ) (by linarith)
    obtain ⟨C', hC'⟩ := b σ σ
    refine (((PG_GG_div_GG_of_neg l hu (σ := σ) (by linarith)).mul (HasPolynomialGrowthOnReal.bdd (f := fun τ => ε (σ + τ * I)) fun τ => hC' _ (by simp) (by simp))).mul
      (HasPolynomialGrowthOnReal.bdd (f := fun τ => Ed (1 - (σ + τ * I))) fun τ => (hC _ (by simp)).2)).of_norm fun τ => ?_
    rw [fe _ (by simp; linarith)]
theorem bdd_refl {f : ℂ → ℂ} (h : BddStrips f) : BddStrips fun s => f (1 - s) := fun a b => by
  obtain ⟨C, hC⟩ := h (1 - b) (1 - a)
  exact ⟨C, fun s h1 h2 => hC _ (by simp; linarith) (by simp; linarith)⟩
theorem exists_entire_functional_equation_gamma_ratio {l : J → ℤ} {u} (hu : ∀ j, (u j).re = 0) {F ε : ℂ → ℂ} (d : Differentiable ℂ F) (bF : BddStrips F) (dε : Differentiable ℂ ε)
    (b : BddStrips ε) (b' : BddStrips fun s => (ε s)⁻¹) (e0 : ∀ s, ε s ≠ 0) {E Ed : ℂ → ℂ} (hE : ∀ s, E s = F s * GG l u s)
    (hD : ∀ s, Ed s = F (1 - s) * GG l (-u) s * (ε (1 - s))⁻¹)
    (bd : ∀ σ : ℝ, 2 ≤ σ → ∃ C, ∀ s : ℂ, s.re = σ → ‖E s‖ ≤ C ∧ ‖Ed s‖ ≤ C) :
    Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
      ∀ s : ℂ, s.re < 1 → E s = GG l u s / GG l (-u) (1 - s) * ε s * Ed (1 - s) := by
  have hu' : ∀ j, ((-u) j).re = 0 := fun j => by simp [hu]
  have fe : ∀ s : ℂ, s.re < 1 → E s = GG l u s / GG l (-u) (1 - s) * ε s * Ed (1 - s) := fun s hs => by
    have := GG_ne_zero l hu' (s := 1 - s) (by simp; linarith)
    have := e0 s
    rw [hE, hD, sub_sub_cancel]; field_simp
  obtain rfl := funext hE
  obtain rfl := funext hD
  have r : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have d1 := d.mul (differentiable_GG l u)
  have d2 := ((d.comp r).mul (differentiable_GG l (-u))).mul ((dε.comp r).inv fun s => e0 _)
  refine ⟨d1, poly_of_functional_equation hu d1 (bF.exp.mul (expStrips_GG l u)) b (fun s hs => fe s (by linarith)) bd, d2,
    poly_of_functional_equation (l := l) (Ed := fun s => F s * GG l u s) hu' d2 (((bdd_refl bF).exp.mul (expStrips_GG l _)).mul (bdd_refl b').exp) (bdd_refl b') (fun s hs => ?_)
      fun σ h => (bd σ h).imp fun C hC s hs => (hC s hs).symm, fe⟩
  have := GG_ne_zero l hu (s := 1 - s) (by simp; linarith)
  simp only [neg_neg]
  field_simp
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
variable {K : Type} [Field K] [NumberField K]
open RankinSelbergTheory.EisensteinWhittakerGL2 (kv norm_ev_eq_zpow_neg_kv ideleValuation_eq_of_norm_eq lgV)
open RankinSelbergTheory (νA)
def TwistedUnitProductIndicator (A : Finset (Pl K)) (ζ : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ) (N : Pl K → ℤ) (z : FiniteAdeles₄ K) : ℂ := (∏ v ∈ A, un (ζ v) (N v) (ev v z)) * ind A z
def xv (α : IdeleGroup₃ K →* ℂˣ) (s : ℂ) (v : Pl K) : ℂ := α (localIdeleEmbedding₂ v (unif v)) * (qv v : ℂ) ^ (-s)
def lam (A : Finset (Pl K)) (α : IdeleGroup₃ K →* ℂˣ) (s : ℂ) (N : Pl K → ℤ) (v : Pl K) (k : ℤ) : ℂ :=
  if v ∈ A then (if k = N v then xv α s v ^ k else 0) else (if 0 ≤ k then xv α s v ^ k else 0)
def HasRamificationType (A : Finset (Pl K)) (ζ : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ) (α : IdeleGroup₃ K →* ℂˣ) : Prop := Continuous α ∧ (∀ a, ‖(α a : ℂ)‖ = 1) ∧
  ∀ v (u : (Fv K v)ˣ), ‖u.val‖ = 1 → (v ∈ A → α (localIdeleEmbedding₂ v u) * ζ v u = 1) ∧ (v ∉ A → α (localIdeleEmbedding₂ v u) = 1)
variable {A T : Finset (Pl K)} {ζ : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ} {α : IdeleGroup₃ K →* ℂˣ} {s : ℂ}
theorem HasRamificationType.unc (h : HasRamificationType A ζ α) (e : A ⊆ T) : UnC T α := ⟨h.1, h.2.1, fun w hw x hx => (h.2.2 w x hx).2 fun m => hw (e m)⟩
def lu (v : Pl K) (y : (FiniteAdeles₄ K)ˣ) : (Fv K v)ˣ := Units.map (ev v).toMonoidHom y
theorem localUnit_val (v : Pl K) (y : (FiniteAdeles₄ K)ˣ) : (lu v y).val = ev v y.val := rfl
theorem chr_prod (c : Continuous α) (a : (FiniteAdeles₄ K)ˣ) (h : ∀ v ∉ T, α (localIdeleEmbedding₂ v (lu v a)) = 1) : α (1, a) = ∏ v ∈ T, α (localIdeleEmbedding₂ v (lu v a)) := by
  refine tendsto_nhds_unique ((c.tendsto _).comp (WeilDeligneTheory.F.tends_prod ((1, a) : IdeleGroup₃ K))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop T] with T' hT
  rw [Finset.prod_subset hT fun v _ => h v, Function.comp, map_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [LocalCoefficients.BaseChangeRankOne.atI_eq_jI]; rfl
theorem norm_xv_lt_one (h : ∀ a, ‖(α a : ℂ)‖ = 1) (hs : 0 < s.re) (v) : ‖xv α s v‖ < 1 := by
  rw [xv, norm_mul, h, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (SymplecticTransfer.one_lt_residueCard₇ v) (by simpa using hs)
theorem loc2 (h : HasRamificationType A ζ α) (N : Pl K → ℤ) (v : Pl K) (k : ℤ) {y : (Fv K v)ˣ} (hy : ‖y.val‖ = qv v ^ (-k)) :
    (if v ∈ A then un (ζ v) (N v) y.val else if 0 ≤ k then 1 else 0) * (α (localIdeleEmbedding₂ v y) * ((qv v ^ (-k) : ℝ) : ℂ) ^ s) = lam A α s N v k := by
  rw [lam]
  by_cases m : v ∈ A
  · rw [if_pos m, if_pos m]
    exact loc_pt (a := α.comp (jIH v)) (fun x hx => (h.2.2 v x hx).1 m) _ _ s hy
  · have := loc_pt (a := α.comp (jIH v)) (ζ := 1) (fun x hx => (mul_one _).trans ((h.2.2 v x hx).2 m)) k _ s hy
    rw [if_pos rfl, un, dif_pos ⟨by rw [hy, _root_.inv_zpow'], Units.ne_zero _⟩, MonoidHom.one_apply, Units.val_one, one_mul] at this
    rw [if_neg m, if_neg m]
    split_ifs
    · rw [one_mul]; exact this
    · rw [zero_mul]
theorem Bf_eq_prod (e : A ⊆ T) (N) {u : (FiniteAdeles₄ K)ˣ} (n1 : ∀ v ∉ T, ‖ev v u.val‖ = 1) :
    TwistedUnitProductIndicator A ζ N u.val = ∏ v ∈ T, if v ∈ A then un (ζ v) (N v) (ev v u.val) else if 0 ≤ kv v u then 1 else 0 := by
  rw [TwistedUnitProductIndicator, ind]
  by_cases H : ∀ v ∉ A, ‖ev v u.val‖ ≤ 1
  · rw [if_pos H, mul_one, ← Finset.prod_subset e fun v _ hv => by rw [if_neg hv, if_pos (RankinSelbergTheory.EisensteinWhittakerGL2.nrm_le_one.1 (H v hv))]]
    exact Finset.prod_congr rfl fun v hv => (if_pos hv).symm
  · rw [if_neg H, mul_zero]
    push Not at H
    obtain ⟨v, hv, H⟩ := H
    refine (Finset.prod_eq_zero (i := v) (by by_contra c; rw [n1 v c] at H; exact lt_irrefl _ H) ?_).symm
    rw [if_neg hv, if_neg fun c => (RankinSelbergTheory.EisensteinWhittakerGL2.nrm_le_one.2 c).not_gt H]
theorem fin_pt (h : HasRamificationType A ζ α) (e : A ⊆ T) (N) {u : (FiniteAdeles₄ K)ˣ} (hu : ∀ v ∉ T, kv v u = 0) :
    TwistedUnitProductIndicator A ζ N u.val * (α (1, u) * (abF u : ℂ) ^ s) = ∏ v : T, lam A α s N v (kv v.1 u) := by
  have n1 : ∀ v ∉ T, ‖ev v u.val‖ = 1 := fun v hv => by rw [norm_ev_eq_zpow_neg_kv, hu v hv]; simp
  rw [Bf_eq_prod e N n1, chr_prod (T := T) h.1 u fun v hv => (h.2.2 v _ ((congrArg _ (localUnit_val v u)).trans (n1 v hv))).2 fun m => hv (e m), RankinSelbergTheory.EisensteinWhittakerGL2.finiteIdeleNorm_eq_prod_finset hu,
    RankinSelbergTheory.EisensteinWhittakerGL2.cpow_prod _ _ fun v => zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _, Units.coe_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_coe_sort T fun v => lam A α s N v (kv v u)]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [← localUnit_val]
  exact loc2 h N v _ (by rw [localUnit_val, norm_ev_eq_zpow_neg_kv])
theorem lam_int (h : ∀ a, ‖(α a : ℂ)‖ = 1) (hs : 0 < s.re) (N) (v) : Integrable (lam A α s N v) Measure.count ∧
    ∫ k, lam A α s N v k ∂Measure.count = if v ∈ A then xv α s v ^ N v else (1 - xv α s v)⁻¹ := by
  unfold lam
  split_ifs
  exacts [integral_count_ite_eq_zpow _ _, integral_count_geometric (norm_xv_lt_one h hs v)]
theorem fin_val (lf : Measure (FiniteAdeles₄ K)ˣ) [lf.IsHaarMeasure] (h1 : lf (IntegralFiniteAdeleUnits K) = 1) (h : HasRamificationType A ζ α) (e : A ⊆ T) (hs : 0 < s.re)
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (N : ι → Pl K → ℤ) :
    (∫ u, (if ∀ v ∉ T, kv v u = 0 then (∑ i ∈ I, a i * TwistedUnitProductIndicator A ζ (N i) u.val) * (α (1, u) * (abF u : ℂ) ^ s) else 0) ∂lf) *
      ∏ v ∈ T \ A, (1 - xv α s v) = ∑ i ∈ I, a i * ∏ v ∈ A, xv α s v ^ N i v := by
  have := fin_cnt lf h1 T fun p => ∑ i ∈ I, a i * ∏ v : T, lam A α s (N i) v (p v)
  rw [integral_finsetSum _ fun i _ => (Integrable.fintype_prod fun v : T => (lam_int h.2.1 hs (N i) v).1).const_mul _] at this
  have e0 : ∀ u : (FiniteAdeles₄ K)ˣ, (if ∀ v ∉ T, kv v u = 0 then (∑ i ∈ I, a i * TwistedUnitProductIndicator A ζ (N i) u.val) * (α (1, u) * (abF u : ℂ) ^ s) else 0) =
      if ∀ v ∉ T, kv v u = 0 then ∑ i ∈ I, a i * ∏ v : T, lam A α s (N i) v (kv v.1 u) else 0 := fun u => if_ctx_congr Iff.rfl (fun hu => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, fin_pt h e (N i) hu]) fun _ => rfl
  simp only [e0]
  rw [this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun (v : T) k => lam A α s (N i) v k), mul_assoc]
  simp only [fun v => (lam_int (A := A) h.2.1 hs (N i) v).2]
  rw [Finset.prod_coe_sort T fun v => if v ∈ A then xv α s v ^ N i v else (1 - xv α s v)⁻¹, ← Finset.prod_sdiff e, mul_right_comm,
    ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul, Finset.prod_congr rfl fun v hv => if_pos hv]
  intro v hv
  rw [if_neg (Finset.mem_sdiff.1 hv).2, inv_mul_cancel₀]
  exact sub_ne_zero.2 fun c => by simpa [← c] using norm_xv_lt_one h.2.1 hs v
theorem mem_idelesUnitOutside (x : IdeleGroup₃ K) : x ∈ IdelesUnitOutside T ↔ ∀ v ∉ T, kv v x.2 = 0 :=
  forall₂_congr fun v _ => ⟨fun h => ideleValuation_eq_of_norm_eq (by simp [h]), fun h => by rw [norm_ev_eq_zpow_neg_kv, h]; simp⟩
theorem measurableSet_idelesUnitOutside : MeasurableSet (IdelesUnitOutside T) := by
  have : IdelesUnitOutside T = ⋂ v ∉ T, {x : IdeleGroup₃ K | ‖ev v x.2.val‖ = 1} := by ext; simp [IdelesUnitOutside]
  rw [this]
  exact (isClosed_biInter fun v _ => isClosed_eq ((ev_cont _).comp (Units.continuous_val.comp continuous_snd)).norm continuous_const).measurableSet
variable (K) in
theorem z1 [IsEmpty (RP K)] : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ {A T : Finset (Pl K)} {ζ α s} {l : CP K → ℤ} {t : CP K → ℝ} {ι : Type} (I : Finset ι) (a : ι → ℂ)
    (N : ι → Pl K → ℤ), HasRamificationType A ζ α → A ⊆ T → 0 < s.re → (∀ x : CP K → ℂˣ, (α ((1, x), 1) : ℂ) = ∏ w, chC (l w) (t w * Complex.I) (x w)) →
    (∫ x in IdelesUnitOutside T, gI l (ideleToAdele x).1 * (∑ i ∈ I, a i * TwistedUnitProductIndicator A ζ (N i) (ideleToAdele x).2) * (α x * (abI x : ℂ) ^ s) ∂νA K) *
      (∏ w, RankinSelbergTheory.iC (l w) (s + t w * Complex.I)) * ∏ v ∈ T \ A, (1 - xv α s v) = κ * ∑ i ∈ I, a i * ∏ v ∈ A, xv α s v ^ N i v := by
  obtain ⟨C, lf, C0, hl, h1, hC⟩ := RankinSelbergTheory.EisensteinWhittakerGL2.split_ex (K := K)
  refine ⟨C * ∏ w : CP K, 4⁻¹, mul_ne_zero C0 (Finset.prod_ne_zero_iff.2 fun _ _ => by norm_num), ?_⟩
  intro A T ζ α s l t ι I a N h e hs hα
  let f : RP K ⊕ CP K → ℝ → ℂ := Sum.elim (fun _ _ => 1) fun w a =>
    (Real.exp (-(2 * Real.pi * Real.exp (2 * a))) : ℂ) * Complex.exp (2 * (s + t w * Complex.I + ((l w).natAbs : ℂ) / 2) * a)
  have cf : Continuous fun x : RP K ⊕ CP K → ℝ => ∏ j, f j (x j) := continuous_finsetProd _ fun j _ => by
    rcases j with j | j
    · exact continuous_const
    · simp only [f, Sum.elim_inr]; fun_prop
  rw [← fin_val lf h1 h e hs I a N, ← integral_indicator measurableSet_idelesUnitOutside, integral_congr_ae (.of_forall fun x => ?_), hC _ (fun u => if ∀ v ∉ T, kv v u = 0 then
      (∑ i ∈ I, a i * TwistedUnitProductIndicator A ζ (N i) u.val) * (α (1, u) * (abF u : ℂ) ^ s) else 0) cf,
    integral_fintype_prod_volume_eq_prod, Fintype.prod_sum_type, Fintype.prod_empty (ι := RP K), one_mul]
  · have : ∀ w, (∫ a, f (.inr w) a) * RankinSelbergTheory.iC (l w) (s + t w * Complex.I) = 4⁻¹ := fun w => by
      have p : 0 < (s + t w * Complex.I + ((l w).natAbs : ℂ) / 2).re := by
        have : (0 : ℝ) ≤ |(l w : ℝ)| / 2 := by positivity
        simp; linarith
      have := _root_.RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.gammaComplex_ne_zero_of_re_pos p
      simp only [f, Sum.elim_inr]
      rw [integral_exp_eq_gammaC_div_four p, RankinSelbergTheory.iC]; generalize Complex.Gammaℂ _ = G at this ⊢; field_simp
    rw [← Finset.prod_congr rfl fun w _ => this w, Finset.prod_mul_distrib]; ring
  · obtain ⟨⟨x0, x⟩, u⟩ := x
    obtain rfl : x0 = 1 := Subsingleton.elim _ _
    simp only [Set.indicator, mem_idelesUnitOutside]
    split_ifs
    · have e1 : α ((1, x), u) = α ((1, x), 1) * α (1, u) := by rw [← map_mul]; simp
      rw [e1, Units.val_mul, hα, ideleNorm_eq_prod, Fintype.prod_empty (ι := RP K), one_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (by positivity) (finiteIdeleNorm_pos₂ u).le, RankinSelbergTheory.EisensteinWhittakerGL2.cpow_prod _ _ fun w => pow_pos (norm_pos_iff.2 (x w).ne_zero) 2,
        Fintype.prod_sum_type, Fintype.prod_empty (ι := RP K), one_mul, Finset.prod_congr (f := fun w => f (.inr w) (lgV (1, x) (.inr w))) rfl
          fun w _ => (arch_pt (l w) (t w * Complex.I) s (x w).ne_zero).symm,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp only [gI, ideleToAdele, MonoidHom.coe_mk, OneHom.coe_mk]
      ring
    · rw [mul_zero]
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
variable {K : Type} [Field K] [NumberField K]
open RankinSelbergTheory (νA)
open LocalFactorsTheory (BddStrips)
variable {S R A T : Finset (Pl K)} {ξ ζ : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ} {α β : IdeleGroup₃ K →* ℂˣ} {s : ℂ}
def extendPlacesByZero (S : Finset (Pl K)) (n : S → ℤ) (v : Pl K) : ℤ := if h : v ∈ S then n ⟨v, h⟩ else 0
theorem phi0_eq_sum_prod (hζ : ∀ w ∈ S, ζ w = ξ w) (c : (S → ℤ) →₀ ℂ) (p : V2 K) : shellTestFunction S ξ c p =
    ∑ n ∈ c.support, c n * ∏ w ∈ S, un (ζ w) (extendPlacesByZero S n w) (ev w (p 0).2) * un (ζ w) 0 (ev w (p 1).2) := by
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  rw [← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [extendPlacesByZero, dif_pos w.2, hζ w w.2, un, un]
  simp only [zpow_zero, div_one]
  by_cases h0 : ‖ev w.1 (p 0).2‖ = (qv w.1)⁻¹ ^ n w ∧ ev w.1 (p 0).2 ≠ 0
  · by_cases h1 : ‖ev w.1 (p 1).2‖ = 1 ∧ ev w.1 (p 1).2 ≠ 0
    · rw [dif_pos h0, dif_pos h1]; exact dif_pos ⟨h0.1, h0.2, h1⟩
    · rw [dif_neg h1, mul_zero]; exact dif_neg fun h => h1 h.2.2
  · rw [dif_neg h0, zero_mul]; exact dif_neg fun h => h0 ⟨h.1, h.2.1⟩
theorem test [IsEmpty (RP K)] (d : Disjoint S R) (hζ : ∀ w ∈ S, ζ w = ξ w) (cζ : ∀ w ∈ S ∪ R, Continuous (ζ w)) (c : (S → ℤ) →₀ ℂ)
    (l : Fin 2 → CP K → ℤ) : ∃ Φ : V2 K → ℂ, Away S Φ ∧ PuI Φ ∧ IsAdelicSchwartzBruhat (shellTestFunction S ξ c * Φ) ∧ ∀ p, (shellTestFunction S ξ c * Φ) p =
      (gI (l 0) (p 0).1 * ∑ n ∈ c.support, c n * TwistedUnitProductIndicator (S ∪ R) ζ (extendPlacesByZero S n) (p 0).2) *
        (gI (l 1) (p 1).1 * ∑ i ∈ ({()} : Finset Unit), 1 * TwistedUnitProductIndicator (S ∪ R) ζ 0 (p 1).2) := by
  obtain ⟨P, hP⟩ := exists_schwartzMap_gI (l 0)
  obtain ⟨Q, hQ⟩ := exists_schwartzMap_gI (l 1)
  obtain ⟨a, ha⟩ := exists_schwartzMap_gI_mul_gI l
  let B : (Fin 2 → FiniteAdeles₄ K) → ℂ := fun y => (∏ v ∈ R, un (ζ v) 0 (ev v (y 0)) * un (ζ v) 0 (ev v (y 1))) * (ind (S ∪ R) (y 0) * ind (S ∪ R) (y 1))
  have key : ∀ p : V2 K, (shellTestFunction S ξ c * fun p => P (p 0).1 * Q (p 1).1 * B (fin p)) p = pureTensor₃ a (fun y => ∑ n ∈ c.support, c n *
      ((∏ v ∈ S ∪ R, un (ζ v) (extendPlacesByZero S n v) (ev v (y 0)) * un (ζ v) 0 (ev v (y 1))) * (ind (S ∪ R) (y 0) * ind (S ∪ R) (y 1)))) p := fun p => by
    rw [Pi.mul_apply, phi0_eq_sum_prod hζ, pureTensor₃, ha, hP, hQ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.prod_union d, Finset.prod_congr (s₁ := R) rfl fun v hv => by rw [extendPlacesByZero, dif_neg (Finset.disjoint_right.1 d hv)]]
    simp only [B, inf, fin]; ring
  refine ⟨fun p => P (p 0).1 * Q (p 1).1 * B (fin p), ⟨fun p q h1 h2 => ?_, ?_⟩, ⟨P, Q, B, fun _ => rfl⟩, ?_, fun p => ?_⟩
  · have e : ∀ i, ∀ v ∉ S, ev v (fin p i) = ev v (fin q i) := fun i v hv => congrFun (h2 v hv) i
    have e2 : ∀ i, ind (S ∪ R) (fin p i) = ind (S ∪ R) (fin q i) := fun i =>
      if_congr (forall₂_congr fun v hv => by rw [e i v fun m => hv (Finset.mem_union_left _ m)]) rfl rfl
    simp only [B, e2]
    rw [show (p 0).1 = (q 0).1 from congrFun h1 0, show (p 1).1 = (q 1).1 from congrFun h1 1,
      Finset.prod_congr rfl fun v hv => by rw [e 0 v (Finset.disjoint_right.1 d hv), e 1 v (Finset.disjoint_right.1 d hv)]]
  · let g : ∀ v : Pl K, (Fin 2 → Fv K v) → ℂ := fun v => if v ∈ S then unitBallIndicator v else fun x => un (ζ v) 0 (x 0) * un (ζ v) 0 (x 1)
    have := isAdelicSchwartzBruhat_tensor a (finiteSchwartzBruhat_prod_mul_indicator (S ∪ R) (g := g) fun v hv => by
      simp only [g]; split_ifs
      exacts [lb_one v, isLocallyConstantBoundedSupport_un_mul (cζ v hv) 0])
    convert this using 1
    funext p
    rw [tn, pureTensor₃, ha, hP, hQ, Finset.prod_union d, Finset.prod_congr (s₁ := S) (f := fun v => g v fun i => ev v (fin p i)) (g := fun v => unitBallIndicator v (cv v p)) rfl
      fun v hv => by simp only [g, if_pos hv]; rfl,
      Finset.prod_congr (s₁ := R) rfl fun v hv => by simp only [g, if_neg (Finset.disjoint_right.1 d hv)]; rfl]
    simp only [B, inf]; ring
  · rw [funext key]
    exact isAdelicSchwartzBruhat_tensor a (finiteSchwartzBruhat_sum _ _ fun n => finiteSchwartzBruhat_prod_mul_indicator (S ∪ R) (g := fun v x => un (ζ v) (extendPlacesByZero S n v) (x 0) * un (ζ v) 0 (x 1)) fun v hv => isLocallyConstantBoundedSupport_un_mul (cζ v hv) _)
  · rw [key, pureTensor₃, ha]
    simp only [TwistedUnitProductIndicator, Finset.sum_singleton, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib, inf, fin, Pi.zero_apply]
    exact Finset.sum_congr rfl fun n _ => by ring
theorem doubleTateIntegral_eq_mul (U : Set (IdeleGroup₃ K)) (m : Measure (IdeleGroup₃ K)) {Φ : V2 K → ℂ} {f g : AdeleRingProduct K → ℂ} (h : ∀ p, Φ p = f (p 0) * g (p 1)) :
    DoubleTateIntegral U m α β Φ s = (∫ x in U, f (ideleToAdele x) * (α x * (abI x : ℂ) ^ s) ∂m) * ∫ y in U, g (ideleToAdele y) * (β y * (abI y : ℂ) ^ s) ∂m := by
  rw [DoubleTateIntegral, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only []
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [h, cons_val_zero, cons_val_one, ideleNorm_mul₃, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (ideleNorm_pos₂ x).le (ideleNorm_pos₂ y).le]
  ring
theorem bd_mono {N M : ℕ} {k a b : ℝ} {Φ : V2 K → ℂ} (h : Bd N k a Φ) (e : N ∣ M) (e' : a ≤ b) : Bd M k b Φ := fun x =>
  ⟨(h x).1.trans (by gcongr), fun c i => by
    obtain ⟨r, rfl⟩ := e
    rw [mul_comm N, Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) ((h x).2 c i)⟩
theorem id_half {σ : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | σ < s.re}) (hg : DifferentiableOn ℂ g {s | σ < s.re}) {a b : ℝ} (ha : σ ≤ a)
    (hab : a < b) (h : ∀ s : ℂ, a < s.re → s.re < b → f s = g s) (s : ℂ) (hs : σ < s.re) : f s = g s := by
  have U : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (hf.analyticOnNhd U).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd U) (convex_halfSpace_re_gt σ).isPreconnected
    (z₀ := ((a + b) / 2 : ℝ)) (by simp; linarith) ?_ hs
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
    (show (((a + b) / 2 : ℝ) : ℂ) ∈ {s : ℂ | a < s.re} ∩ {s : ℂ | s.re < b} from ⟨by simp; linarith, by simp; linarith⟩)] with s hs using h s hs.1 hs.2
theorem ent (sb : SchwartzTwoVariableClosure) (m1 : M1) (C : UnitaryIdeleCharacterPair K) {ν : Hecke K} (u : IsUnitaryHeckeCharacter₄ ν) {Φ : V2 K → ℂ} (h : IsAdelicSchwartzBruhat Φ) (d : ∀ t, D0 C (tr1 t Φ)) :
    ∃ F, IsDoubleTateContinuation (νA K) (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ F ∧ BddStrips F := by
  obtain ⟨h', -, ⟨⟨-, N, N0, hN⟩, -⟩, -⟩ := sb K Φ h
  obtain ⟨-, -, ⟨⟨-, M, M0, hM⟩, -⟩, -⟩ := sb K _ h'
  have key : ∀ a b : ℝ, ∃ F, IsDoubleTateContinuation (νA K) (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ F ∧ ∃ c, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ c := fun a b => by
    obtain ⟨k, c, H⟩ := m1 K C (νA K) (N * M) a b inferInstance (by positivity)
    obtain ⟨x, hx⟩ := hN k
    obtain ⟨y, hy⟩ := hM k
    obtain ⟨F, h1, h2⟩ := H ν Φ (max x y) u h d (bd_mono hx (dvd_mul_right _ _) (le_max_left _ _)) (bd_mono hy (dvd_mul_left _ _) (le_max_right _ _))
    exact ⟨F, h1, _, h2⟩
  obtain ⟨F, hF, -⟩ := key 0 0
  refine ⟨F, hF, fun a b => ?_⟩
  obtain ⟨G, hG, c, hc⟩ := key a b
  refine ⟨c, fun s s1 s2 => ?_⟩
  rw [id_half (σ := min a 1 - 1) hF.1.differentiableOn hG.1.differentiableOn (a := 1) (b := 2) (by linarith [min_le_right a 1]) one_lt_two
    (fun s h1 _ => (hF.2.1 s h1).trans (hG.2.1 s h1).symm) s (by linarith [min_le_left a 1])]
  exact hc s s1 s2
theorem hp_ext {f : Pl K → ℂ} {e : ℂ} (h : S ⊆ T) (H : HasProd (fun w : {w // w ∉ T} => f w) e) :
    HasProd (fun w : {w // w ∉ S} => f w) ((∏ w ∈ T \ S, f w) * e) := by
  have := HasProd.mul_disjoint (s := ↑(T \ S)) (t := {w | w ∉ T}) (Set.disjoint_left.2 fun w h1 h2 => h2 (Finset.mem_sdiff.1 h1).1)
    ((T \ S).hasProd f) H
  have e : ((T \ S : Finset _) : Set (Pl K)) ∪ {w | w ∉ T} = {w | w ∉ S} := by
    ext w; have := @h w; simp; tauto
  rw [e] at this; exact this
theorem hp_le {ι : Type} {f g : ι → ℂ} {a b : ℂ} (ha : HasProd f a) (hb : HasProd g b) (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : ‖a‖ ≤ ‖b‖ :=
  le_of_tendsto_of_tendsto' ha.norm hb.norm fun T => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i
theorem inv_le {x : ℂ} {r : ℝ} (h : ‖x‖ ≤ r) (h1 : r < 1) : ‖(1 - x)⁻¹‖ ≤ ‖(1 - r : ℂ)⁻¹‖ := by
  rw [norm_inv, norm_inv, show (1 - r : ℂ) = (1 - r : ℝ) by simp, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine inv_anti₀ (by linarith) ?_
  have := norm_sub_norm_le (1 : ℂ) x
  rw [norm_one] at this; linarith
theorem eul_bd (fz : DoubleTateEulerProduct) {Φ : V2 K → ℂ} (h : IsAdelicSchwartzBruhat Φ) (o : IsSphericalOutside T Φ) (e : S ⊆ T) {σ : ℝ} (hσ : 1 < σ) : ∃ C : ℝ, ∀ (x y : Pl K → ℂ) a,
    (∀ v ∉ S, ‖x v‖ ≤ qv v ^ (-σ) ∧ ‖y v‖ ≤ qv v ^ (-σ)) → HasProd (fun v : {v // v ∉ S} => ((1 - x v) * (1 - y v))⁻¹) a → ‖a‖ ≤ C := by
  have u : UnC T (1 : IdeleGroup₃ K →* ℂˣ) := ⟨continuous_const, by simp, fun _ _ _ _ => rfl⟩
  obtain ⟨b, -, hb, -⟩ := (fz K T (νA K) 1 1 Φ inferInstance u u h o).2.2.1 σ (by simpa using hσ)
  refine ⟨_, fun x y a H ha => hp_le ha (hp_ext (f := fun w => ((1 - (1 : IdeleGroup₃ K →* ℂˣ) (localIdeleEmbedding₂ w (unif w)) * (qv w : ℂ) ^ (-(σ : ℂ))) *
    (1 - (1 : IdeleGroup₃ K →* ℂˣ) (localIdeleEmbedding₂ w (unif w)) * (qv w : ℂ) ^ (-(σ : ℂ))))⁻¹) e hb) fun v => ?_⟩
  have r : qv v.1 ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (SymplecticTransfer.one_lt_residueCard₇ _) (by linarith)
  rw [MonoidHom.one_apply, Units.val_one, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ _).le, mul_inv, mul_inv, norm_mul, norm_mul]
  exact mul_le_mul (inv_le (H v v.2).1 r) (inv_le (H v v.2).2 r) (norm_nonneg _) (norm_nonneg _)
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open RankinSelbergTheory (νA)
open LocalFactorsTheory (BddStrips)
variable {L : Fld} [NumberField L]
def IsEntireUnitBoundedStrips (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ BddStrips f ∧ BddStrips (fun s => (f s)⁻¹) ∧ ∀ s, f s ≠ 0
theorem bdd_mul {f g : ℂ → ℂ} (hf : BddStrips f) (hg : BddStrips g) : BddStrips fun s => f s * g s := fun a b => by
  obtain ⟨C, h⟩ := hf a b
  obtain ⟨D, k⟩ := hg a b
  exact ⟨C * D, fun s x y => by
    rw [norm_mul]; exact mul_le_mul (h s x y) (k s x y) (norm_nonneg _) ((norm_nonneg _).trans (h s x y))⟩
theorem bdd_c (c : ℂ) : BddStrips fun _ => c := fun _ _ => ⟨_, fun _ _ _ => le_rfl⟩
theorem IsEntireUnitBoundedStrips.mul {f g : ℂ → ℂ} (hf : IsEntireUnitBoundedStrips f) (hg : IsEntireUnitBoundedStrips g) : IsEntireUnitBoundedStrips fun s => f s * g s :=
  ⟨hf.1.mul hg.1, bdd_mul hf.2.1 hg.2.1, by simpa only [mul_inv] using bdd_mul hf.2.2.1 hg.2.2.1, fun s => mul_ne_zero (hf.2.2.2 s) (hg.2.2.2 s)⟩
theorem isEntireUnitBoundedStrips_const {c : ℂ} (h : c ≠ 0) : IsEntireUnitBoundedStrips fun _ => c := ⟨differentiable_const _, bdd_c _, bdd_c _, fun _ => h⟩
theorem isEntireUnitBoundedStrips_prod {ι : Type} (A : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, IsEntireUnitBoundedStrips (f i)) : IsEntireUnitBoundedStrips fun s => ∏ i ∈ A, f i s := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact isEntireUnitBoundedStrips_const one_ne_zero
  | insert a A ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih
theorem bdd_q {q : ℝ} (hq : 0 < q) (f : ℝ) : BddStrips fun s => (q : ℂ) ^ (f * s) := fun a b => by
  obtain ⟨C, h⟩ := LocalFactorsTheory.cpow_bdd hq (-(|f| * (|a| + |b|))) (|f| * (|a| + |b|))
  refine ⟨C, fun s x y => ?_⟩
  have : |f * s.re| ≤ |f| * (|a| + |b|) := by
    rw [abs_mul]; gcongr
    exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
  exact h _ (by simpa using (abs_le.1 this).1) (by simpa using (abs_le.1 this).2)
theorem isEntireUnitBoundedStrips_of_monomial {w : AutomorphicTensorProduct.Pl L} {ε : ℂ → ℂ} (h : LocalHarmonicAnalysis.Ja.Mono w ε) : IsEntireUnitBoundedStrips ε := by
  obtain ⟨c, f, c0, h⟩ := h
  have q := SymplecticTransfer.residueCard_pos₃ w
  have q0 : (qv w : ℂ) ≠ 0 := by exact_mod_cast q.ne'
  rw [funext h]
  refine (isEntireUnitBoundedStrips_const c0).mul ⟨Differentiable.const_cpow (by fun_prop) (.inl q0), by simpa using bdd_q q (-f), ?_, fun s => by simp [q0]⟩
  simpa [Complex.cpow_neg] using bdd_q q f
theorem gamma_data_of_local_functional_equation {μ : Hecke L} {w : AutomorphicTensorProduct.Pl L} {φ : Chr (ptV L w)} (hφ : Continuous φ) {P Pd ε}
    (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (μ.cusp.loc w) (ch φ).out.2 (ψv w) P Pd ε) : G.IsClassRankinSelbergData (x := ptV L w) (ψv w) (ch (φ * lch μ w)) (ch 1) P Pd ε := by
  have Gd : GoodPsi (ptV L w) (ψv w) := WeilDeligneTheory.F.psi_good _
  have : Fact CharCusp := ⟨AutomorphicRepresentationsGL.charCusp⟩
  have c := cuspidal_charClass (continuous_heckeChar_localChar μ w)
  have c' := cuspidal_charClass hφ
  have e : LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV L w) (μ.cusp.loc w) = ch (lch μ w) := QuadraticCharacterInduction.localComponentClass_hecke₂ μ w
  have e' := LocalHarmonicAnalysis.LinkedSegments.cl_out (ch φ)
  exact CharacterPairLocalMatching.gammaData_mul_one hφ ⟨1, _, μ.cusp.loc w, _, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (e ▸ c.pos) (e ▸ c.gp Gd),
    BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (e'.symm ▸ c'.pos) (e'.symm ▸ c'.gp Gd), e, e', h⟩
theorem eps_tw {w : AutomorphicTensorProduct.Pl L} {θ : Chr (ptV L w)} (hθ : Continuous θ) : ∃ (c : ℂ) (f : ℤ), ∀ (μ : Hecke L) P Pd ε, μ.Unr w →
    G.IsClassRankinSelbergData (x := ptV L w) (ψv w) (ch (θ * lch μ w)) (ch 1) P Pd ε → ∀ s, ε s = c * ((μ.loc w (unif w) : ℂ) * (qv w : ℂ) ^ (-s)) ^ f := by
  have Gd : GoodPsi (ptV L w) (ψv w) := WeilDeligneTheory.F.psi_good _
  have c := cuspidal_charClass hθ
  have c1 : Cu (ch (1 : Chr (ptV L w))) := cuspidal_charClass continuous_const
  obtain ⟨P0, Pd0, ε0, h0⟩ := G.exists_classRankinSelbergData Gd c.pos c1.pos (c.gp Gd) (c1.gp Gd)
  obtain ⟨k, f, -, hk⟩ := h0.mono Gd
  refine ⟨k, f, fun μ P Pd ε u h s => ?_⟩
  obtain ⟨z, hz⟩ := QuadraticCharacterInduction.unr_of_hecke u
  have := G.IsClassRankinSelbergData.tw (χ := nu _ z) (χ' := 1) (z := z) (CharacterPairLocalMatching.chr_mul_one _) (nu_cont z) continuous_const h0
  rw [twist_charClass, twist_charClass, mul_comm (nu _ z), ← hz, CharacterPairLocalMatching.chr_mul_one] at this
  have hu : ((μ.loc w (unif w) : ℂˣ) : ℂ) = ((qv w : ℝ) : ℂ) ^ (-z) := by
    have := QuadraticCharacterInduction.nu_unif (x := ptV L w) z
    rw [← hz] at this; exact this
  have q0 : (qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  rw [(G.uniq_aux Gd h (.inl this)).2.2, hu, ← Complex.cpow_add _ _ q0, ← Complex.cpow_int_mul]
  refine (hk _).trans ?_
  congr 2; ring
variable {S : Finset (AutomorphicTensorProduct.Pl L)}
theorem pol_eq (c : (S → ℤ) →₀ ℂ) (m : S → ℂˣ) (c0 : c ≠ 0) : ∃ c' : (S → ℤ) →₀ ℂ, c' ≠ 0 ∧ ∀ μ s, pol c' μ s =
    ∑ n ∈ c.support, c n * ∏ u : S, (m u * ((μ.loc u.1 (unif u.1) : ℂ) * (qv u.1 : ℂ) ^ (-s))) ^ n u := by
  refine ⟨Finsupp.onFinset c.support (fun n => c n * ∏ u : S, (m u : ℂ) ^ n u) fun n h => Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h),
    fun e => c0 (Finsupp.ext fun n => ?_), fun μ s => ?_⟩
  · have := DFunLike.congr_fun e n
    exact (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun u _ => zpow_ne_zero _ (m u).ne_zero)
  · rw [pol, Finsupp.onFinset_sum _ fun _ => zero_mul _]
    exact Finset.sum_congr rfl fun n _ => by simp only [mul_zpow (m _ : ℂ), Finset.prod_mul_distrib, mul_assoc]
theorem pol_dual (c : (S → ℤ) →₀ ℂ) (k : S → ℂ) (f : S → ℤ) : ∃ c' : (S → ℤ) →₀ ℂ, ∀ (μ : Hecke L) s, pol c' (μ.pow (-1)) (1 - s) =
    (∏ u : S, k u * ((μ.loc u.1 (unif u.1) : ℂ) * (qv u.1 : ℂ) ^ (-s)) ^ f u) * pol c μ s := by
  refine ⟨c.sum fun n a => Finsupp.single (-(n + f)) (a * ∏ u : S, k u * (qv u.1 : ℂ) ^ (-(n u + f u))), fun μ s => ?_⟩
  rw [pol, Finsupp.sum_sum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _, pol, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  beta_reduce
  rw [Finsupp.sum_single_index (zero_mul _), mul_assoc, mul_left_comm _ (c n), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
  have q0 : (qv u.1 : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ u.1).ne'
  have y0 : (μ.loc u.1 (unif u.1) : ℂ) * (qv u.1 : ℂ) ^ (-s) ≠ 0 := mul_ne_zero (Units.ne_zero _) (by simp [q0])
  have e : ((μ.pow (-1)).loc u.1 (unif u.1) : ℂ) * (qv u.1 : ℂ) ^ (-(1 - s)) =
      ((qv u.1 : ℂ) * ((μ.loc u.1 (unif u.1) : ℂ) * (qv u.1 : ℂ) ^ (-s)))⁻¹ := by
    rw [Hecke.loc_apply, Hecke.loc_apply, neg_sub, Complex.cpow_sub _ _ q0, Complex.cpow_neg, Complex.cpow_one]
    simp [Hecke.pow]; ring
  rw [e, mul_assoc, mul_assoc, ← zpow_add₀ y0, Pi.neg_apply, Pi.add_apply, _root_.inv_zpow', neg_neg, mul_zpow (qv u.1 : ℂ), ← mul_assoc ((qv u.1 : ℂ) ^ _),
    ← zpow_add₀ q0, neg_add_cancel, zpow_zero, one_mul, add_comm]
theorem pol_diff (c : (S → ℤ) →₀ ℂ) (μ : Hecke L) : Differentiable ℂ (pol c μ) := by
  refine Differentiable.fun_sum fun n _ => (differentiable_const _).mul (Differentiable.fun_finsetProd fun u _ s => ?_)
  have q0 : (qv u.1 : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ u.1).ne'
  exact ((differentiableAt_const _).mul (DifferentiableAt.const_cpow (by fun_prop) (.inl q0))).zpow (.inl (mul_ne_zero (Units.ne_zero _) (by simp [q0])))
theorem pol_bd (c : (S → ℤ) →₀ ℂ) {μ : Hecke L} (u : UH μ) (σ : ℝ) : ∃ C, ∀ s : ℂ, s.re = σ → ‖pol c μ s‖ ≤ C := by
  refine ⟨∑ n ∈ c.support, ‖c n‖ * ∏ u : S, (qv u.1 ^ (-σ)) ^ n u, fun s hs => (norm_sum_le _ _).trans (le_of_eq ?_)⟩
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, norm_prod]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  rw [norm_zpow, norm_mul, Hecke.loc_apply, u, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _), Complex.neg_re, hs]
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
variable {K : Type} [Field K] [NumberField K]
open RankinSelbergTheory (νA)
open LocalFactorsTheory (BddStrips)
variable {S A T : Finset (Pl K)} {α β : IdeleGroup₃ K →* ℂˣ} {s : ℂ} {Φ : V2 K → ℂ}
def xa (A : Finset (Pl K)) (α : IdeleGroup₃ K →* ℂˣ) (s : ℂ) (w : Pl K) : ℂ := if w ∈ A then 0 else xv α s w
def PairEulerPolynomial (B : Finset (Pl K)) (α β : IdeleGroup₃ K →* ℂˣ) (s : ℂ) : ℂ := ∏ v ∈ B, (1 - xv α s v) * (1 - xv β s v)
def HasPairEulerProduct (S A : Finset (Pl K)) (α β : IdeleGroup₃ K →* ℂˣ) (s a : ℂ) : Prop :=
  HasProd (fun v : {v // v ∉ S} => ((1 - xa A α s v) * (1 - xa A β s v))⁻¹) a
theorem PT_d (B : Finset (Pl K)) (α β) : Differentiable ℂ (PairEulerPolynomial B α β) := by
  have : ∀ α v, Differentiable ℂ fun s => 1 - xv (K := K) α s v := fun α v => (differentiable_const _).sub ((differentiable_const _).mul
    (Differentiable.const_cpow (by fun_prop) (.inl (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'))))
  exact Differentiable.fun_finsetProd fun v _ => (this α v).mul (this β v)
theorem one_sub_xv_ne_zero (h : ∀ a, ‖(α a : ℂ)‖ = 1) (hs : 0 < s.re) (v) : 1 - xv α s v ≠ 0 := sub_ne_zero.2 fun c => by simpa [← c] using norm_xv_lt_one h hs v
theorem eul (fz : DoubleTateEulerProduct) (a : UnC T α) (b : UnC T β) (e : S ⊆ A) (e' : A ⊆ T) (h : IsAdelicSchwartzBruhat Φ) (o : IsSphericalOutside T Φ) (hs : 1 < s.re) :
    ∃ x, HasPairEulerProduct S A α β s x ∧ DoubleTateIntegral Set.univ (νA K) α β Φ s = DoubleTateIntegral (IdelesUnitOutside T) (νA K) α β Φ s * PairEulerPolynomial (T \ A) α β s * x := by
  obtain ⟨y, -, hy, H⟩ := (fz K T (νA K) α β Φ inferInstance a b h o).2.2.1 s hs
  have hy' : HasProd (fun v : {v // v ∉ T} => ((1 - xa A α s v) * (1 - xa A β s v))⁻¹) y := by
    convert hy using 4 with v <;> exact congrArg _ (if_neg fun m => v.2 (e' m))
  refine ⟨_, hp_ext (f := fun v => ((1 - xa A α s v) * (1 - xa A β s v))⁻¹) (e.trans e') hy', ?_⟩
  rw [H, mul_assoc, ← mul_assoc (PairEulerPolynomial _ _ _ _), ← Finset.prod_subset (Finset.sdiff_subset_sdiff (le_refl T) e) fun v h1 h2 => by
    have : v ∈ A := by by_contra c; exact h2 (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 h1).1, c⟩)
    simp [xa, this], PairEulerPolynomial, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro v hv
  rw [xa, xa, if_neg (Finset.mem_sdiff.1 hv).2, if_neg (Finset.mem_sdiff.1 hv).2]
  exact mul_inv_cancel₀ (mul_ne_zero (one_sub_xv_ne_zero a.2.1 (by linarith) v) (one_sub_xv_ne_zero b.2.1 (by linarith) v))
theorem xa_le (h : ∀ a, ‖(α a : ℂ)‖ = 1) (v) : ‖xa A α s v‖ ≤ qv v ^ (-s.re) := by
  rw [xa]; split_ifs
  · rw [norm_zero]; exact Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le _
  · rw [xv, norm_mul, h, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), Complex.neg_re]
theorem unC_inv_character (a : UnC T α) : UnC T α⁻¹ := ⟨a.1.inv, fun x => by simp [a.2.1 x], fun w hw x hx => by simp [a.2.2 w hw x hx]⟩
theorem core (fz : DoubleTateEulerProduct) {J : Type} [Fintype J] {l : J → ℤ} {u : J → ℂ} (hu : ∀ j, (u j).re = 0) (a : UnC T α) (b : UnC T β) (e : S ⊆ A) (e' : A ⊆ T)
    (h : IsAdelicSchwartzBruhat Φ) (o : IsSphericalOutside T Φ) (h' : IsAdelicSchwartzBruhat (swappedFourierTransform Φ)) (o' : IsSphericalOutside T (swappedFourierTransform Φ)) {F p pd ε : ℂ → ℂ} {κ : ℂ} (κ0 : κ ≠ 0) (hF : IsDoubleTateContinuation (νA K) α β Φ F) (bF : BddStrips F)
    (hε : IsEntireUnitBoundedStrips ε) (dp : Differentiable ℂ pd) (bp : ∀ σ : ℝ, ∃ C, ∀ s : ℂ, s.re = σ → ‖p s‖ ≤ C) (bd : ∀ σ : ℝ, ∃ C, ∀ s : ℂ, s.re = σ → ‖pd s‖ ≤ C)
    (H1 : ∀ s : ℂ, 0 < s.re → DoubleTateIntegral (IdelesUnitOutside T) (νA K) α β Φ s * GG l u s * PairEulerPolynomial (T \ A) α β s = κ * p s)
    (H2 : ∀ s : ℂ, 0 < s.re → s.re < 1 → DoubleTateIntegral (IdelesUnitOutside T) (νA K) β⁻¹ α⁻¹ (swappedFourierTransform Φ) s * PairEulerPolynomial (T \ A) β⁻¹ α⁻¹ s * GG l (-u) s = ε (1 - s) * (κ * pd s)) :
    ∃ E Ed : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
      (∀ s : ℂ, 1 < s.re → ∃ x y, HasPairEulerProduct S A α β s x ∧ E s = p s * x ∧ HasPairEulerProduct S A β⁻¹ α⁻¹ s y ∧ Ed s = pd s * y) ∧
      ∀ s : ℂ, s.re < 1 → E s = GG l u s / GG l (-u) (1 - s) * ε s * Ed (1 - s) := by
  have H3 := id_half (σ := 0) (((fz K T (νA K) _ _ _ inferInstance (unC_inv_character b) (unC_inv_character a) h' o').1.mul (PT_d (T \ A) β⁻¹ α⁻¹).differentiableOn).mul
    (differentiable_GG l (-u)).differentiableOn) ((hε.1.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 1 - s)).mul (dp.const_mul κ)).differentiableOn
    le_rfl one_pos H2
  have key : ∀ s : ℂ, 1 < s.re → ∃ x y, HasPairEulerProduct S A α β s x ∧ F s * κ⁻¹ * GG l u s = p s * x ∧ HasPairEulerProduct S A β⁻¹ α⁻¹ s y ∧
      F (1 - s) * κ⁻¹ * GG l (-u) s * (ε (1 - s))⁻¹ = pd s * y := fun s hs => by
    obtain ⟨x, hx, ex⟩ := eul fz a b e e' h o hs
    obtain ⟨y, hy, ey⟩ := eul fz (unC_inv_character b) (unC_inv_character a) e e' h' o' hs
    have e1 := H1 s (by linarith)
    have e2 : _ * _ * _ = ε (1 - s) * (κ * pd s) := H3 s (by linarith)
    have := hε.2.2.2 (1 - s)
    refine ⟨x, y, hx, ?_, hy, ?_⟩
    · rw [hF.2.1 s hs, ex]; field_simp; linear_combination x * e1
    · rw [hF.2.2 (1 - s) (by simp; linarith), sub_sub_cancel, ey]; field_simp; linear_combination y * e2
  obtain ⟨h1, h2, h3, h4, h5⟩ := exists_entire_functional_equation_gamma_ratio (l := l) hu (F := fun s => F s * κ⁻¹) (hF.1.mul_const _) (bdd_mul bF (bdd_c _)) hε.1 hε.2.1 hε.2.2.1 hε.2.2.2
    (fun _ => rfl) (fun _ => rfl) fun σ hσ => by
      obtain ⟨C, hC⟩ := eul_bd fz h o (e.trans e') (σ := σ) (by linarith)
      obtain ⟨C1, h1⟩ := bp σ
      obtain ⟨C2, h2⟩ := bd σ
      refine ⟨(|C1| + |C2|) * C, fun s hs => ?_⟩
      obtain ⟨x, y, hx, ex, hy, ey⟩ := key s (by linarith)
      subst hs
      have bx := hC _ _ x (fun v _ => ⟨xa_le a.2.1 v, xa_le b.2.1 v⟩) hx
      have by' := hC _ _ y (fun v _ => ⟨xa_le (unC_inv_character b).2.1 v, xa_le (unC_inv_character a).2.1 v⟩) hy
      have := abs_nonneg C1; have := abs_nonneg C2
      rw [ex, ey, norm_mul, norm_mul]
      exact ⟨mul_le_mul (by linarith [h1 s rfl, le_abs_self C1]) bx (norm_nonneg _) (by positivity),
        mul_le_mul (by linarith [h2 s rfl, le_abs_self C2]) by' (norm_nonneg _) (by positivity)⟩
  exact ⟨_, _, h1, h2, h3, h4, key, h5⟩
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open RankinSelbergTheory (νA)
open LocalFactorsTheory (BddStrips)
variable {L : Fld} [NumberField L]
theorem continuous_localCharacter {χ : IdeleGroup₃ L →* ℂˣ} (h : Continuous χ) (w : AutomorphicTensorProduct.Pl L) : Continuous (lc1 χ w) := h.comp (continuous_localIdeleInclusion w)
theorem exists_local_factors_epsilon_eq_one (lc : CharacterLocalFactors) {χ : IdeleGroup₃ L →* ℂˣ} (c : Continuous χ) (u : ∀ v (x : (Fv L v)ˣ), ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ v x) = 1) {ν : Hecke L}
    {A : Finset (AutomorphicTensorProduct.Pl L)} {w : AutomorphicTensorProduct.Pl L} (hA : w ∉ A ↔ ν.Unr w) {P Pd ε} (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 χ w)).out.2 (ψv w) P Pd ε) :
    (∀ s, evq w P s = 1 - xa A (χ * ν.χ) s w ∧ evq w Pd s = 1 - xa A (χ * ν.χ)⁻¹ s w) ∧
      (w ∉ A → (∀ x, (∀ y, ‖y‖ ≤ 1 → LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w (x * y) = 1) ↔ ‖x‖ ≤ 1) → ε = 1) := by
  obtain ⟨h1, h2⟩ := (lc L w _ ν (continuous_localCharacter c w)).2 P Pd ε h
  by_cases m : w ∈ A
  · have : ¬ ν.Unr w := fun e => hA.2 e m
    simp only [Hecke.Unr, not_forall] at this
    obtain ⟨x, hx, e⟩ := this
    obtain ⟨rfl, rfl⟩ := h2 ⟨x, hx, by rwa [show lc1 χ w x = 1 from u w x hx, one_mul]⟩
    exact ⟨fun s => by simp [evq, xa, m], fun c => (c m).elim⟩
  · obtain ⟨rfl, rfl, e⟩ := h1 fun x hx => by rw [show lc1 χ w x = 1 from u w x hx, hA.1 m x hx, one_mul]
    refine ⟨fun s => ?_, fun _ => e⟩
    have : lc1 χ w (unif w) = χ (localIdeleEmbedding₂ w (unif w)) := rfl
    simp [evq, xa, m, xv, Hecke.loc_apply, this]
theorem inf_prod (ν : Hecke L) (x : CP L → ℂˣ) : ν.χ ((1, x), 1) = ∏ w, ν.co w (x w) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  exact map_prod (ν.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))) _ _
theorem prod_complexGammaFactor_eq (l : Fin 2 → CP L → ℤ) (u : Fin 2 → CP L → ℂ) (s : ℂ) : ∏ w, ∏ i, gC (l i w) (u i w) s =
    GG (fun j : Fin 2 × CP L => l j.1 j.2) (fun j => u j.1 j.2) s / GG (fun j : Fin 2 × CP L => l j.1 j.2) (-fun j => u j.1 j.2) (1 - s) *
      ∏ j : Fin 2 × CP L, Complex.I ^ (l j.1 j.2).natAbs := by
  rw [Finset.prod_comm, ← Fintype.prod_prod_type', GG, GG, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [gC, sub_eq_add_neg (1 - s), Pi.neg_apply]; ring
variable {S : Finset (AutomorphicTensorProduct.Pl L)}
theorem zval [IsEmpty (RP L)] : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ {R T : Finset (AutomorphicTensorProduct.Pl L)} {ζ α β s} {l : Fin 2 → CP L → ℤ} {t : Fin 2 → CP L → ℝ} (c : (S → ℤ) →₀ ℂ)
    {Φ : V2 L → ℂ}, HasRamificationType (S ∪ R) ζ α → HasRamificationType (S ∪ R) ζ β → S ∪ R ⊆ T → 0 < s.re →
    (∀ x : CP L → ℂˣ, (α ((1, x), 1) : ℂ) = ∏ w, chC (l 0 w) (t 0 w * Complex.I) (x w)) →
    (∀ x : CP L → ℂˣ, (β ((1, x), 1) : ℂ) = ∏ w, chC (l 1 w) (t 1 w * Complex.I) (x w)) →
    (∀ p, Φ p = (gI (l 0) (p 0).1 * ∑ n ∈ c.support, c n * TwistedUnitProductIndicator (S ∪ R) ζ (extendPlacesByZero S n) (p 0).2) *
        (gI (l 1) (p 1).1 * ∑ i ∈ ({()} : Finset _root_.Unit), 1 * TwistedUnitProductIndicator (S ∪ R) ζ 0 (p 1).2)) →
    DoubleTateIntegral (IdelesUnitOutside T) (νA L) α β Φ s * GG (fun j : Fin 2 × CP L => l j.1 j.2) (fun j => t j.1 j.2 * Complex.I) s * PairEulerPolynomial (T \ (S ∪ R)) α β s =
      κ * ∑ n ∈ c.support, c n * ∏ u : S, xv α s u ^ n u := by
  obtain ⟨κ, κ0, h⟩ := z1 L
  refine ⟨κ * κ, mul_ne_zero κ0 κ0, ?_⟩
  intro R T ζ α β s l t c Φ a b e hs ha hb hΦ
  have e1 := h c.support c (extendPlacesByZero S) a e hs ha
  have e2 := h {()} (fun _ => 1) (fun _ => 0) b e hs hb
  have e3 : ∀ n : S → ℤ, ∏ v ∈ S ∪ R, xv α s v ^ extendPlacesByZero S n v = ∏ u : S, xv α s u ^ n u := fun n => by
    rw [← Finset.prod_subset Finset.subset_union_left fun v _ hv => by rw [extendPlacesByZero, dif_neg hv, zpow_zero], ← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun u _ => by rw [extendPlacesByZero, dif_pos u.2]
  simp only [e3] at e1
  rw [Finset.sum_singleton (fun _ => (1 : ℂ) * ∏ v ∈ S ∪ R, _), Finset.prod_eq_one (s := S ∪ R) fun v _ => zpow_zero _, mul_one, mul_one] at e2
  rw [doubleTateIntegral_eq_mul _ _ (f := fun x => gI (l 0) x.1 * ∑ n ∈ c.support, c n * TwistedUnitProductIndicator (S ∪ R) ζ (extendPlacesByZero S n) x.2)
    (g := fun x => gI (l 1) x.1 * ∑ i ∈ ({()} : Finset _root_.Unit), 1 * TwistedUnitProductIndicator (S ∪ R) ζ 0 x.2) hΦ, GG, Fintype.prod_prod_type, Fin.prod_univ_two, PairEulerPolynomial,
    Finset.prod_mul_distrib, mul_assoc κ, ← e1]
  conv_rhs => rw [← e2]
  ring
theorem nice (sb : SchwartzTwoVariableClosure) (m1 : M1) (fz : DoubleTateEulerProduct) (lt : TateLocalFunctionalEquations) (lc : CharacterLocalFactors) [IsTotallyComplex L] (C : UnitaryIdeleCharacterPair L) {l t} (ar : ArC C l t) {ξ} {c : (S → ℤ) →₀ ℂ}
    (rm : ∀ w ∈ S, Ram (ξ w)) (c0 : c ≠ 0) (hD : ∀ Φ, Away S Φ → PuI Φ → ∀ t, D0 C (tr1 t (shellTestFunction S ξ c * Φ))) {ν₀ : Hecke L} (f0 : Fin0 ν₀) (u0 : UH ν₀)
    (op : Opp S ξ ν₀.χ) (φ : CD S 2) (hφ : ∀ w, φ.D w = {ch (lc1 (C.χ₁ * ν₀.χ) w), ch (lc1 (C.χ₂ * ν₀.χ) w)}) :
    Nice2P φ 2 fun w l' r s => gC (l 0 w + l') (t 0 w * Complex.I + r * Complex.I) s * gC (l 1 w + l') (t 1 w * Complex.I + r * Complex.I) s := by
  have : IsEmpty (RP L) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have Gd : ∀ w : AutomorphicTensorProduct.Pl L, GoodPsi (ptV L w) (ψv w) := fun w => WeilDeligneTheory.F.psi_good _
  obtain ⟨κ, κ0, hκ⟩ := zval (S := S)
  obtain ⟨c1, c10, hc1⟩ := pol_eq c (fun u => (C.χ₁ * ν₀.χ) (localIdeleEmbedding₂ u.1 (unif u.1))) c0
  choose k1 f1 hk1 using fun w => eps_tw (continuous_localCharacter (χ := C.χ₁ * ν₀.χ) (C.c₁.mul ν₀.cont) w)
  choose k2 f2 hk2 using fun w => eps_tw (continuous_localCharacter (χ := C.χ₂ * ν₀.χ) (C.c₂.mul ν₀.cont) w)
  obtain ⟨c2, hc2⟩ := pol_dual c1 (fun u => k1 u * k2 u) fun u => f1 u + f2 u
  refine ⟨c1, c2, c10, fun μ e' t' l' r uμ nμ at' => ?_⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Hecke L, ∀ x, ν.χ x = ν₀.χ x * μ.χ x := ⟨ν₀.mul μ, fun _ => rfl⟩
  have uν : UH ν := fun x => by rw [hν, Units.val_mul, norm_mul, u0, uμ, one_mul]
  have aν : AtInf ν e' t' l' r := ⟨fun w => isEmptyElim w, fun w x => by
    rw [← at'.2 w x]; exact congrArg _ ((hν _).trans ((congrArg (· * _) (f0.2 _)).trans (one_mul _)))⟩
  have oν : ∀ w ∈ S, ∀ x : (Fv L w)ˣ, ‖x.val‖ = 1 → ν.χ (localIdeleEmbedding₂ w x) * ξ w x = 1 := fun w hw x hx => by
    rw [hν, ← μ.loc_apply, nμ w hw x hx, mul_one, op w hw x hx]
  obtain ⟨R, dR, hA⟩ : ∃ R : Finset (AutomorphicTensorProduct.Pl L), Disjoint S R ∧ ∀ w, w ∉ S ∪ R ↔ ν.Unr w := by
    refine ⟨(eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae ν)).toFinset \ S, Finset.disjoint_sdiff, fun w => ?_⟩
    simp only [Finset.union_sdiff_self_eq_union, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not]
    refine ⟨fun h => h.2, fun h => ⟨fun m => ?_, h⟩⟩
    obtain ⟨x, hx, e⟩ := (rm w m).2.2
    have := oν w m x hx
    rw [← ν.loc_apply, h x hx, one_mul] at this
    exact e this
  let ζ : ∀ w : AutomorphicTensorProduct.Pl L, (Fv L w)ˣ →* ℂˣ := fun w => if w ∈ S then ξ w else (ν.loc w)⁻¹
  have ty : ∀ χ : IdeleGroup₃ L →* ℂˣ, Continuous χ → (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ v (x : (Fv L v)ˣ), ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ v x) = 1) → HasRamificationType (S ∪ R) ζ (χ * ν.χ) :=
    fun χ a b d => ⟨a.mul ν.cont, fun x => by simp [b x, uν x], fun v x hx => by
      rw [MonoidHom.mul_apply, d v x hx, one_mul]
      refine ⟨fun _ => ?_, fun m => by rw [← ν.loc_apply]; exact (hA v).1 m x hx⟩
      simp only [ζ]; split_ifs with m
      exacts [oν v m x hx, by simp [ν.loc_apply]]⟩
  have ty1 := ty _ C.c₁ C.u₁ fun v x h => (C.unr v x h).1
  have ty2 := ty _ C.c₂ C.u₂ fun v x h => (C.unr v x h).2
  obtain ⟨Φ', a1, a2, sΦ, hΦ⟩ := test (ζ := ζ) dR (fun w hw => if_pos hw) (fun w _ => by
    simp only [ζ]; split_ifs with m
    exacts [(rm w m).1, (ν.loc_cont w).inv]) c fun i w => l i w + l' w
  have dΦ := hD Φ' a1 a2
  generalize shellTestFunction S ξ c * Φ' = Φ at sΦ hΦ dΦ
  obtain ⟨F, hF, bF⟩ := ent sb m1 C uν sΦ dΦ
  obtain ⟨sΦ', -, -, -, ev, -⟩ := sb L Φ sΦ
  obtain ⟨T, ⟨o, o'⟩, hT⟩ := (ev.and (eventually_ge_atTop (S ∪ R))).exists
  have hT : S ∪ R ⊆ T := hT
  have ST : S ⊆ T := Finset.subset_union_left.trans hT
  choose P1 D1 ε1 L1 using fun w => (lc L w _ ν (continuous_localCharacter C.c₁ w)).1
  choose P2 D2 ε2 L2 using fun w => (lc L w _ ν (continuous_localCharacter C.c₂ w)).1
  have tr : ∀ (χ : IdeleGroup₃ L →* ℂˣ) w, lc1 χ w * lch ν w = lc1 (χ * ν₀.χ) w * lch μ w := fun χ w => MonoidHom.ext fun x => by
    show χ _ * ν.loc w x = χ _ * ν₀.χ _ * μ.loc w x
    rw [ν.loc_apply, μ.loc_apply, hν, mul_assoc]; rfl
  have g1 := fun w => tr _ w ▸ gamma_data_of_local_functional_equation (continuous_localCharacter C.c₁ w) (L1 w)
  have g2 := fun w => tr _ w ▸ gamma_data_of_local_functional_equation (continuous_localCharacter C.c₂ w) (L2 w)
  have q1 := fun w => exists_local_factors_epsilon_eq_one lc C.c₁ (fun v x h => (C.unr v x h).1) (hA w) (L1 w)
  have q2 := fun w => exists_local_factors_epsilon_eq_one lc C.c₂ (fun v x h => (C.unr v x h).2) (hA w) (L2 w)
  have pt : ∀ (α β : IdeleGroup₃ L →* ℂˣ) s, ∏ w ∈ T, (1 - xa (S ∪ R) α s w) * (1 - xa (S ∪ R) β s w) = PairEulerPolynomial (T \ (S ∪ R)) α β s := fun α β s => by
    rw [← Finset.prod_subset Finset.sdiff_subset fun v h1 h2 => by
      have : v ∈ S ∪ R := by by_contra c; exact h2 (Finset.mem_sdiff.2 ⟨h1, c⟩)
      rw [xa, xa, if_pos this, if_pos this]; simp]
    exact Finset.prod_congr rfl fun v hv => by rw [xa, xa, if_neg (Finset.mem_sdiff.1 hv).2, if_neg (Finset.mem_sdiff.1 hv).2]
  have ai : ∀ x : CP L → ℂˣ, (((C.χ₁ * ν.χ) ((1, x), 1) : ℂ) = ∏ w, chC (l 0 w + l' w) ((t 0 w + r w : ℝ) * Complex.I) (x w)) ∧
      ((C.χ₂ * ν.χ) ((1, x), 1) : ℂ) = ∏ w, chC (l 1 w + l' w) ((t 1 w + r w : ℝ) * Complex.I) (x w) := fun x => by
    simp only [MonoidHom.mul_apply, Units.val_mul, ar x, inf_prod, Units.coe_prod, aν.2, ← Finset.prod_mul_distrib,
      fun w k k' u u' => CyclicBaseChange.I.PolynomialSections.complexCharacter_mul_complexCharacter k k' u u' (x w).ne_zero, Complex.ofReal_add, add_mul, and_self]
  have H1 : ∀ s : ℂ, 0 < s.re → _ = κ * pol c1 μ s := fun s hs =>
    (hκ (l := fun i w => l i w + l' w) (t := fun i w => t i w + r w) c ty1 ty2 hT hs (fun x => (ai x).1) (fun x => (ai x).2) hΦ).trans (by
      rw [hc1]; simp only [xv, MonoidHom.mul_apply, hν, μ.loc_apply, Units.val_mul, mul_assoc])
  have hu : ∀ j : Fin 2 × CP L, (((t j.1 j.2 + r j.2 : ℝ) : ℂ) * Complex.I).re = 0 := fun j => by simp
  have mε := (isEntireUnitBoundedStrips_const (c := ∏ j : Fin 2 × CP L, Complex.I ^ (l j.1 j.2 + l' j.2).natAbs) (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ Complex.I_ne_zero)).mul
    (isEntireUnitBoundedStrips_prod (T \ S) fun w => (isEntireUnitBoundedStrips_of_monomial ((g1 w).mono (Gd w))).mul (isEntireUnitBoundedStrips_of_monomial ((g2 w).mono (Gd w))))
  have gc := prod_complexGammaFactor_eq (fun i w => l i w + l' w) fun i w => ((t i w + r w : ℝ) : ℂ) * Complex.I
  obtain ⟨E, Ed, h1, h2, h3, h4, h5, h6⟩ := core fz hu (ty1.unc hT) (ty2.unc hT) Finset.subset_union_left hT sΦ o sΦ' o' κ0 hF bF mε
    (pol_diff c2 (μ.pow (-1))) (pol_bd c1 uμ) (pol_bd c2 fun x => by simp [Hecke.pow, uμ x]) H1 fun s s0 s1 => by
      obtain ⟨s, rfl⟩ : ∃ s', s = 1 - s' := ⟨1 - s, by ring⟩
      simp only [Complex.sub_re, Complex.one_re] at s0 s1
      have e := lt L C l t ν e' t' l' r T (νA L) ![P1, P2] ![D1, D2] ![ε1, ε2] ar uν aν inferInstance
        ⟨ν.cont, uν, fun w hw x hx => by rw [← ν.loc_apply]; exact (hA w).1 (fun m => hw (hT m)) x hx⟩ (fun w _ => ⟨L1 w, L2 w⟩) Φ sΦ o s
        (by linarith) (by linarith)
      simp only [← Complex.ofReal_add, gc] at e
      simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one, q1, q2, mul_mul_mul_comm (ε1 _ _), mul_comm (1 - xa _ (C.χ₁ * ν.χ)⁻¹ _ _),
        pt, Finset.prod_mul_distrib (f := fun w => ε1 w s * ε2 w s)] at e
      have eS : ∏ w ∈ S, ε1 w s * ε2 w s = ∏ u : S, k1 u * k2 u * ((μ.loc u.1 (unif u.1) : ℂ) * (qv u.1 : ℂ) ^ (-s)) ^ (f1 u + f2 u) := by
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [hk1 u μ _ _ _ (nμ u u.2) (g1 u), hk2 u μ _ _ _ (nμ u u.2) (g2 u), zpow_add₀ (mul_ne_zero (Units.ne_zero _) (by simp [SymplecticTransfer.residueCard_ne_zero₄]))]; ring
      have n := GG_ne_zero (fun j : Fin 2 × CP L => l j.1 j.2 + l' j.2) (u := -fun j => ((t j.1 j.2 + r j.2 : ℝ) : ℂ) * Complex.I) (fun j => by simp)
        (s := 1 - s) (by simpa using s0)
      rw [e, sub_sub_cancel, hc2, ← eS, ← Finset.prod_sdiff ST, mul_left_comm κ, ← H1 s (by linarith)]
      generalize GG (J := Fin 2 × CP L) _ (-_) (1 - s) = X at n ⊢
      generalize GG (J := Fin 2 × CP L) _ _ s = Y
      field_simp
  refine ⟨E, Ed, h1, h2, h3, h4, fun P Pd ε hL => ?_⟩
  have w1 := fun w hw => G.uniq_aux (Gd w) (gamma_data_of_local_functional_equation (continuous_localCharacter (χ := C.χ₁ * ν₀.χ) (C.c₁.mul ν₀.cont) w) (hL w hw _ (by rw [hφ]; simp))) (.inl (g1 w))
  have w2 := fun w hw => G.uniq_aux (Gd w) (gamma_data_of_local_functional_equation (continuous_localCharacter (χ := C.χ₂ * ν₀.χ) (C.c₂.mul ν₀.cont) w) (hL w hw _ (by rw [hφ]; simp))) (.inl (g2 w))
  refine ⟨fun s hs => ?_, fun s _ hs => ?_⟩
  · obtain ⟨x, y, hx, ex, hy, ey⟩ := h5 s (by linarith)
    refine ⟨x, y, ?_, ex, ?_, ey⟩
    · refine HasProd.congr_fun hx fun v => congrArg _ ?_
      simp [hφ, w1 v v.2, w2 v v.2, q1, q2]
    · refine HasProd.congr_fun hy fun v => congrArg _ ?_
      rw [mul_comm]; simp [hφ, w1 v v.2, w2 v v.2, q1, q2]
  · have : ∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a s).prod = ∏ w ∈ T \ S, ε1 w s * ε2 w s := by
      rw [finprod_congr (g := fun v : {v // v ∉ S} => ε1 v s * ε2 v s) fun v => by simp [hφ, w1 v v.2, w2 v v.2],
        finprod_subtype_eq_finprod_cond (f := fun v => ε1 v s * ε2 v s)]
      refine finprod_cond_eq_prod_of_cond_iff _ fun {v} hv => ?_
      refine ⟨fun m => Finset.mem_sdiff.2 ⟨by_contra fun n => hv ?_, m⟩, fun m => (Finset.mem_sdiff.1 m).2⟩
      simp [(q1 v).2 (fun m => n (hT m)) (o.1 v n), (q2 v).2 (fun m => n (hT m)) (o.1 v n)]
    have g := gc s
    simp only [Fin.prod_univ_two, Complex.ofReal_add, add_mul] at g
    rw [h6 s hs, this, g]
    simp only [Complex.ofReal_add, add_mul, mul_assoc]
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open SymplecticTransfer (qv unif)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open RankinSelbergTheory (νA)
open LocalFactorsTheory (BddStrips)
variable {L : Fld} [NumberField L]
namespace AutomorphyTestFunctions
theorem mem_integralUnits_iff_norm_eq_one {x : Pt} {u : x.Kˣ} : u ∈ F.CompletionUnits x.v ↔ ‖(u : x.K)‖ = 1 :=
  ⟨fun hu => by
    have := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := x) u
    rw [F.mem_completionUnits_iff_ord.1 hu, neg_zero, zpow_zero] at this; exact this, fun h => F.mem_completionUnits_iff_ord.2 (LocalCoefficients.Loc.od_eq_of_norm_eq₂ (by rw [h]; simp))⟩
theorem exists_finiteOrder_char_mul_eq_one_on_units {x : Pt} {ξ : Chr x} (c : Continuous ξ) : ∃ θ : Chr x, Continuous θ ∧ (∃ n, 0 < n ∧ ∀ a, θ a ^ n = 1) ∧
    ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → θ u * ξ u = 1 := by
  obtain ⟨z, hz⟩ := QuadraticCharacterInduction.exists_q x (ξ (unif x.v)).ne_zero
  have ct : Continuous (nu x z * ξ⁻¹ : Chr x) := (nu_cont z).mul (QuadraticCharacterInduction.cont_inv c)
  have e : (nu x z * ξ⁻¹ : Chr x) (unif x.v) = 1 := by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one]; exact Units.ext ((QuadraticCharacterInduction.nu_unif z).trans hz)
  refine ⟨_, ct, ?_, fun u hu => by rw [MonoidHom.mul_apply, QuadraticCharacterInduction.nu_unit z (mem_integralUnits_iff_norm_eq_one.2 hu)]; simp⟩
  generalize (nu x z * ξ⁻¹ : Chr x) = θ at ct e
  obtain ⟨m, m0, hm⟩ := WeilDeligneTheory.R.exists_pow_units_mem_of_isOpen (ClassFieldsTheory.D.open_ker ct)
  refine ⟨m, m0, fun a => ?_⟩
  have : θ _ = 1 := (hm _ (F.split (LocalCoefficients.Loc.od_uniformizer x) a)).1
  rwa [map_pow, map_mul, map_zpow, e, _root_.one_zpow, mul_one] at this
theorem unr_z {x : Pt} {φ : Chr x} (h : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → φ u = 1) (u : ∀ a, ‖(φ a : ℂ)‖ = 1) :
    ∃ z : ℂ, z.re = 0 ∧ φ = nu x z ∧ (qv x.v : ℂ) ^ (-z) = φ (unif x.v) := by
  obtain ⟨z, rfl⟩ := QuadraticCharacterInduction.unr_iff.2 fun u hu => h u (mem_integralUnits_iff_norm_eq_one.1 hu)
  exact ⟨z, QuadraticCharacterInduction.re_of_norm (x := x) (by rw [← QuadraticCharacterInduction.nu_unif]; exact u _), rfl, (QuadraticCharacterInduction.nu_unif z).symm⟩
theorem mat (I : AutomorphicTensorProduct.In) (C : UnitaryIdeleCharacterPair L) {S : Finset (AutomorphicTensorProduct.Pl L)} {A : Isob L} (r : rank A = 2)
    (h : ∀ w ∉ S, isobaricSupport A w = {ch (lc1 C.χ₁ w), ch (lc1 C.χ₂ w)}) : Mat C S A := by
  have key : ∀ w ∉ S, (∀ π ∈ A, (π.f.loc w).Sph ∧ ‖(sat (π.f.loc w)).prod‖ = 1) ∧
      (isobaricSupport A w).map QuadraticCharacterInduction.gq = {(C.χ₁ (localIdeleEmbedding₂ w (unif w)) : ℂ), (C.χ₂ (localIdeleEmbedding₂ w (unif w)) : ℂ)} := fun w hw => by
    obtain ⟨z1, r1, e1, v1⟩ := unr_z (φ := lc1 C.χ₁ w) (fun u hu => (C.unr w u hu).1) fun a => C.u₁ _
    obtain ⟨z2, r2, e2, v2⟩ := unr_z (φ := lc1 C.χ₂ w) (fun u hu => (C.unr w u hu).2) fun a => C.u₂ _
    refine ⟨fun π m => ?_, ?_⟩
    · have : ∀ a ∈ supp (localComponentClass π.f w), ∃ z : ℂ, z.re = 0 ∧ a = ch (nu _ z) := fun a ha => by
        have : a ∈ isobaricSupport A w := Multiset.mem_bind.2 ⟨π, m, ha⟩
        rw [h w hw, e1, e2] at this
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
        rcases this with rfl | rfl
        exacts [⟨_, r1, rfl⟩, ⟨_, r2, rfl⟩]
      choose! z z0 hz using this
      have zz : ∀ y ∈ (supp (localComponentClass π.f w)).map z, y.re = 0 := fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy; exact z0 a ha
      obtain ⟨s1, s2⟩ := (I.glob L π.rk π.f w π.2).2.2.2.2.2.2.2.2.2.2.1 ((supp (localComponentClass π.f w)).map z) (by
        rw [Multiset.map_map]; exact (Multiset.map_id _).symm.trans (Multiset.map_congr rfl hz)) fun y hy y' hy' => by simp [zz y hy, zz y' hy']
      refine ⟨s1, ?_⟩
      rw [s2]
      refine Multiset.prod_induction (fun y : ℂ => ‖y‖ = 1) _ (fun a b ha hb => by rw [norm_mul, ha, hb, one_mul]) norm_one fun a ha => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _), Complex.neg_re, zz y hy, neg_zero, Real.rpow_zero]
    · rw [h w hw, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      conv_lhs => rw [e1, e2, QuadraticCharacterInduction.satakeValue_normPow, QuadraticCharacterInduction.satakeValue_normPow, v1, v2]
      rfl
  refine ⟨fun π m => ?_, r, fun w hw => ?_⟩
  · obtain ⟨w, h1, h2⟩ := ((UnitarityOfLifts.glob_sph I.glob (UnitarityOfLifts.U π)).and S.finite_toSet.eventually_cofinite_notMem).exists
    have := UnitarityOfLifts.sum_y I.glob I.exp {π} w (fun π' e => by rw [Multiset.mem_singleton.1 e]; exact h1)
      (by rw [QuadraticCharacterInduction.satake_isobaric_singleton₃]; exact ((key w h2).1 π m).2)
    rw [Finset.sum_coe_sort (({π} : Isob L).toEnumFinset) fun i => UnitarityOfLifts.yy i.1 * i.1.rk] at this
    have hy : UnitarityOfLifts.yy π = 0 := by
      have e : ({π} : Isob L).toEnumFinset = {(π, 0)} := by
        ext ⟨a, n⟩; by_cases e : a = π <;> simp [Multiset.mem_toEnumFinset, e]
      rw [e, Finset.sum_singleton] at this
      exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast π.2.ne')
    rw [UnitarityOfLifts.f_eq π, hy, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; exact UnitarityOfLifts.unitaryNormalisation_unitary π
  · have s : SphI A w := fun π m => ((key w hw).1 π m).1
    exact ⟨s, (QuadraticCharacterInduction.satake_eq_map_support_of_spherical I.glob A w s).trans (key w hw).2⟩
theorem prod_single (l : CP L → ℤ) (u : CP L → ℂ) (w : CP L) (z : ℂˣ) :
    ∏ v, chC (l v) (u v) ((Pi.mulSingle w z : CP L → ℂˣ) v) = chC (l w) (u w) z := by
  rw [Finset.prod_eq_single w (fun v _ hv => by simp [Pi.mulSingle_eq_of_ne hv, chC]) (by simp), Pi.mulSingle_eq_same]
end AutomorphyTestFunctions
open AutomorphyTestFunctions in
theorem aut1 (I : AutomorphicTensorProduct.In) (sb : SchwartzTwoVariableClosure) (m1 : M1) (fz : DoubleTateEulerProduct) (lt : TateLocalFunctionalEquations) (lc : CharacterLocalFactors) (cp : ConverseTheoremGL2Polynomial) : ConverseTheoremAutomorphy := by
  intro k L _ _ _ h C₀ C l t S ξ c _ ar ne rm c0 hD
  have : IsTotallyComplex L := letI := (incl h).toAlgebra; isTotallyComplex_of_algebra k L
  choose θ t1 t2 t3 using fun w : AutomorphicTensorProduct.Pl L => exists_finiteOrder_char_mul_eq_one_on_units (x := ptV L w) (ξ := if w ∈ S then ξ w else 1) (by
    split_ifs with m
    exacts [(rm w m).1, continuous_const])
  obtain ⟨ν, f0, hν⟩ := AutomorphicTensorProduct.TensorLocalData.glob_S S θ t1 t2
  have u0 : UH ν := AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order f0
  have op : Opp S ξ ν.χ := fun w hw u hu => by
    have := t3 w u hu
    rwa [if_pos hw, ← hν w hw, localCharacter_apply] at this
  have c1 := continuous_localCharacter (χ := C.χ₁ * ν.χ) (C.c₁.mul ν.cont)
  have c2 := continuous_localCharacter (χ := C.χ₂ * ν.χ) (C.c₂.mul ν.cont)
  have n1 : ∀ a, ‖((C.χ₁ * ν.χ) a : ℂ)‖ = 1 := fun a => by simp [C.u₁ a, u0 a]
  have n2 : ∀ a, ‖((C.χ₂ * ν.χ) a : ℂ)‖ = 1 := fun a => by simp [C.u₂ a, u0 a]
  have mem : ∀ w, ∀ a ∈ ({ch (lc1 (C.χ₁ * ν.χ) w), ch (lc1 (C.χ₂ * ν.χ) w)} : Multiset (Cl (ptV L w))),
      ∃ φ : Chr (ptV L w), Continuous φ ∧ (∀ u, ‖(φ u : ℂ)‖ = 1) ∧ a = ch φ ∧ (ν.Unr w → ∀ u : (Fv L w)ˣ, ‖u.val‖ = 1 → φ u = 1) := fun w a ha => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, c1 w, fun _ => n1 _, rfl, fun e u hu => show C.χ₁ (localIdeleEmbedding₂ w u) * ν.χ (localIdeleEmbedding₂ w u) = 1 from by
        rw [← ν.loc_apply, e u hu, mul_one]; exact (C.unr w u hu).1⟩
    · exact ⟨_, c2 w, fun _ => n2 _, rfl, fun e u hu => show C.χ₂ (localIdeleEmbedding₂ w u) * ν.χ (localIdeleEmbedding₂ w u) = 1 from by
        rw [← ν.loc_apply, e u hu, mul_one]; exact (C.unr w u hu).2⟩
  let φ : CD S 2 := ⟨fun w => {ch (lc1 (C.χ₁ * ν.χ) w), ch (lc1 (C.χ₂ * ν.χ) w)}, fun w _ => ⟨fun a ha => by
      obtain ⟨ψ, c, -, rfl, -⟩ := mem w a ha
      exact ⟨(cuspidal_charClass c).pos, (cuspidal_charClass c).gp (WeilDeligneTheory.F.psi_good _)⟩, by simp [rk, dim_charClass (c1 w), dim_charClass (c2 w)]⟩,
    0, (LocalCoefficients.BaseChangeRankOne.unr_ae ν).mono fun w hw a ha => by
      obtain ⟨ψ, -, u, rfl, e⟩ := mem w a ha
      obtain ⟨z, z0, rfl, -⟩ := unr_z (e hw) u
      exact ⟨z, by simp [z0], rfl⟩⟩
  have bs : ∀ w, (φ.D w).bind supp = φ.D w := fun w => QuadraticCharacterInduction.bind_support_of_characters fun a ha => (mem w a ha).imp fun ψ e => ⟨e.1, e.2.2.1⟩
  let om : Hecke L := ⟨(C.χ₁ * ν.χ) * (C.χ₂ * ν.χ), (C.c₁.mul ν.cont).mul (C.c₂.mul ν.cont), fun a => by
    simp only [MonoidHom.mul_apply, ν.triv, mul_one, C.rat]⟩
  choose W hW using fun w => psc (l 0 w) (l 1 w) (t 0 w * Complex.I) (t 1 w * Complex.I) 0 (om.co w) (by simp) (by simp) (by norm_num) fun z => by
    have e := ar (Pi.mulSingle w z)
    rw [prod_single, prod_single] at e
    rw [← CyclicBaseChange.I.PolynomialSections.complexCharacter_mul_complexCharacter _ _ _ _ z.ne_zero, ← e.1, ← e.2, ← Units.val_mul]
    exact congrArg _ (show C.χ₁ (_, 1) * ν.χ (_, 1) * (C.χ₂ (_, 1) * ν.χ (_, 1)) = _ from by
      rw [f0.2, mul_one, mul_one]; rfl)
  obtain ⟨A, r, hA⟩ := cp L S φ om 2 W _ ne (fun a => by
      show ‖(((C.χ₁ * ν.χ) a * (C.χ₂ * ν.χ) a : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_mul, norm_mul, n1, n2, one_mul])
    (fun w _ => ⟨QuadraticCharacterInduction.irr_unit (WeilDeligneTheory.F.psi_good _) fun a ha => (mem w a ha).imp fun ψ e => ⟨e.1, e.2.1, e.2.2.1⟩, by
      rw [bs]
      simp only [φ, Multiset.insert_eq_cons, multisetCentralChar_cons, multisetCentralChar_singleton, centralChar_charClass (c1 w), centralChar_charClass (c2 w)]
      exact MonoidHom.ext fun x => (localCharacter_apply om w x).symm⟩) hW (nice sb m1 fz lt lc C ar rm c0 hD f0 u0 op φ fun _ => rfl)
  refine ⟨twI (ν.pow (-1)) A, mat I C ((CuspFormLocalComponents₂.rank_isobaricTwist _ _).trans r) fun w hw => ?_⟩
  have e : ∀ χ : IdeleGroup₃ L →* ℂˣ, lch (ν.pow (-1)) w * lc1 (χ * ν.χ) w = lc1 χ w := fun χ => MonoidHom.ext fun x => by
    rw [MonoidHom.mul_apply, localCharacter_apply]
    show ν.χ (localIdeleEmbedding₂ w x) ^ (-1 : ℤ) * (χ (localIdeleEmbedding₂ w x) * ν.χ (localIdeleEmbedding₂ w x)) = χ (localIdeleEmbedding₂ w x)
    rw [_root_.zpow_neg_one, mul_comm (χ _), inv_mul_cancel_left]
  rw [CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, (hA w hw).1, bs]
  simp only [φ, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, twist_charClass, e]
end CyclicBaseChange.E
end
end
