import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MinimalVectorTransference
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField WhittakerFunctionals EisensteinContinuation.K NumberField UnitaryConverseTheorem.A
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU)
open LocalHarmonicAnalysis.CuspFormDecay (Ker diff cv wc wc_lt_wc_iff conj_unif' comb)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem decay1 [NeZero n] {f : GL (Fin n) (AdeleRingProduct K) → ℂ} (hf : Sm f)
    (hΓ : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n), ∀ x, f (jH K n γ * x) = f x)
    (h0 : ∀ c : Fin n, (∃ b, c < b) → ∀ ν E, IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (ComapUnipotentRadical (jH K n) c) ν E →
      ∀ x, ∫ u in E, f (jH K n u.1 * x) ∂ν = 0) {Ω' : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ' : IsCompact Ω') :
    ∃ C : ℝ, ∀ y : AutomorphicRepresentationsGL.G1 K (Fin n), ∀ a ∈ Ω', ‖f (jH K n y * a)‖ ≤ C := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  obtain ⟨ω, Ω, D, hω, hΩ, hU, D0, hS⟩ := sieg K n
  have em : Emb (MonoidHom.id (GL (Fin n) (AdeleRingProduct K))) := ⟨continuous_id, fun Z h => h, fun Z h => h, fun Z => le_rfl⟩
  choose! c3 c30 hc3 using fun (c : Fin n) (h : ∃ b, c < b) =>
    dec1 (hdK χ n) em c hω hΩ hΩ' hU hf.cont hf.fin hΓ (h0 c h)
  obtain ⟨C, hC⟩ := hf.fin_bd hω (hΩ.mul hΩ') (D0 := D) (M := n) (c3 := ∑ c, |c3 c|) (by positivity) (by positivity)
  refine ⟨C, fun y a ha => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, k, hk, τ, s, s0, e, hτ, hs⟩ := hS y
  have e2 : jH K n (γ * y) * a = υ * aT τ * (k * a) := by rw [e, mul_assoc]
  have hz : IsArchimedeanOfSize (aT τ : GL (Fin n) (AdeleRingProduct K)) (D + n * s) := ⟨aT_F _, add_nonneg D0 (by positivity), aT_norm hτ, by
    rw [aT_inv]; exact aT_norm fun a => by simpa using hτ a⟩
  have := hC υ hυ _ (mul_mem_mul hk ha) _ s s0 hz (hs.imp_right fun ⟨c, hc, h⟩ => ⟨c3 c, c30 c hc,
    (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |c3 c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)),
    hc3 c hc _ _ hυ _ hk a ha τ _ (fun Z => by simp only [MonoidHom.id_apply]; group) h⟩)
  rw [← e2] at this
  rw [← hΓ γ hγ, ← mul_assoc, ← map_mul]
  exact this
theorem moderateGrowth_translate_bound [NeZero n] {f : GL (Fin n) (AdeleRingProduct K) → ℂ} (hf : Mod f) (hΓ : ∀ (γ : GL (Fin n) K) x, f (rat γ * x) = f x)
    {Ω : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ : IsCompact Ω) : ∃ (C : ℝ) (N : ℕ), ∀ y : AutomorphicRepresentationsGL.G1 K (Fin n), ∀ b ∈ Ω,
      ‖f (jH K n y * b)‖ * (min 1 (RankinSelbergTheory.dd' y.1)) ^ N ≤ C := by
  obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin n)
  let P : KD (adK χ) (Fin n) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  have S1 : IsCompact ((dU '' E) * (P.K : Set (GL (Fin n) (AdeleRingProduct K)))) := (hE.image continuous_dU).mul P.cpt
  obtain ⟨A, A0, hA⟩ := RankinSelbergTheory.C2.up_dd' (F := K) hω hU S1 c
  obtain ⟨C, p, C0, p0, hC⟩ := hf _ _ hω (S1.mul hΩ)
  obtain ⟨N, hN⟩ := exists_nat_ge (p * n)
  set A' := max 1 A
  have A1 : 1 ≤ A' := le_max_left _ _
  refine ⟨C * Real.exp (p * |r|) * A' ^ N, N, fun y b hb => ?_⟩
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ho, hr, e⟩ := h4 (jH K n y) (((hdK χ n).rng _).1 ⟨y, rfl⟩)
  set g : RankinSelbergTheory.G K n := AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * y.1
  have eg : jG g = u * aT t * (dU d * k) := by rw [map_mul, adelicEmbedding_rational_eq_map]; exact e
  have hm := hA g u hu t _ ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩ ho eg
  have dd1 : RankinSelbergTheory.dd' y.1 = RankinSelbergTheory.mv (RankinSelbergTheory.iT g) := by
    rw [← RankinSelbergTheory.dd'_rat γ, RankinSelbergTheory.dd', RankinSelbergTheory.dd]
    exact congrArg _ (RankinSelbergTheory.pj_eq_self_of_ad_eq_one (by
      rw [RankinSelbergTheory.absDet_adelicInvTranspose, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_rat, one_mul, show RankinSelbergTheory.ad y.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 y.2, inv_one]))
  obtain ⟨i0, hi0⟩ := Finite.exists_max t
  set T := max 0 (t i0)
  have T0 : 0 ≤ T := le_max_left _ _
  have ht : ∀ j, t j ≤ T := fun j => (hi0 j).trans (le_max_right _ _)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have bd : ∀ j, |t j| ≤ |r| + n * T := fun j => by
    have s1 : T - t j ≤ ∑ i, (T - t i) := Finset.single_le_sum (f := fun i => T - t i)
      (fun i _ => by linarith [ht i]) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
    have := abs_le.1 hr
    have r0 := le_abs_self r
    have := abs_nonneg r
    rw [abs_le]
    constructor <;> nlinarith [ht j]
  have hz : IsArchimedeanOfSize (aT t : GL (Fin n) (AdeleRingProduct K)) (|r| + n * T) := ⟨aT_F _, by positivity, aT_norm bd, by
    rw [aT_inv]; exact aT_norm fun a => by simpa using bd a⟩
  have b1 := hC u hu (dU d * k * b) ⟨_, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, b, hb, rfl⟩ _ _ hz
  have e3 : f (jH K n y * b) = f (u * aT t * (dU d * k * b)) := by
    rw [← hΓ γ, ← mul_assoc, show rat γ * jH K n y = u * aT t * (dU d * k) from e]
    simp only [mul_assoc]
  have b2 : min 1 (RankinSelbergTheory.dd' y.1) ≤ A' * Real.exp (-T) := by
    rcases le_total 0 (t i0) with h | h
    · have : T = t i0 := max_eq_right h
      rw [this]
      refine (min_le_right _ _).trans (dd1.le.trans ((hm i0).trans ?_))
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have : T = 0 := max_eq_left h
      rw [this]
      simpa using (min_le_left _ _).trans A1
  have m0 : 0 ≤ min 1 (RankinSelbergTheory.dd' y.1) := (lt_min one_pos (RankinSelbergTheory.dd'_pos _)).le
  rw [e3]
  calc _ ≤ C * Real.exp (p * (|r| + n * T)) * (A' * Real.exp (-T)) ^ N := by gcongr
    _ = C * Real.exp (p * |r|) * A' ^ N * Real.exp ((p * n - N) * T) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (p * n - N) * T = p * n * T + N * (-T) by ring,
        show p * (|r| + n * T) = p * |r| + p * n * T by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) T0
theorem moderateGrowth_mul_cuspForm_bounded (hn : 1 ≤ n) {f : RankinSelbergTheory.G K n → ℂ} (hf : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth f) (hΓ : ∀ γ g, f (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g) = f g)
    {Ω : Set (RankinSelbergTheory.G K n)} (hΩ : IsCompact Ω) {φ : RankinSelbergTheory.G K n → ℂ} (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) :
    ∃ M : ℝ, ∀ y : AutomorphicRepresentationsGL.G1 K (Fin n), ∀ b ∈ Ω, ‖f (y.1 * b)‖ * ‖φ y.1‖ ≤ M := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C, N, h⟩ := moderateGrowth_translate_bound (K := K) (mod_of hf) (fun γ x => by
    rw [toGLAdeles_mul, ← adelicEmbedding_rational_eq_map, tG_jG_eq_self, hΓ]) (hΩ.image isClosedEmbedding_jG.continuous)
  obtain ⟨U, Uo, hU⟩ := hφ.lev
  obtain ⟨k, C', hd⟩ := RankinSelbergTheory.A2.decay K n U N (by omega) Uo
  obtain ⟨B, hB⟩ := hφ.bd k
  refine ⟨|C' * B| * |C|, fun y b hb => ?_⟩
  have := h y _ ⟨b, hb, rfl⟩
  rw [show jH K n y * jG b = jG (y.1 * b) from (map_mul jG _ _).symm, tG_jG_eq_self] at this
  have m0 : 0 ≤ min 1 (RankinSelbergTheory.dd' y.1) := (lt_min one_pos (RankinSelbergTheory.dd'_pos _)).le
  have m1 : 0 < min 1 (min (RankinSelbergTheory.dd y.1) (RankinSelbergTheory.dd' y.1)) := lt_min one_pos (lt_min (RankinSelbergTheory.normalizedMinimalVector_pos _) (RankinSelbergTheory.dd'_pos _))
  have d1 := ((hd φ B hφ hU hB y.1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos m1 N).le)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m1.le (min_le_min_left 1 (min_le_right _ _)) N) (abs_nonneg _))
  calc _ ≤ ‖f (y.1 * b)‖ * (|C' * B| * min 1 (RankinSelbergTheory.dd' y.1) ^ N) := mul_le_mul_of_nonneg_left d1 (norm_nonneg _)
    _ = |C' * B| * (‖f (y.1 * b)‖ * min 1 (RankinSelbergTheory.dd' y.1) ^ N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (this.trans (le_abs_self _)) (abs_nonneg _)
end UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField WhittakerFunctionals EisensteinContinuation.K NumberField UnitaryConverseTheorem.A
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU)
open LocalHarmonicAnalysis.CuspFormDecay (Ker diff cv wc wc_lt_wc_iff conj_unif' comb)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev Q1 (K : Type) [Field K] [NumberField K] (n : ℕ) (c : Fin n) (ν : Measure (ComapUnipotentRadical (jH K n) c)) (E : Set (ComapUnipotentRadical (jH K n) c)) : Prop :=
  IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (ComapUnipotentRadical (jH K n) c) ν E
theorem lcN (c : Fin n) : LocallyCompactSpace (ComapUnipotentRadical (jH K n) c) := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  exact locallyCompactSpace_closed_subgroup (hdK χ n).isClosed_comap_radical
theorem cusp_type {f : RankinSelbergTheory.G K n → ℂ} (hf : RankinSelbergTheory.Au f) {v : Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType v n)
    (ty : ∀ j ∈ t.J, ∀ h, f (h * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v j) = (t.χ j)⁻¹ * f h) (c : Fin n) (hc : ∃ b, c < b) {ν E}
    (q : Q1 K n c ν E) (g : RankinSelbergTheory.G K n) : ∫ u in E, f (u.1.1 * g) ∂ν = 0 := by
  have := lcN (K := K) c
  set h := LocalHarmonicAnalysis.NumberFieldFlath.cA v g
  obtain ⟨w, hw, h1, h2⟩ := t.cusp c hc h⁻¹
  have comm : g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (h⁻¹ * w * h⁻¹⁻¹) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v w * g := LocalHarmonicAnalysis.NumberFieldFlath.adelicGL_ext₃ (by
    simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) fun u => by
    rw [map_mul (LocalHarmonicAnalysis.NumberFieldFlath.cA u) g, map_mul (LocalHarmonicAnalysis.NumberFieldFlath.cA u) (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v w) g]
    by_cases e : u = v
    · subst e
      rw [LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self]
      show h * _ = _ * h
      group
    · rw [LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_one_of_ne e, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_one_of_ne e, one_mul, mul_one]
  have r := SimpleTraceFormula.Soft.jF_mem_radA v w (SymplecticTransfer.mem_unipotentRadicalGL.1 hw)
  let u0 : AutomorphicRepresentationsGL.G1 K (Fin n) := ⟨AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v w, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by rw [AutomorphicRepresentationsGL.adelicDet_eq_one_of_mem_unipotentRadical r, AutomorphicRepresentationsGL.ideleNorm_one₂])⟩
  have hu0 : u0 ∈ ComapUnipotentRadical (jH K n) c := by
    rw [← rad_eq (K := K) c]
    exact r
  have key := ConstantTermBlocks.SymplecticTransfer.IsQ.right q (f := fun x : AutomorphicRepresentationsGL.G1 K (Fin n) => f (x.1 * g)) (fun γ hγ _ u => by
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    show f (γ.1 * u.1 * g) = _
    rw [← e, mul_assoc, hf.inv]) hu0
  have e1 : ∀ u : ComapUnipotentRadical (jH K n) c, f ((u.1 * u0).1 * g) = (t.χ (h⁻¹ * w * h⁻¹⁻¹))⁻¹ * f (u.1.1 * g) := fun u => by
    show f (u.1.1 * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v w * g) = _
    rw [mul_assoc, ← comm, ← mul_assoc, ty _ h1]
  simp only [e1, integral_const_mul] at key
  have a1 : (t.χ (h⁻¹ * w * h⁻¹⁻¹))⁻¹ ≠ 1 := fun e => h2 (inv_eq_one.1 e)
  by_contra z
  exact a1 (mul_right_cancel₀ z (key.trans (one_mul _).symm))
abbrev jA (K : Type) [Field K] [NumberField K] (n : ℕ) : RankinSelbergTheory.G K n →* GL (Fin n) (AdeleRingProduct K) := jG
abbrev ft (f : RankinSelbergTheory.G K n → ℂ) : GL (Fin n) (AdeleRingProduct K) → ℂ := fun g => f (tG g)
theorem sf (μ : Measure (RankinSelbergTheory.G K n)) [μ.IsHaarMeasure] : SFinite μ := by
  have : SigmaCompactSpace (RankinSelbergTheory.G K n) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have := Measure.IsHaarMeasure.sigmaFinite μ
  infer_instance
theorem exists_smooth_convolution_ne_zero {f : RankinSelbergTheory.G K n → ℂ} (fc : Continuous f) (fm : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth f) (h0 : f ≠ 0) (μ : Measure (RankinSelbergTheory.G K n)) [μ.IsHaarMeasure] :
    ∃ α : RankinSelbergTheory.G K n → ℂ, Continuous α ∧ HasCompactSupport α ∧ Sm (cj (jA K n) μ α (ft f)) ∧ cj (jA K n) μ α (ft f) ≠ 0 := by
  have := locallyCompactSpace_adelicGL (K := K) (n := n)
  have := firstCountableTopology_adelicGL₂ (K := K) (n := n)
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have c : Continuous (ft f) := fc.comp continuous_toGLAdeles
  obtain ⟨α, ka, aw, h1⟩ := exists_subgroupConvolution_ne_zero (μ := μ) (j := jA K n) (isClosedEmbedding_jG (K := K) (ι := Fin n)) (adK χ) c fun e =>
    h0 (funext fun a => (congrArg f (tG_jG_eq_self a).symm).trans (congrFun e (jG a)))
  have jc := (isClosedEmbedding_jG (K := K) (ι := Fin n)).continuous
  refine ⟨α, ka.1, ka.2.1, ⟨continuous_subgroupConvolution jc ka.1 ka.2.1 c, ?_, norm_iteratedDifference_subgroupConvolution_le jc (fun y hy => ⟨tG y, jG_tG_eq_self y⟩) ka c (mod_of fm)⟩, h1⟩
  filter_upwards [aw] with w h h' x
  have e := h h' (tG w) 
  have := integral_mul_left_eq_self (μ := μ) (fun z => α z * ft f (x * jG z)) (tG w)
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) this
  have e2 := e (tG w * z) (jG_tG_eq_self w)
  rw [inv_mul_cancel_left] at e2
  show α z * ft f (x * w * jG z) = α (tG w * z) * ft f (x * jG (tG w * z))
  rw [e2, map_mul jG, jG_tG_eq_self, mul_assoc]
theorem convolution_rational_mul {f : RankinSelbergTheory.G K n → ℂ} (hΓ : ∀ γ g, f (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g) = f g) (μ : Measure (RankinSelbergTheory.G K n)) (α : RankinSelbergTheory.G K n → ℂ)
    (γ : GL (Fin n) K) (x) : cj (jA K n) μ α (ft f) (rat γ * x) = cj (jA K n) μ α (ft f) x := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  show α z * f (tG (rat γ * x * jG z)) = α z * f (tG (x * jG z))
  rw [mul_assoc, ← adelicEmbedding_rational_eq_map, toGLAdeles_mul, tG_jG_eq_self, hΓ]
theorem setIntegral_cj_eq_zero {f : RankinSelbergTheory.G K n → ℂ} (fc : Continuous f) (μ : Measure (RankinSelbergTheory.G K n)) [μ.IsHaarMeasure] {α : RankinSelbergTheory.G K n → ℂ}
    (ac : Continuous α) (as : HasCompactSupport α) {c : Fin n} {ν E} (q : Q1 K n c ν E)
    (h0 : ∀ g, ∫ u in E, f (u.1.1 * g) ∂ν = 0) (x) : ∫ u in E, cj (jA K n) μ α (ft f) (jH K n u.1 * x) ∂ν = 0 := by
  have := lcN (K := K) c
  have := sf μ
  have jc := (isClosedEmbedding_jG (K := K) (ι := Fin n)).continuous
  have := ConstantTermBlocks.SymplecticTransfer.IsQ.swap q μ (f := fun (u : ComapUnipotentRadical (jH K n) c) y => ft f (jH K n u.1 * x * jG y))
    (Continuous.comp (fc.comp continuous_toGLAdeles) (((isClosedEmbedding_jG (K := K) (ι := Fin n)).continuous.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))).mul continuous_const |>.mul (jc.comp continuous_snd))) ac as
  simp only [cj, mul_comm (α _)]
  refine this.trans ?_
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  rw [Pi.zero_apply, mul_eq_zero]
  left
  have e : ∀ u : ComapUnipotentRadical (jH K n) c, ft f (jH K n u.1 * x * jG y) = f (u.1.1 * (tG x * y)) := fun u => by
    show f (tG _) = _
    rw [toGLAdeles_mul, toGLAdeles_mul, mul_assoc, tG_jG_eq_self]
    exact congrArg f (congrArg (· * _) (tG_jG_eq_self _))
  simp only [e, h0]
theorem B_mem [NeZero n] {F : GL (Fin n) (AdeleRingProduct K) → ℂ} (hF : Sm F) (hΓ : ∀ (γ : GL (Fin n) K) x, F (rat γ * x) = F x)
    (hc : ∀ c : Fin n, (∃ b, c < b) → ∀ ν E, Q1 K n c ν E → ∀ x, ∫ u in E, F (jH K n u.1 * x) ∂ν = 0)
    {μ₁ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} {D₁} (fin : μ₁ D₁ < ⊤) (a : GL (Fin n) (AdeleRingProduct K)) :
    (fun y => F (jH K n y * a)) ∈ C2 (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (AutomorphicRepresentationsGL.𝒩 K (Fin n)) μ₁ D₁ := by
  have jc : Continuous (jH K n) := isClosedEmbedding_jG.continuous.comp continuous_subtype_val
  have hΓ' : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n), ∀ x, F (jH K n γ * x) = F x := fun γ hγ x => by
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    show F (jG γ.1 * x) = _
    rw [← e, adelicEmbedding_rational_eq_map]; exact hΓ _ _
  obtain ⟨C, hC⟩ := decay1 hF hΓ' hc (isCompact_singleton (x := a))
  have cB : Continuous fun y => F (jH K n y * a) := hF.cont.comp (jc.mul continuous_const)
  refine ⟨cB, fun γ hγ g => ?_, ?_, ?_⟩
  · show F (jH K n (γ * g) * a) = F (jH K n g * a)
    rw [map_mul, mul_assoc]; exact hΓ' γ hγ _
  · have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
    exact MemLp.of_bound cB.aestronglyMeasurable C (.of_forall fun y => hC y a rfl)
  · rintro U ⟨c, hb, e⟩ ν E q g
    obtain rfl := e.trans (rad_eq c)
    simp only [map_mul, mul_assoc]
    exact hc c hb ν E q _
end UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
end
end
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
open SymplecticTransfer EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
theorem orth_gen (hσ : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    {A : H → ℂ} (hA : MemLp A 2 (μ.restrict D)) {𝒮 : Set (H → ℂ)} (hs : 𝒮 ⊆ σ) (ne : ∃ φ ∈ 𝒮, φ ≠ 0)
    (st : ∀ g, ∀ φ ∈ 𝒮, rt g φ ∈ 𝒮) (orth : ∀ φ ∈ 𝒮, ∫ g in D, A g * φ g ∂μ = 0) :
    ∀ ψ ∈ σ, ∫ g in D, A g * ψ g ∂μ = 0 := by
  have hc := hσ.1
  set W := Submodule.span ℂ 𝒮
  have Wle : W ≤ σ := Submodule.span_le.2 hs
  have Wm : ∀ w ∈ W, MemLp w 2 (μ.restrict D) := fun w hw => (hc.1 (Wle hw)).2.2.1
  have Wrt : ∀ g, ∀ w ∈ W, rt g w ∈ W := fun g w hw => by
    induction hw using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span (st g x h)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ a b => exact Submodule.add_mem _ a b
    | smul c x _ a => exact Submodule.smul_mem _ c a
  have Wo : ∀ w ∈ W, ∫ g in D, A g * w g ∂μ = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x h => exact orth x h
    | zero => simp
    | add x y hx hy a b =>
      simp only [Pi.add_apply, mul_add]
      have i1 : Integrable (fun g => A g * x g) (μ.restrict D) := hA.integrable_mul (Wm x hx)
      have i2 : Integrable (fun g => A g * y g) (μ.restrict D) := hA.integrable_mul (Wm y hy)
      rw [integral_add i1 i2, a, b, add_zero]
    | smul c x _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, a, mul_zero]
  set Z := ((W.comap σ.subtype).map (jH hc)).topologicalClosure
  have hZ : Z = ⊥ ∨ Z = ⊤ := irr hc hD hΓ hσ.2.2 Z (Submodule.isClosed_topologicalClosure _) fun g x hx =>
    map_mem_closure (π0 hc g).continuous hx (by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨rtL hc g w, Wrt g _ hw, (π0_j hc hD g w).symm⟩)
  obtain ⟨φ0, h0, n0⟩ := ne
  rcases hZ with e | e
  · exfalso
    have m : jH hc ⟨φ0, hs h0⟩ ∈ Z := Submodule.le_topologicalClosure _ ⟨⟨φ0, hs h0⟩, Submodule.subset_span h0, rfl⟩
    rw [e, Submodule.mem_bot] at m
    exact n0 (congrArg Subtype.val (hilbertEmbedding_injective hc hD (m.trans (map_zero _).symm)))
  · intro ψ hψ
    have Cψ := hc.1 hψ
    refine AbstractUnfolding.pair_dense hA Cψ.2.2.1 fun ε hε => ?_
    have m : jH hc ⟨ψ, hψ⟩ ∈ closure (((W.comap σ.subtype).map (jH hc) : Submodule ℂ (HS hc)) : Set (HS hc)) := by
      show _ ∈ Z
      rw [e]; trivial
    obtain ⟨_, ⟨w, hw, rfl⟩, d⟩ := Metric.mem_closure_iff.1 m ε hε
    refine ⟨w.1, (hc.1 w.2).2.2.1, ?_, Wo _ hw⟩
    rw [dist_eq_norm, ← map_sub, norm_hilbertEmbedding] at d
    exact (ENNReal.lt_ofReal_iff_toReal_lt (Cψ.2.2.1.sub (hc.1 w.2).2.2.1).eLpNorm_lt_top.ne).2 d
end UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
open NumberField
open RankinSelbergTheory.D (spl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev AdelicGeneralLinearGroup (K : Type) [Field K] [NumberField K] (n : ℕ) := RankinSelbergTheory.G K n
abbrev NormOneAdelicGL₂ (K : Type) [Field K] [NumberField K] (n : ℕ) := AutomorphicRepresentationsGL.G1 K (Fin n)
theorem spl_eq [NeZero n] (p : NormOneAdelicGL₂ K n × ℝ) : (spl p : AdelicGeneralLinearGroup K n) = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI p.2) * p.1.1 := rfl
theorem splitCentre_constant_ne_zero [NeZero n] : RankinSelbergTheory.nd K (Fin n) ≠ 0 := by
  have := AutomorphicRepresentationsGL.dK_pos (K := K)
  simp only [RankinSelbergTheory.nd, Fintype.card_fin]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) (Nat.cast_ne_zero.2 this.ne')
theorem ad_spl [NeZero n] (p : NormOneAdelicGL₂ K n × ℝ) : Real.log (RankinSelbergTheory.ad (spl p : AdelicGeneralLinearGroup K n)) / RankinSelbergTheory.nd K (Fin n) = p.2 := by
  have d := splitCentre_constant_ne_zero (K := K) (n := n)
  rw [spl_eq, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_a, show RankinSelbergTheory.ad p.1.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 p.1.2, mul_one, Real.log_exp,
    mul_div_cancel_left₀ _ d]
theorem hyp_tr [NeZero n] {μ : Measure (AdelicGeneralLinearGroup K n)} {D} (hμ : μ.IsHaarMeasure) (hD : RankinSelbergTheory.IsRationalFundamentalDomain n μ D) {μ₁ : Measure (NormOneAdelicGL₂ K n)}
    [μ₁.IsHaarMeasure] {D₁} (hD₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D₁ μ₁) {f φ : AdelicGeneralLinearGroup K n → ℂ}
    (fΓ : ∀ γ g, f (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g) = f g) (φΓ : ∀ γ g, φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g) = φ g)
    (ce : ∀ (t : ℝ) g, φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * g) = φ g) {θ : ℝ → ℂ} (θc : Continuous θ) (θs : HasCompactSupport θ)
    (H : ∀ θ : ℝ → ℂ, Continuous θ → HasCompactSupport θ →
      IntegrableOn (fun h => f h * φ h * θ (Real.log (RankinSelbergTheory.ad h))) D μ ∧ ∫ h in D, f h * φ h * θ (Real.log (RankinSelbergTheory.ad h)) ∂μ = 0) :
    Integrable (fun p : NormOneAdelicGL₂ K n × ℝ => f (spl p) * φ p.1.1 * θ p.2) ((μ₁.restrict D₁).prod volume) ∧
      ∫ p : NormOneAdelicGL₂ K n × ℝ, f (spl p) * φ p.1.1 * θ p.2 ∂((μ₁.restrict D₁).prod volume) = 0 := by
  have := hμ
  obtain ⟨c, c0, h⟩ := RankinSelbergTheory.D.split μ μ₁
  obtain ⟨hE, hr⟩ := h D₁ hD₁
  set nd := RankinSelbergTheory.nd K (Fin n)
  let θ' : ℝ → ℂ := fun r => θ (r / nd)
  have θc' : Continuous θ' := θc.comp (continuous_id.div_const _)
  have d : nd ≠ 0 := splitCentre_constant_ne_zero
  have θs' : HasCompactSupport θ' := HasCompactSupport.intro (θs.image (continuous_mul_const nd)) fun r hr => by
    by_contra z
    exact hr ⟨r / nd, subset_tsupport _ z, div_mul_cancel₀ _ d⟩
  have : SMulInvariantMeasure (RankinSelbergTheory.ΓR K n n) (RankinSelbergTheory.G K n) μ := ⟨fun γ s hs => measure_preimage_mul μ (γ : RankinSelbergTheory.G K n) s⟩
  obtain ⟨h1, h2⟩ := H θ' θc' θs'
  set F : AdelicGeneralLinearGroup K n → ℂ := fun h => f h * φ h * θ' (Real.log (RankinSelbergTheory.ad h))
  have inv : ∀ (γ : RankinSelbergTheory.ΓR K n n) x, F (γ • x) = F x := fun γ x => by
    obtain ⟨δ, e⟩ := RankinSelbergTheory.L2.mem_ΓR_top.1 γ.2
    have e' : γ • x = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ δ * x := by rw [e]; rfl
    simp only [F, e', fΓ, φΓ, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_rat, one_mul]
  have h3 : IntegrableOn F (AutomorphicRepresentationsGL.pj ⁻¹' D₁) μ := (hD.integrableOn_iff hE inv).1 h1
  have h4 : ∫ h in AutomorphicRepresentationsGL.pj ⁻¹' D₁, F h ∂μ = 0 := (hE.setIntegral_eq hD inv).trans h2
  have ev : ∀ p : NormOneAdelicGL₂ K n × ℝ, F (spl p) = f (spl p) * φ p.1.1 * θ p.2 := fun p => by
    simp only [F, θ', ad_spl, nd]
    rw [spl_eq, ce]
  rw [IntegrableOn, hr, ENNReal.smul_def, integrable_smul_measure (by simpa using c0) (by simp), RankinSelbergTheory.D.spl.measurableEmbedding.integrable_map_iff] at h3
  rw [hr, integral_smul_nnreal_measure, RankinSelbergTheory.D.spl.measurableEmbedding.integral_map] at h4
  simp only [ev] at h4
  exact ⟨h3.congr (.of_forall ev), (smul_eq_zero.1 h4).resolve_left c0⟩
end UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
open NumberField
open RankinSelbergTheory.D (spl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem inner0 [NeZero n] {μ₁ : Measure (NormOneAdelicGL₂ K n)} [μ₁.IsHaarMeasure] {D₁} (hD₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D₁ μ₁)
    (m1 : μ₁ D₁ = 1) {f φ : AdelicGeneralLinearGroup K n → ℂ} (fΓ : ∀ γ g, f (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g) = f g)
    (φΓ : ∀ γ g, φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g) = φ g) (x : NormOneAdelicGL₂ K n) (τ : ℝ) (b : ℂ) :
    ∫ g in D₁, b * f (g.1 * spl (x, τ)) * φ g.1 ∂μ₁ =
      ∫ g in D₁, f (spl (g, τ)) * SymplecticTransfer.rt x.1⁻¹ φ g.1 * b ∂μ₁ := by
  have := ConstantTermBlocks.SymplecticTransfer.fd_aff (AutomorphicRepresentationsGL.Γ1 K (Fin n)) μ₁ hD₁ m1 (ContinuousMulEquiv.refl _) (fun _ => Iff.rfl) x⁻¹
    (f := fun g => b * f (g.1 * spl (x, τ)) * φ g.1) (fun γ hγ u => by
      obtain ⟨δ, e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
      show b * f (γ.1 * u.1 * _) * φ (γ.1 * u.1) = _
      rw [← e, mul_assoc (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K (Fin n) δ) u.1, fΓ, φΓ])
  refine this.symm.trans (integral_congr_ae (.of_forall fun g => ?_))
  show b * f (g.1 * x.1⁻¹ * (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) * x.1)) * φ (g.1 * x.1⁻¹) =
    f (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) * g.1) * φ (g.1 * x.1⁻¹) * b
  rw [show g.1 * x.1⁻¹ * (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) * x.1) = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) * g.1 by
    rw [AutomorphicRepresentationsGL.adelicScalar_comm _ x.1, mul_assoc, inv_mul_cancel_left, AutomorphicRepresentationsGL.adelicScalar_comm]]
  ring
theorem key [NeZero n] {μ : Measure (AdelicGeneralLinearGroup K n)} {D} (hμ : μ.IsHaarMeasure) (hD : RankinSelbergTheory.IsRationalFundamentalDomain n μ D) {μ₁ : Measure (NormOneAdelicGL₂ K n)}
    [μ₁.IsHaarMeasure] {D₁} (hD₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D₁ μ₁) (m1 : μ₁ D₁ = 1) {f φ : AdelicGeneralLinearGroup K n → ℂ}
    (fa : RankinSelbergTheory.Au f) (fm : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth f) (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) (ce : ∀ (t : ℝ) g, φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * g) = φ g)
    (H : ∀ x : AdelicGeneralLinearGroup K n, ∀ θ : ℝ → ℂ, Continuous θ → HasCompactSupport θ →
      IntegrableOn (fun h => f h * SymplecticTransfer.rt x φ h * θ (Real.log (RankinSelbergTheory.ad h))) D μ ∧
        ∫ h in D, f h * SymplecticTransfer.rt x φ h * θ (Real.log (RankinSelbergTheory.ad h)) ∂μ = 0)
    {β : AdelicGeneralLinearGroup K n → ℂ} (βc : Continuous β) (βs : HasCompactSupport β) :
    ∫ g in D₁, (∫ x, β x * f (g.1 * x) ∂μ) * φ g.1 ∂μ₁ = 0 := by
  have := hμ
  have := sf μ
  have hn : 1 ≤ n := NeZero.one_le
  have : ((μ₁.prod volume).map (spl (K := K) (n := n))).IsHaarMeasure := RankinSelbergTheory.D.haar_split μ₁ spl fun p q => by
    show AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (p.2 + q.2)) * (p.1.1 * q.1.1) = AutomorphicRepresentationsGL.scA _ * _ * (AutomorphicRepresentationsGL.scA _ * _)
    rw [AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul, mul_assoc, mul_assoc, ← mul_assoc p.1.1, ← AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc]
  obtain ⟨c, c0, e⟩ := SymplecticTransfer.haar_eq_smul μ ((μ₁.prod volume).map (spl (K := K) (n := n)))
  obtain ⟨M, hM⟩ := moderateGrowth_mul_cuspForm_bounded hn fm fa.inv βs hφ
  have fin : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simp [m1]⟩
  let I : NormOneAdelicGL₂ K n → AdelicGeneralLinearGroup K n → ℂ := fun g x => β x * f (g.1 * x) * φ g.1
  have Ic : Continuous (Function.uncurry I) :=
    ((βc.comp continuous_snd).mul (fa.cont.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))).mul
      (hφ.cont.comp (continuous_subtype_val.comp continuous_fst))
  have hI : Integrable (Function.uncurry I) ((μ₁.restrict D₁).prod μ) := by
    refine Integrable.mono' (g := fun p => M * ‖β p.2‖)
      (((βc.integrable_of_hasCompactSupport βs).norm.const_mul M).comp_snd _) Ic.aestronglyMeasurable (.of_forall fun p => ?_)
    by_cases h : p.2 ∈ tsupport β
    · show ‖β p.2 * f (p.1.1 * p.2) * φ p.1.1‖ ≤ _
      rw [norm_mul, norm_mul, mul_assoc, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM p.1 p.2 h) (norm_nonneg _)
    · simp [Function.uncurry, I, image_eq_zero_of_notMem_tsupport h]
  set Q : AdelicGeneralLinearGroup K n → ℂ := fun x => ∫ g in D₁, I g x ∂μ₁
  have hQ : Integrable Q μ := hI.integral_prod_right
  have s1 : ∫ g in D₁, (∫ x, β x * f (g.1 * x) ∂μ) * φ g.1 ∂μ₁ = ∫ x, Q x ∂μ := by
    rw [← integral_integral_swap hI]
    refine integral_congr_ae (.of_forall fun g => ?_)
    exact (integral_mul_const _ _).symm
  have hQ' : Integrable (Q ∘ spl) (μ₁.prod volume) := by
    rw [e, ENNReal.smul_def, integrable_smul_measure (by simpa using c0) (by simp),
      RankinSelbergTheory.D.spl.measurableEmbedding.integrable_map_iff] at hQ
    exact hQ
  have s3 : ∀ x : NormOneAdelicGL₂ K n, ∫ τ, Q (spl (x, τ)) = 0 := fun x => by
    let θ : ℝ → ℂ := fun τ => β (spl (x, τ))
    have θc : Continuous θ := βc.comp (spl.continuous.comp (continuous_const.prodMk continuous_id))
    have θs : HasCompactSupport θ := HasCompactSupport.intro
      (βs.image (continuous_snd.comp spl.symm.continuous)) fun τ hτ => by
      by_contra z
      exact hτ ⟨spl (x, τ), subset_tsupport _ z, by simp⟩
    have φΓ' : ∀ γ g, SymplecticTransfer.rt x.1⁻¹ φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * g) = SymplecticTransfer.rt x.1⁻¹ φ g := fun γ g => by
      simp only [SymplecticTransfer.rt, mul_assoc, hφ.inv]
    have ce' : ∀ (t : ℝ) g, SymplecticTransfer.rt x.1⁻¹ φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * g) = SymplecticTransfer.rt x.1⁻¹ φ g := fun t g => by
      simp only [SymplecticTransfer.rt, mul_assoc, ce]
    obtain ⟨i1, i2⟩ := hyp_tr hμ hD hD₁ fa.inv φΓ' ce' θc θs (H x.1⁻¹)
    rw [integral_prod_symm _ i1] at i2
    refine Eq.trans (integral_congr_ae (.of_forall fun τ => ?_)) i2
    exact inner0 hD₁ m1 fa.inv hφ.inv x τ (θ τ)
  rw [s1, e, integral_smul_nnreal_measure, RankinSelbergTheory.D.spl.measurableEmbedding.integral_map]
  show c • ∫ p, (Q ∘ spl) p ∂μ₁.prod volume = 0
  rw [integral_prod _ hQ']
  simp only [Function.comp, s3, integral_zero, smul_zero]
end UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField LocalHarmonicAnalysis.RestrictedProductFlath LocalHarmonicAnalysis.NumberFieldFlath WhittakerFunctionals EisensteinContinuation.K NumberField UnitaryConverseTheorem.A UnitaryConverseTheorem.Spec UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion
theorem spec : Spec := fun K _ _ n hn f v t μ D hμ hD fa fm hU ty hyp => by
  by_contra h0
  have : NeZero n := ⟨by omega⟩
  have := hμ
  obtain ⟨μ₁, D₁, hμ₁, m1, m2, m3⟩ := exists_m1 K n
  have r := reductionTheoryStatement_numberField K n μ₁ D₁ hμ₁ (m3 _)
  have := WhittakerFunctionals.right_of_lattice μ₁ (m3 _) r.1
  obtain ⟨α, ac, as, sm, ne⟩ := exists_smooth_convolution_ne_zero fa.cont fm h0 μ
  obtain ⟨a0, ha0⟩ := Function.ne_iff.1 ne
  have cs : ∀ c : Fin n, (∃ b, c < b) → ∀ ν E, Q1 K n c ν E → ∀ x,
      ∫ u in E, cj (jA K n) μ α (ft f) (jH K n u.1 * x) ∂ν = 0 := fun c hb ν E q x =>
    setIntegral_cj_eq_zero fa.cont μ ac as q (cusp_type fa t ty c hb q) x
  have B := B_mem sm (convolution_rational_mul fa.inv μ α) cs (μ₁ := μ₁) (D₁ := D₁) (by simp [m1]) a0
  set A : NormOneAdelicGL₂ K n → ℂ := fun y => cj (jA K n) μ α (ft f) (jH K n y * a0)
  let a : AdelicGeneralLinearGroup K n := tG a0
  let β : AdelicGeneralLinearGroup K n → ℂ := fun x => α (a⁻¹ * x)
  have βc : Continuous β := ac.comp (continuous_const.mul continuous_id)
  have βs : HasCompactSupport β := as.comp_homeomorph (Homeomorph.mulLeft a⁻¹)
  have eA : ∀ y : NormOneAdelicGL₂ K n, A y = ∫ x, β x * f (y.1 * x) ∂μ := fun y => by
    refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_))
      (integral_mul_left_eq_self (μ := μ) (fun x => β x * f (y.1 * x)) a)
    show α z * f (tG (jG y.1 * a0 * jG z)) = α (a⁻¹ * (a * z)) * f (y.1 * (a * z))
    rw [inv_mul_cancel_left, toGLAdeles_mul, toGLAdeles_mul, tG_jG_eq_self, tG_jG_eq_self, mul_assoc]
  have A0 : A = 0 := specAbs (m3 _) Γ1_fin r.1 r.2 A B fun σ hσ ψ hψ => by
    have hσ' := AbstractUnfolding.cuspRep_cj hσ
    let π : AutomorphicRepresentationsGL.Cusp K (Fin n) := ⟨up (AbstractUnfolding.cj σ), ⟨0, up_cen _⟩, μ₁, D₁, hμ₁, m3 _, (up_res (AbstractUnfolding.cj σ)).symm ▸ hσ'⟩
    have cen : AutomorphicRepresentationsGL.Cen π.1 0 := up_cen _
    obtain ⟨𝒮, ⟨φ0, h1, n0⟩, h𝒮⟩ := hyp π cen
    have mem : ∀ φ ∈ 𝒮, AutomorphicRepresentationsGL.res1 φ ∈ AbstractUnfolding.cj σ := fun φ h => by
      have := Submodule.mem_map_of_mem (f := AutomorphicRepresentationsGL.res1) (h𝒮 φ h).1
      rwa [show (π.1).map AutomorphicRepresentationsGL.res1 = AbstractUnfolding.cj σ from up_res _] at this
    have ne' : ∃ φ ∈ AutomorphicRepresentationsGL.res1 '' 𝒮, φ ≠ 0 := by
      refine ⟨_, ⟨φ0, h1, rfl⟩, fun z => n0 (funext fun x => ?_)⟩
      rw [cen.eq (h𝒮 φ0 h1).1, show φ0 (AutomorphicRepresentationsGL.pj x).1 = 0 from congrFun z (AutomorphicRepresentationsGL.pj x), mul_zero]
      rfl
    have st : ∀ g, ∀ φ ∈ AutomorphicRepresentationsGL.res1 '' 𝒮, rt g φ ∈ AutomorphicRepresentationsGL.res1 '' 𝒮 := by
      rintro g _ ⟨φ, h, rfl⟩
      exact ⟨_, (h𝒮 φ h).2.2.1 g.1, rfl⟩
    have orth : ∀ φ ∈ AutomorphicRepresentationsGL.res1 '' 𝒮, ∫ g in D₁, A g * φ g ∂μ₁ = 0 := by
      rintro _ ⟨φ, h, rfl⟩
      have ce : ∀ (t : ℝ) g, φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * g) = φ g := fun t g => by
        simpa using cen φ (h𝒮 φ h).1 t g
      have := key hμ hD (m3 _) m1 fa fm (h𝒮 φ h).2.1 ce (fun x θ c s => (h𝒮 _ ((h𝒮 φ h).2.2.1 x)).2.2.2 θ c s) βc βs
      refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) this
      show A g * φ g.1 = _
      rw [eA]
    exact orth_gen hσ' (m3 _) Γ1_fin B.2.2.1 (by rintro _ ⟨φ', h, rfl⟩; exact mem φ' h) ne' st orth _
      (show star ψ ∈ AbstractUnfolding.cj σ by simpa [AbstractUnfolding.mem_conjSubmodule₃] using hψ)
  refine ha0 ?_
  have := congrFun A0 1
  simpa [A] using this
end UnitaryConverseTheorem.Cp
end
end
