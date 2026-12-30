import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.PureTensors
import Gln.ForMathlib.Compatibility.MemLp
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF Cu IsSmoothBoundedCuspidal PartialWhittakerCoefficient pW AeS)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter qV IsArchimedeanUnitriangular)
open SymplecticTransfer (UniT supA IntegralGLSubgroup PrincipalCongruenceSubgroupGL)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable {χ : AddChar (AdeleRingProduct K) ℂ} {φ : G K n → ℂ} {B : ℝ}

section general
set_option linter.unusedSectionVars false
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [LocallyCompactSpace H] (ν : Measure H) [ν.IsHaarMeasure]

structure Ker (a : H → ℝ) : Prop where
  cont : Continuous fun h => (a h : ℂ)
  cs : HasCompactSupport fun h => (a h : ℂ)
  nonneg : ∀ h, 0 ≤ a h
  one : ∫ h, a h ∂ν = 1

def smooth (j : H →* G K n) (a : H → ℝ) (φ : G K n → ℂ) (g : G K n) : ℂ := ∫ h, a h * φ (g * j h) ∂ν

variable {ν} {a : H → ℝ} {j : H →* G K n}

theorem Ker.int (k : Ker ν a) : Integrable a ν := integrable_of_integral_eq_one k.one

theorem Ker.norm_mul_le (k : Ker ν a) (h) {z : ℂ} (b : a h ≠ 0 → ‖z‖ ≤ B) : ‖a h * z‖ ≤ a h * B := by
  by_cases e : a h = 0
  · simp [e]
  rw [norm_mul, Complex.norm_of_nonneg (k.nonneg h)]
  exact mul_le_mul_of_nonneg_left (b e) (k.nonneg h)

theorem Ker.norm_le (k : Ker ν a) {f : H → ℂ} (b : ∀ h, a h ≠ 0 → ‖f h‖ ≤ B) : ‖∫ h, a h * f h ∂ν‖ ≤ B :=
  (norm_integral_le_of_norm_le (k.int.mul_const B) (.of_forall fun h => k.norm_mul_le h (b h))).trans_eq (by rw [integral_mul_const, k.one, one_mul])

theorem Ker.swap (k : Ker ν a) (cj : Continuous j) (cφ : Continuous φ) (b : ∀ g, ‖φ g‖ ≤ B) {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {m : Measure Y} (_ : IsProbabilityMeasure m) {p : Y → G K n} (hp : Continuous p) {c : Y → ℂ} (cc : Continuous c) (c1 : ∀ y, ‖c y‖ = 1) (g) :
    ∫ y, smooth ν j a φ (p y * g) * c y ∂m = ∫ h, a h * ∫ y, φ (p y * (g * j h)) * c y ∂m ∂ν := by
  simp only [smooth, ← integral_mul_const, ← integral_const_mul, mul_assoc]
  refine integral_integral_swap (((k.int.mul_const B).comp_snd m).mono' (Continuous.aestronglyMeasurable ?_)
    (.of_forall fun q => k.norm_mul_le q.2 fun _ => ?_))
  · exact k.cont.snd'.mul ((cφ.comp (hp.fst'.mul (continuous_const.mul cj.snd'))).mul cc.fst')
  · rw [norm_mul, c1, mul_one]; exact b _

theorem Ker.cu (k : Ker ν a) (cj : Continuous j) (h : Cu φ) (b : ∀ g, ‖φ g‖ ≤ B) : Cu (smooth ν j a φ) := by
  refine ⟨⟨?_, fun γ g => by simp only [smooth, mul_assoc, h.inv]⟩, fun g c hc m E q y => ?_⟩
  · exact continuous_of_dominated (fun g => (k.cont.mul (h.cont.comp (continuous_const.mul cj))).aestronglyMeasurable)
      (fun g => .of_forall fun x => k.norm_mul_le x fun _ => b _) (k.int.mul_const B)
      (.of_forall fun x => continuous_const.mul (h.cont.comp (continuous_mul_const _)))
  have := k.swap cj h.cont b q.prob (p := fun u => (u.1 * y).1) (continuous_subtype_val.comp (continuous_subtype_val.mul continuous_const))
    (c := fun _ => 1) continuous_const (fun _ => norm_one) g
  simp only [mul_one] at this
  exact this.trans (integral_eq_zero_of_ae (.of_forall fun x => mul_eq_zero_of_right _ (h.cuspidalTranslate (g * j x) c hc m E q y)))

theorem Ker.wk (k : Ker ν a) (cj : Continuous j) (ps : IsNondegenerateAdeleCharacter χ) (c : Continuous φ) (b : ∀ g, ‖φ g‖ ≤ B) :
    PartialWhittakerCoefficient χ 1 (smooth ν j a φ) = smooth ν j a (PartialWhittakerCoefficient χ 1 φ) := by
  have := k.swap cj c b (qV (F := K) (n := n) 1).prob (p := fun u => u.1.1) (continuous_subtype_val.comp continuous_subtype_val)
    (c := fun u => conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) (Complex.continuous_conj.comp (ps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)))
    fun u => by rw [Complex.norm_conj, ps.nrm]
  funext g
  rw [PartialWhittakerCoefficient, this]
  simp only [smooth, PartialWhittakerCoefficient]

variable (j) in
theorem exists_seq {P : (H → ℝ) → Prop} (ex : ∀ U ∈ 𝓝 (1 : H), ∃ a, Ker ν a ∧ P a ∧ ∀ h, a h ≠ 0 → h ∈ U) (cj : Continuous j) (c : Continuous φ) (ne : φ ≠ 0) :
    ∃ a : ℕ → H → ℝ, (∀ i, Ker ν (a i) ∧ P (a i) ∧ smooth ν j (a i) φ ≠ 0) ∧ (∀ g, Tendsto (fun i => smooth ν j (a i) φ g) atTop (𝓝 (φ g))) ∧
      ∀ f : H → ℂ, Continuous f → ∀ g, Tendsto (fun i => ∫ h, a i h * f (g * h) ∂ν) atTop (𝓝 (f g)) := by
  obtain ⟨U, hU⟩ := (𝓝 (1 : H)).exists_antitone_basis
  choose a k p s using fun i => ex _ (hU.mem i)
  have lim (f : H → ℂ) (cf : Continuous f) : Tendsto (fun i => ∫ h, a i h * f h ∂ν) atTop (𝓝 (f 1)) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e0 => ?_
    filter_upwards [hU.eventually_subset (cf.tendsto 1 (Metric.closedBall_mem_nhds _ e0))] with i sub
    have := (k i).norm_le (f := fun h => f h - f 1) fun h m => mem_closedBall_iff_norm.1 (sub (s i h m))
    have int {f : H → ℂ} (cf : Continuous f) : Integrable (fun h => a i h * f h) ν :=
      ((k i).cont.mul cf).integrable_of_hasCompactSupport (k i).cs.mul_right
    simp only [mul_sub] at this
    rwa [integral_sub (int cf) (int continuous_const), integral_mul_const, integral_complex_ofReal, (k i).one, Complex.ofReal_one, one_mul,
      ← mem_closedBall_iff_norm] at this
  have limφ (g) : Tendsto (fun i => smooth ν j (a i) φ g) atTop (𝓝 (φ g)) := by
    simpa only [map_one, mul_one, smooth] using lim (fun h => φ (g * j h)) (c.comp (continuous_const.mul cj))
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((limφ g).eventually_ne hg)
  refine ⟨fun i => a (i + N), fun i => ⟨k _, p _, Function.ne_iff.2 ⟨g, hN _ (Nat.le_add_left _ _)⟩⟩,
    fun g => (limφ g).comp (tendsto_add_atTop_nat N), fun f cf g => ?_⟩
  have := (lim (fun h => f (g * h)) (by fun_prop)).comp (tendsto_add_atTop_nat N)
  rwa [mul_one] at this

end general

open RankinSelbergTheory RankinSelbergTheory.S1 RankinSelbergTheory.A1 in
open scoped Matrix.Norms.Operator in
theorem sc_of_bdd (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] (h : Cu φ) (b : ∀ g, ‖φ g‖ ≤ B) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n)))
    (hf : RankinSelbergTheory.Fix U φ) {a : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n → ℂ} (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a) : IsSmoothBoundedCuspidal fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν := by
  have it (i : ℕ) : ∃ B, 0 ≤ B ∧ ∀ g, ‖iteratedFDeriv ℝ i (lc (fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν) g) 1‖ ≤ B := by
    obtain ⟨s0, S, Kc, so, s1, hS, s0S, Su, hK, hz⟩ := exists_smoothing_neighbourhood ta
    have H {f : ArchimedeanGL₃ K n → ℂ} (c : Continuous f) := (iteratedFDeriv_convolution_eq_integral (ν := ν) ta.1 isEmbedding_rI.continuous c so s1 hS s0S Su hK hz).2 i
    refine ⟨∫ x, ‖(B : ℂ) • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * rI x)) 1‖ ∂ν, integral_nonneg fun _ => norm_nonneg _, fun g => ?_⟩
    rw [((lc_conv g).iteratedFDeriv ℝ i).eq_of_nhds, (H (cont_x h.cont g)).2]
    refine norm_integral_le_of_norm_le (H (f := fun _ => B) continuous_const).1.norm (.of_forall fun x => ?_)
    rw [norm_smul, norm_smul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((b _).trans (le_abs_self B)) (norm_nonneg _)
  refine ⟨isBoundedCuspidal_convolution ν h ⟨tcc ta, tcs ta⟩, smooth_convolution_test ta h.cont, ⟨U, hU, fix_conv hf⟩, fun k => ?_⟩
  choose C C0 hC using it
  exact ⟨∑ i ∈ Finset.range (k + 1), C i, fun i hi g => (hC i g).trans (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_range.2 (by omega)))⟩

variable (K n) in
structure Kind where
  χ : AddChar (AdeleRingProduct K) ℂ
  S : Finset (RankinSelbergTheory.Pl K)
  W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ
  ω : ℝ → Circle
  B : ℝ

structure BoundedCuspFunction (C : Kind K n) where
  φ : G K n → ℂ
  w : ArchimedeanGL₃ K n → ℂ
  W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin n) v → ℂ
  pure : Pure C.χ φ w W
  bdd : ∀ g, ‖φ g‖ ≤ C.B
  cen : ∀ τ g, φ (scA (aI τ) * g) = C.ω τ * φ g
  off : ∀ v ∉ C.S, W v = C.W v

variable {C : Kind K n}

structure Approx (u : ℕ → BoundedCuspFunction C) (x : BoundedCuspFunction C) : Prop where
  φ : ∀ g, Tendsto (fun i => (u i).φ g) atTop (𝓝 (x.φ g))
  w : ∀ g, Tendsto (fun i => (u i).w g) atTop (𝓝 (x.w g))
  W : ∀ v g, Tendsto (fun i => (u i).W v g) atTop (𝓝 (x.W v g))

theorem BoundedCuspFunction.smooth_cen (x : BoundedCuspFunction C) {H : Type} [Group H] [MeasurableSpace H] (ν : Measure H) (j a τ g) :
    smooth ν j a x.φ (scA (aI τ) * g) = C.ω τ * smooth ν j a x.φ g := by
  simp only [smooth, mul_assoc, x.cen, ← integral_const_mul, mul_left_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_ker {v : RankinSelbergTheory.Pl K} (ν : Measure (GLv (Fin n) v)) [ν.IsHaarMeasure] (U) (hU : U ∈ 𝓝 (1 : GLv (Fin n) v)) :
    ∃ a, Ker ν a ∧ (∀ F : GLv (Fin n) v → ℂ, Lev fun g => ∫ h, a h * F (g * h) ∂ν) ∧ ∀ h, a h ≠ 0 → h ∈ U := by
  obtain ⟨j, -, sub⟩ := SymplecticTransfer.principalCongruenceSubgroupGL_basis.mem_iff.1 hU
  let J := PrincipalCongruenceSubgroupGL v (Fin n) (j + 1)
  have o : IsOpen (J : Set (GLv (Fin n) v)) := SymplecticTransfer.principalCongruenceSubgroupGL_open _
  have c : IsCompact (J : Set (GLv (Fin n) v)) := SymplecticTransfer.principalCongruenceSubgroupGL_compact _
  have pos : 0 < ν.real J := ENNReal.toReal_pos (o.measure_ne_zero ν ⟨1, J.one_mem⟩) c.measure_ne_top
  refine ⟨indicator J fun _ => (ν.real J)⁻¹, ⟨Complex.continuous_ofReal.comp (IsClopen.continuous_indicator ⟨c.isClosed, o⟩ continuous_const),
    .intro c fun h m => by rw [indicator_of_notMem m]; rfl, indicator_nonneg fun _ _ => by positivity, ?_⟩,
    fun F => ⟨j + 1, j.succ_pos, fun κ m g => ?_⟩, fun h ne => sub (SymplecticTransfer.principalCongruenceSubgroupGL_anti j.le_succ (mem_of_indicator_ne_zero ne))⟩
  · rw [integral_indicator_const _ o.measurableSet, smul_eq_mul, mul_inv_cancel₀ pos.ne']
  · refine Eq.trans ?_ (integral_mul_left_eq_self _ κ)
    simp only [indicator, SetLike.mem_coe, J.mul_mem_cancel_left m, mul_assoc]

variable [NeZero n]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem BoundedCuspFunction.approx_fin (x : BoundedCuspFunction C) {v} (hv : v ∈ C.S) : ∃ u, Approx u x ∧ ∀ i, Lev ((u i).W v) ∧ ∀ v' ≠ v, (u i).W v' = x.W v' := by
  obtain ⟨ν, _⟩ : ∃ ν : Measure (GLv (Fin n) v), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  have p := x.pure
  have cj : Continuous (finitePlaceEmbeddingGL v : GLv (Fin n) v →* G K n) := LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v
  obtain ⟨a, k, limφ, lim⟩ := exists_seq (finitePlaceEmbeddingGL v) (exists_ker ν) cj p.cu.cont p.ne
  refine ⟨fun i => ⟨smooth ν (finitePlaceEmbeddingGL v) (a i) x.φ, x.w, Function.update x.W v fun g => ∫ h, a i h * x.W v (g * h) ∂ν,
    ⟨p.ps, (k i).1.cu cj p.cu x.bdd, (k i).2.2, almostEverywhereSpherical_update p.ae _ _, ?_⟩, fun g => (k i).1.norm_le fun _ _ => x.bdd _, x.smooth_cen _ _ _,
    fun u m => (Function.update_of_ne (ne_of_mem_of_not_mem hv m).symm _ _).trans (x.off u m)⟩, ⟨limφ, fun _ => tendsto_const_nhds, fun u g => ?_⟩,
    fun i => ⟨?_, fun u ne => Function.update_of_ne ne _ _⟩⟩
  · funext g
    have e := productWhittaker_jF_mul (w := x.w) p.ae v 1 g
    simp only [map_one, one_mul] at e
    rw [(k i).1.wk cj p.ps p.cu.cont x.bdd, p.wk, productWhittaker_update p.ae, smooth, ← integral_const_mul]
    simp only [e, mul_left_comm]
  · rcases eq_or_ne u v with rfl | ne
    · simpa only [Function.update_self] using lim _ (p.cont u) g
    · simpa only [Function.update_of_ne ne] using tendsto_const_nhds
  · simpa only [Function.update_self] using (k i).2.1 _

open scoped Matrix.Norms.Operator in
theorem exists_ker_inf (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] {w W} (p : Pure χ φ w W) (b : ∀ g, ‖φ g‖ ≤ B) (lev : ∀ v, Lev (W v))
    {j : ArchimedeanGL₃ K n →* G K n} (hj : ∀ h, j h = (h, 1)) (V) (hV : V ∈ 𝓝 (1 : ArchimedeanGL₃ K n)) : ∃ a, Ker ν a ∧ IsSmoothBoundedCuspidal (smooth ν j a φ) ∧ ∀ h, a h ≠ 0 → h ∈ V := by
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  obtain ⟨U, o, fx⟩ := p.exists_fix lev
  obtain ⟨a, t, a0, a1, s⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (CP K) n) ν hV
  have cc := RankinSelbergTheory.S1.tcc t
  have cs := RankinSelbergTheory.S1.tcs t
  have sc := sc_of_bdd ν p.cu b o fx t
  refine ⟨fun g => a (RankinSelbergTheory.rI g), ⟨cc, cs, fun g => a0 (RankinSelbergTheory.rI g), a1⟩, ?_, s⟩
  unfold smooth
  simpa only [hj] using sc

theorem BoundedCuspFunction.approx_inf (x : BoundedCuspFunction C) (lev : ∀ v, Lev (x.W v)) : ∃ u, Approx u x ∧ ∀ i, IsSmoothBoundedCuspidal (u i).φ ∧ ∀ v, Lev ((u i).W v) := by
  obtain ⟨ν, _⟩ : ∃ ν : Measure (ArchimedeanGL₃ K n), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  have p := x.pure
  obtain ⟨j, hj⟩ : ∃ j : ArchimedeanGL₃ K n →* G K n, ∀ h, j h = (h, 1) := ⟨MonoidHom.inl _ _, fun _ => rfl⟩
  have cj : Continuous j := (Continuous.prodMk_left (1 : GF K n)).congr fun h => (hj h).symm
  obtain ⟨a, k, limφ, lim⟩ := exists_seq j (exists_ker_inf ν p x.bdd lev hj) cj p.cu.cont p.ne
  refine ⟨fun i => ⟨smooth ν j (a i) x.φ, fun g => ∫ h, a i h * x.w (g * h) ∂ν, x.W,
    ⟨p.ps, (k i).1.cu cj p.cu x.bdd, (k i).2.2, p.ae, ?_⟩, fun g => (k i).1.norm_le fun _ _ => x.bdd _, x.smooth_cen _ _ _, x.off⟩,
    ⟨limφ, lim _ p.cont_inf, fun _ _ => tendsto_const_nhds⟩, fun i => ⟨(k i).2.1, lev⟩⟩
  funext g
  rw [(k i).1.wk cj p.ps p.cu.cont x.bdd, p.wk]
  simp only [smooth, pW, hj, Prod.fst_mul, Prod.snd_mul, mul_one, ← integral_mul_const, mul_assoc]

end ArtinSoluble.X.A12.Norm
