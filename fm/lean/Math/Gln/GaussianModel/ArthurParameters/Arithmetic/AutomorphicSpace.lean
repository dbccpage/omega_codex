import Gln.GaussianModel.ArthurParameters.Arithmetic.ReductionTheory
import Gln.GaussianModel.ArthurParameters.Arithmetic.InvariantMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Chevalley
open NumberField Matrix Arithmetic MeasureTheory GaussianFoundations.Ideles
open scoped AdeleRing Pointwise ENNReal
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (E : Type) [Field E] [NumberField E]

instance : BorelSpace (G.Space E) := ⟨rfl⟩
instance : StandardBorelSpace (G.Space E) := Arithmetic.standardBorel

theorem exists_many : ∃ Z : Set (G.points 𝔸[E]), IsCompact Z ∧ ∀ s ≥ 0, ∃ S : Finset (G.rational E), 2 ^ ⌊‖s‖⌋₊ ≤ S.card ∧
    ∀ γ ∈ S, (split G E s)⁻¹ * γ * split G E s ∈ Z := by
  classical
  let x (i) (c : 𝔸[E]) : G.points 𝔸[E] := ⟨_, G.x_mem (C.simple i) c⟩
  refine ⟨insert 1 (⋃ i, x i '' cube E 1), (isCompact_iUnion fun i => isCompact_cube.image (by fun_prop)).insert 1, fun s pos => ?_⟩
  obtain e | ne := eq_zero_or_pos ⌊‖s‖⌋₊
  · exact ⟨{1}, by simp [e]⟩
  obtain ⟨i, l⟩ : ∃ i, ⌊‖s‖⌋₊ ≤ ‖s i‖ := by simpa using (pi_norm_lt_iff (Nat.cast_pos.2 ne)).not.1 (Nat.floor_le (norm_nonneg s)).not_gt
  refine ⟨(Finset.range (2 ^ ⌊‖s‖⌋₊)).image fun k : ℕ => ⟨x i k, _, G.x_mem (C.simple i) (k : E), by simp [map_x, x]⟩, ?_,
    Finset.forall_mem_image.2 fun k m => .inr (Set.mem_iUnion.2 ⟨i, _, cube_mono ?_ (mul_mem_cube (dilate_mem (-s i)) (nat_mem_cube k)), ?_⟩)⟩
  · rw [Finset.card_image_of_injective _ fun j k e => ?_, Finset.card_range]
    have := G.prod_inj C.reg (l := [C.simple i]) (c := fun _ => (j : 𝔸[E])) (d := fun _ => k) (by simp) (by simp [C.A_reg_pos]) (by simpa [x] using e)
    exact Nat.cast_injective (R := E) (AdeleRing.algebraMap_injective (𝓞 E) E (by simpa using this))
  · rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _), ← Real.norm_of_nonneg (pos i)]
    grw [← l, ← Real.exp_one_pow, ← Real.exp_one_gt_two]
    exact mod_cast (Finset.mem_range.1 m).le
  · exact Subtype.ext (by simp [x, split, mul_assoc, x_mul_torus, char_dilate, pair_simple, dilate_neg])

theorem exists_invariant : ∃ μ : Measure (G.Space E), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ μ := by
  obtain ⟨Z, c, red⟩ := reduction G E
  obtain ⟨Z', c', many⟩ := G.exists_many E
  have k := ((isCompact_Icc (a := 0) (b := 1)).image (continuous_split G E)).mul (c'.mul c)
  let Y (m : ι → ℕ) := ((split G E fun i => m i)⁻¹ * ·) ⁻¹' (split G E '' .Icc 0 1 * (Z' * Z))
  have y (m : ι → ℕ) : MeasurableSet (Y m) := measurable_const_mul _ k.measurableSet
  let f (p : Σ M, ι → Fin M) := (Y (p.2 ·)).indicator fun _ => ENNReal.ofReal (2⁻¹ ^ p.1 * 2)
  have m (p) : Measurable (f p) := measurable_const.indicator (y _)
  refine exists_measure .haar (f := fun g => ∑' p, f p g) (.tsum m) ?_ fun g => ?_
  · rw [lintegral_tsum fun p => (m p).aemeasurable]
    simp only [f, lintegral_indicator_const (y _)]
    simp only [Y, measure_preimage_mul, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ k.measure_lt_top
    convert ((summable_pow_mul_geometric_of_norm_lt_one (Fintype.card ι) (r := (2⁻¹ : ℝ)) (by norm_num)).mul_right 2).tsum_ofReal_lt_top using 1
    rw [ENNReal.tsum_sigma']
    exact tsum_congr fun M => by rw [mul_assoc, ← Nat.cast_pow, ← nsmul_eq_mul, ENNReal.ofReal_nsmul]; simp
  obtain ⟨γ, hγ, s, pos, h⟩ := red g
  obtain ⟨S, card, p⟩ := many s pos
  grw [← (Equiv.mulRight (⟨γ, hγ⟩ : G.rational E)).tsum_eq, ENNReal.tsum_comm,
    ← ENNReal.le_tsum ⟨⌊‖s‖⌋₊ + 1, fun i => ⟨⌊s i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono ((le_abs_self _).trans (norm_le_pi_norm s i)))⟩⟩,
    ← ENNReal.sum_le_tsum S, Finset.sum_congr rfl fun δ m => Set.indicator_of_mem ?_ _]
  · rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, ENNReal.one_le_ofReal, nsmul_eq_mul]
    grw [← card]; simp [pow_succ]
  refine ⟨_, ⟨fun i => s i - ⌊s i⌋₊, ⟨fun i => Nat.zero_le_self_sub_floor (pos i), fun i => (Nat.self_sub_floor_lt_one _).le⟩, rfl⟩,
    _, Set.mul_mem_mul (p δ m) h, eq_inv_mul_of_mul_eq ?_⟩
  beta_reduce
  rw [← mul_assoc, ← split_add]; simp [Pi.add_def, mul_assoc]

def measure : Measure (G.Space E) := (G.exists_invariant E).choose

instance : IsProbabilityMeasure (G.measure E) := (G.exists_invariant E).choose_spec.1
instance : SMulInvariantMeasure (G.points 𝔸[E]) (G.Space E) (G.measure E) := (G.exists_invariant E).choose_spec.2
instance : (G.measure E).IsOpenPosMeasure := isOpenPosMeasure _

def haar : Measure (G.points 𝔸[E]) := Arithmetic.lift (G.measure E)

instance : (G.haar E).IsHaarMeasure := inferInstanceAs (Arithmetic.lift (G.measure E)).IsHaarMeasure

variable {E}

theorem eq_measure (m : Measure (G.Space E)) [IsProbabilityMeasure m] [SMulInvariantMeasure (G.points 𝔸[E]) _ m] : m = G.measure E := measure_unique _ _

theorem lintegral_haar {f : G.points 𝔸[E] → ℝ≥0∞} (m : Measurable f) :
    ∫⁻ g, f g ∂G.haar E = ∫⁻ ω, ∑' γ : G.rational E, f (ω.out * γ) ∂G.measure E := lintegral_lift _ m

theorem ae_haar (p : G.Space E → Prop) : (∀ᵐ g : G.points 𝔸[E] ∂G.haar E, p g) ↔ ∀ᵐ ω ∂G.measure E, p ω := ae_lift _

theorem ergodic_away (v : Place E) {f : G.Space E → ℂ} (m : AEMeasurable f (G.measure E))
    (h : ∀ g, G.component v g = 1 → (fun ω => f (g • ω)) =ᵐ[G.measure E] f) : ∃ c, f =ᵐ[G.measure E] fun _ => c := by
  obtain ⟨f', m, e⟩ := m
  refine (Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun s ms => ?_).imp fun _ => e.trans
  rw [← ae_haar, ← ae_haar]
  refine ergodic (G.haar E) (Λ := G.rational E) (G.component v).ker (s := {g | f' (QuotientGroup.mk g) ∈ s}) (fun g => ?_) (QuotientGroup.continuous_mk.measurable (m ms))
    (fun g k => (G.ae_haar fun ω : G.Space E => f' (g • ω) ∈ s → f' ω ∈ s).2 ?_) fun γ k g => by simp [QuotientGroup.mk_mul_of_mem g k]
  · simpa using map_mem_closure (f := fun x => g * (G.place v (G.component v g))⁻¹ * G.place v x)
      (t := SetLike.coe (G.component v).ker * SetLike.coe (G.rational E))
      (by fun_prop) (G.dense_component v (G.component v g)) (Set.forall_mem_image.2 fun γ k => ⟨_, by simp, γ, k, inv_mul_cancel_right ..⟩)
  · filter_upwards [h g k, e, (measurePreserving_smul g (G.measure E)).quasiMeasurePreserving.ae e] with ω p q r
    rw [← r, p, q]; exact id

end ArthurParameters.Chevalley
