import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Regular
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Kummer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {g : ℕ}

namespace HodgeTate
open Filter Topology

theorem exists_linearMap {V W : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup W]
    [Module ℚ_[p] W] (R : V → W → Prop) (add : ∀ {x x' y y'}, R x y → R x' y' → R (x + x') (y + y'))
    (smul : ∀ {x y} {a : ℚ_[p]}, R x y → ‖a‖ ≤ 1 → R (a • x) (a • y))
    (unique : ∀ {x y y'}, R x y → R x y' → y = y') (total : ∀ x, ∃ a ≠ (0 : ℚ_[p]), ∃ y, R (a • x) y) :
    ∃ f : V →ₗ[ℚ_[p]] W, ∀ {x y}, R x y → f x = y := by
  let S (x : V) (y : W) : Prop := ∀ᶠ a in 𝓝 (0 : ℚ_[p]), R (a • x) (a • y)
  have hRS {x y} (h : R x y) : S x y := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℚ_[p]) one_pos] with a ha
    exact smul h (mem_closedBall_zero_iff.1 ha)
  have hS {x y} (b : ℚ_[p]) (h : S x y) : S (b • x) (b • y) := by
    have hb : Tendsto (· * b) (𝓝 (0 : ℚ_[p])) (𝓝 0) :=
      (continuous_id.mul continuous_const).tendsto' _ _ (zero_mul b)
    filter_upwards [hb.eventually h] with a ha
    rwa [smul_smul, smul_smul]
  have hex (x : V) : ∃ y, S x y := by
    obtain ⟨a, ha, y, h⟩ := total x
    exact ⟨a⁻¹ • y, inv_smul_smul₀ ha x ▸ hS a⁻¹ (hRS h)⟩
  choose f hf using hex
  have heq {x y} (h : S x y) : f x = y := by
    obtain ⟨a, ⟨h₁, h₂⟩, ha⟩ := (((Eventually.and (hf x) h).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℚ_[p])}ᶜ))).exists
    exact smul_right_injective W ha (unique h₁ h₂)
  refine ⟨⟨⟨f, fun x x' => heq ?_⟩, fun b x => heq (hS b (hf x))⟩, fun h => heq (hRS h)⟩
  filter_upwards [hf x, hf x'] with a h h'
  rw [smul_add, smul_add]
  exact add h h'

theorem norm_prime_eq : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']

theorem norm_prime_lt_one : ‖(p : ℂ_[p])‖ < 1 := norm_prime_eq.trans_lt Padic.norm_p_lt_one

theorem norm_pow_mul_le_iff {j : ℕ} {a : ℂ_[p]} : ‖p ^ j * a‖ ≤ ‖(p : ℂ_[p])‖ ^ j ↔ ‖a‖ ≤ 1 := by
  rw [norm_mul, norm_pow]
  exact mul_le_iff_le_one_right (pow_pos (norm_pos_iff.2 (NeZero.ne _)) j)

theorem norm_mul_le_of_le_one {a b : ℂ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ r :=
  (norm_mul a b).trans_le ((mul_le_of_le_one_right (norm_nonneg a) hb).trans ha)

variable (p) in
def integralSeries : Submonoid (PowerSeries ℂ_[p]) where
  carrier := {P | ∀ i, ‖coeff i P‖ ≤ 1}
  one_mem' i := by rw [PowerSeries.coeff_one]; split_ifs <;> simp
  mul_mem' hP hQ i := by
    rw [PowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ =>
      norm_mul_le_of_le_one (hP _) (hQ _)

variable {t u s s' : X.Ω}

theorem valuation_eq_one (h : s - 1 ∈ z.nonunits) : z.valuation s = 1 := by
  simpa using z.valuation.map_one_add_of_lt (z.mem_nonunits_iff.1 h)

variable (z) in
def oneUnits : Submonoid X.Ω where
  carrier := {s | s ∈ X.universalCover ∧ s - 1 ∈ z.nonunits}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
    refine add_mem ?_ ha.2
    rw [z.mem_nonunits_iff, map_mul, valuation_eq_one ha.2, one_mul]
    exact hb.2

theorem ne_zero_of_mem_oneUnits (h : s ∈ oneUnits z) : s ≠ 0 := by
  rintro rfl
  simpa using valuation_eq_one h.2

theorem inv_mem_oneUnits (h : s ∈ oneUnits z) : s⁻¹ ∈ oneUnits z := by
  refine ⟨inv_mem h.1, ?_⟩
  rw [z.mem_nonunits_iff, ← one_div, div_sub_one (ne_zero_of_mem_oneUnits h), map_div₀,
    valuation_eq_one h.2, div_one, Valuation.map_sub_swap]
  exact h.2

theorem mem_germs_of_mem_oneUnits (h : s ∈ oneUnits z) : s ∈ germs z :=
  mem_germs.2 ⟨h.1, z.mem_of_valuation_le_one _ (valuation_eq_one h.2).le⟩

theorem logDerivative_mem_germs (ht : IsParameter z t) (h : s ∈ oneUnits z) :
    logDerivative t s ∈ germs z := by
  rw [logDerivative, div_eq_mul_inv]
  exact mul_mem (ht.derivation_mem_germs (mem_germs_of_mem_oneUnits h))
    (mem_germs_of_mem_oneUnits (inv_mem_oneUnits h))

variable (z) in
def logCoeff (t s : X.Ω) (i : ℕ) : ℂ_[p] := coeff i (expansion z t (logDerivative t s))

theorem logCoeff_mul (ht : IsParameter z t) (h : s ∈ oneUnits z) (h' : s' ∈ oneUnits z) (i : ℕ) :
    logCoeff z t (s * s') i = logCoeff z t s i + logCoeff z t s' i := by
  unfold logCoeff
  rw [logDerivative_mul t (ne_zero_of_mem_oneUnits h) (ne_zero_of_mem_oneUnits h'),
    ht.expansion_add (logDerivative_mem_germs ht h) (logDerivative_mem_germs ht h'), map_add]

theorem logCoeff_pow (ht : IsParameter z t) (h : s ∈ oneUnits z) (n i : ℕ) :
    logCoeff z t (s ^ n) i = n * logCoeff z t s i := by
  unfold logCoeff
  rw [logDerivative_pow, ht.expansion_mul (natCast_mem _ n) (logDerivative_mem_germs ht h),
    ht.expansion_natCast, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem logCoeff_eq_sum (ht : IsParameter z t) (hu : IsParameter z u) (h : s ∈ oneUnits z) (n : ℕ) :
    logCoeff z u s n = ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1), logCoeff z t s i *
      (coeff m (expansion z u t ^ i) * coeff (n - m) (expansion z u (derivation u t))) := by
  have : logDerivative u s = logDerivative t s * derivation u t := by
    rw [logDerivative, logDerivative, derivation_chain ht.transcendental u s, mul_div_right_comm]
  rw [logCoeff, this, hu.expansion_mul (logDerivative_mem_germs ht h)
    (hu.derivation_mem_germs ht.mem_germs), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ht.coeff_expansion_eq_sum hu (logDerivative_mem_germs ht h), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

variable (D : ResidueDisc Y v z)

structure IsInside (t : X.Ω) : Prop where
  isParameter : IsParameter z t
  integral : ∀ f ∈ D.ring, expansion z t f ∈ integralSeries p

theorem isInside_coord : IsInside D D.coord := ⟨D.isParameter, fun _ hf => D.norm_coeff_le hf⟩

theorem exists_isInside : ∃ t ∈ (⊥ : X.Cover), IsInside D t := by
  have hz := D.isParameter.isPlace
  obtain ⟨π, hπ, hord⟩ := exists_uniformizer hz
  have hpar : IsParameter z π := ⟨hz, (bot_le : ⊥ ≤ X.universalCover) hπ, hord⟩
  obtain ⟨ρ, hρ, hle⟩ := hpar.exists_radius D.isParameter.mem_germs
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hρ (norm_prime_lt_one (p := p))
  have hr : ((p ^ m : ℕ) : X.constants) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hcoord : expansion z (π / ((p ^ m : ℕ) : X.constants)) D.coord ∈ integralSeries p := by
    intro i
    obtain rfl | hi := eq_or_ne i 0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expansion,
        ← constantCoeff_expansion (t := D.coord), ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact D.norm_coeff_le D.coord_mem 0
    · refine le_trans ?_ (hle i hi)
      rw [hpar.expansion_div_constant hr D.isParameter.mem_germs, PowerSeries.coeff_rescale,
        map_natCast, norm_mul, mul_comm, norm_pow, Nat.cast_pow, norm_pow]
      gcongr
  refine ⟨_, div_mem hπ (natCast_mem _ (p ^ m)), hpar.div_constant hr, fun f hf n => ?_⟩
  refine (congrArg norm
    (D.isParameter.coeff_expansion_eq_sum (hpar.div_constant hr) (D.mem_germs hf) n)).trans_le ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    norm_mul_le_of_le_one (D.norm_coeff_le hf i) (pow_mem hcoord i n)

variable {D}

theorem IsInside.norm_logCoeff_le (ht : IsInside D t) (hs : s ∈ D.ring) (h : s ∈ oneUnits z) (i : ℕ) :
    ‖logCoeff z t s i‖ ≤ 1 := by
  have hd : expansion z t (derivation t s) ∈ integralSeries p := fun i => by
    rw [expansion_derivation, PowerSeries.coeff_derivative, ← Nat.cast_succ]
    exact norm_mul_le_of_le_one (ht.integral s hs _) (IsUltrametricDist.norm_natCast_le_one _ _)
  rw [logCoeff, logDerivative, div_eq_mul_inv, ht.isParameter.expansion_mul
    (ht.isParameter.derivation_mem_germs (D.mem_germs hs)) (D.mem_germs (D.inv_mem hs h.2))]
  exact mul_mem hd (ht.integral _ (D.inv_mem hs h.2)) i

variable {c c' : X.Galois → ℚ_[p]} {j : ℕ} {P Q : PowerSeries ℂ_[p]}

variable (D) in
structure IsNormalized (c : X.Galois → ℚ_[p]) (j : ℕ) (s : X.Ω) : Prop where
  isKummer : IsKummer Y c j s
  mem : s ∈ oneUnits z
  pow_mem_ring : s ^ p ^ j ∈ D.ring

variable (D) in
theorem exists_isNormalized (h : IsKummer Y c j s) : ∃ s, IsNormalized D c j s := by
  obtain ⟨f, hf, hring, h₁⟩ := D.normalize s h.mem h.ne_zero _ (NeZero.ne (p ^ j)) h.pow_mem
  have hk := h.mul_of_mem D.isEtale hf (by rintro rfl; simpa using valuation_eq_one h₁)
  exact ⟨_, hk, ⟨hk.mem, h₁⟩, hring⟩

theorem IsNormalized.norm_le (h : IsNormalized D c j s) (ht : IsInside D t) (i : ℕ) :
    ‖p ^ j * logCoeff z t s i‖ ≤ 1 := by
  rw [← Nat.cast_pow, ← logCoeff_pow ht.isParameter h.mem]
  exact ht.norm_logCoeff_le h.pow_mem_ring (pow_mem h.mem _) i

theorem IsNormalized.norm_sub_le {j' : ℕ} (h : IsNormalized D c j s) (h' : IsNormalized D c j' s')
    (hj : j ≤ j') (ht : IsInside D t) (i : ℕ) :
    ‖p ^ j' * logCoeff z t s' i - p ^ j * logCoeff z t s i‖ ≤ ‖(p : ℂ_[p])‖ ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h₁ : s' ^ p ^ m / s ∈ oneUnits z := by
    rw [div_eq_mul_inv]
    exact mul_mem (pow_mem h'.mem _) (inv_mem_oneUnits h.mem)
  have hring : s' ^ p ^ m / s ∈ D.ring := by
    refine D.mem_of_pow_mem _ (h'.isKummer.pow.div_mem h.isKummer) _ (NeZero.ne (p ^ j)) ?_
    rw [div_pow, ← pow_mul', ← pow_add, div_eq_mul_inv]
    exact mul_mem h'.pow_mem_ring (D.inv_mem h.pow_mem_ring (pow_mem h.mem _).2)
  have := logCoeff_mul ht.isParameter h₁ h.mem i
  rw [div_mul_cancel₀ _ h.isKummer.ne_zero, logCoeff_pow ht.isParameter h'.mem, Nat.cast_pow] at this
  rw [pow_add, mul_assoc, this, mul_add, add_sub_cancel_right, norm_pow_mul_le_iff]
  exact ht.norm_logCoeff_le hring h₁ i

variable (D) in
def IsForm (t : X.Ω) (c : X.Galois → ℚ_[p]) (P : PowerSeries ℂ_[p]) : Prop :=
  ∀ j, ∃ s, IsNormalized D c j s ∧ ∀ i, ‖coeff i P - p ^ j * logCoeff z t s i‖ ≤ ‖(p : ℂ_[p])‖ ^ j

theorem exists_isForm (ht : IsInside D t) (hc : c ∈ X.cohomology p (Y ⊔ X.geometric))
    (h : ∀ σ, ‖c σ‖ ≤ 1) : ∃ P, IsForm D t c P := by
  choose s hs using fun j => exists_isNormalized D (exists_isKummer D.isEtale hc h j).choose_spec
  have (i : ℕ) : CauchySeq fun j : ℕ => p ^ j * logCoeff z t (s j) i := by
    refine cauchySeq_of_le_geometric _ 1 (norm_prime_lt_one (p := p)) fun j => ?_
    rw [dist_eq_norm', one_mul]
    exact (hs j).norm_sub_le (hs (j + 1)) j.le_succ ht i
  choose a ha using fun i => cauchySeq_tendsto_of_complete (this i)
  refine ⟨.mk a, fun j => ⟨s j, hs j, fun i => ?_⟩⟩
  rw [PowerSeries.coeff_mk]
  exact le_of_tendsto ((ha i).sub_const _).norm
    (eventually_atTop.2 ⟨j, fun j' hj => (hs j).norm_sub_le (hs j') hj ht i⟩)

namespace IsForm

theorem tendsto (h : IsForm D t c P) (ht : IsInside D t) {s : ℕ → X.Ω}
    (hs : ∀ j, IsNormalized D c j (s j)) (i : ℕ) :
    Tendsto (fun j : ℕ => p ^ j * logCoeff z t (s j) i) atTop (𝓝 (coeff i P)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one (p := p))))
  obtain ⟨s', hs', hle⟩ := h j
  rw [norm_sub_rev, ← sub_add_sub_cancel _ (p ^ j * logCoeff z t s' i)]
  exact norm_add_le_of_both (hle i) ((hs j).norm_sub_le hs' le_rfl ht i)

theorem unique (h : IsForm D t c P) (h' : IsForm D t c Q) (ht : IsInside D t) : P = Q := by
  have hs := fun j => (h j).choose_spec.1
  exact PowerSeries.ext fun i => tendsto_nhds_unique (h.tendsto ht hs i) (h'.tendsto ht hs i)

theorem isLogarithmicLimit (h : IsForm D t c P) (ht : IsInside D t) : IsLogarithmicLimit z t P := by
  have hs := fun j => (h j).choose_spec
  exact ⟨fun i => le_of_tendsto' (h.tendsto ht (fun j => (hs j).1) i).norm fun j => (hs j).1.norm_le ht i,
    fun j => ⟨_, (hs j).1.mem.1, (hs j).1.mem.2, (hs j).2⟩⟩

theorem add (h : IsForm D t c P) (h' : IsForm D t c' Q) (ht : IsInside D t) :
    IsForm D t (c + c') (P + Q) := by
  intro j
  obtain ⟨s, hs, hle⟩ := h j
  obtain ⟨s', hs', hle'⟩ := h' j
  refine ⟨s * s', ⟨hs.isKummer.mul hs'.isKummer, mul_mem hs.mem hs'.mem, ?_⟩, fun i => ?_⟩
  · rw [mul_pow]
    exact mul_mem hs.pow_mem_ring hs'.pow_mem_ring
  · rw [map_add, logCoeff_mul ht.isParameter hs.mem hs'.mem, mul_add, add_sub_add_comm]
    exact norm_add_le_of_both (hle i) (hle' i)

theorem smul (h : IsForm D t c P) (ht : IsInside D t) {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) :
    IsForm D t (a • c) (a • P) := by
  intro j
  obtain ⟨s, hs, hle⟩ := h j
  obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_dist_lt (⟨a, ha⟩ : ℤ_[p])
    (pow_pos (norm_pos_iff.2 (NeZero.ne (p : ℚ_[p]))) j)
  replace hn : ‖a - n‖ ≤ ‖(p : ℚ_[p])‖ ^ j := (dist_eq_norm a n).ge.trans hn.le
  refine ⟨s ^ n, ⟨hs.isKummer.smul hn, pow_mem hs.mem n, ?_⟩, fun i => ?_⟩
  · rw [pow_right_comm]
    exact pow_mem hs.pow_mem_ring n
  · have : coeff i (a • P) - p ^ j * logCoeff z t (s ^ n) i =
        algebraMap ℚ_[p] ℂ_[p] (a - n) * coeff i P + (coeff i P - p ^ j * logCoeff z t s i) * n := by
      rw [PowerSeries.coeff_smul, Algebra.smul_def, logCoeff_pow ht.isParameter hs.mem, map_sub,
        map_natCast]
      ring
    rw [this]
    refine norm_add_le_of_both (norm_mul_le_of_le_one ?_ ((h.isLogarithmicLimit ht).integral i))
      (norm_mul_le_of_le_one (hle i) (IsUltrametricDist.norm_natCast_le_one _ _))
    rwa [norm_algebraMap', norm_prime_eq]

theorem conjugate (h : IsForm D t c P) {σ : X.Galois} (hσ : σ ∈ Y.fixingSubgroup) (hz : σ • z = z)
    (ht : t ∈ Y) : IsForm D t (cyclotomic X σ • conjugation X σ c)
      (P.map (complexAction X σ : ℂ_[p] →+* ℂ_[p])) := by
  intro j
  obtain ⟨s, hs, hle⟩ := h j
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have hk := hs.isKummer.conjugate (σ := σ) fun f hf => by rwa [hfix f hf]
  refine ⟨σ s, ⟨hk, ⟨hk.mem, ?_⟩, ?_⟩, fun i => ?_⟩
  · have := (apply_mem_nonunits_smul (σ := σ)).2 hs.mem.2
    rwa [hz, map_sub, map_one] at this
  · rw [← map_pow]
    exact D.apply_mem σ hσ hz _ hs.pow_mem_ring
  · have hd : σ (logDerivative t s) = logDerivative t (σ s) := by
      rw [logDerivative, logDerivative, map_div₀, apply_derivation, hfix t ht]
    have he := expansion_apply D.isParameter.isPlace hz t (logDerivative t s)
    rw [hd, hfix t ht] at he
    have := hle i
    rw [← norm_complexAction σ, map_sub, map_mul, map_pow, map_natCast] at this
    rw [logCoeff, he, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact this

theorem coeff_eq_zero (h : IsForm D t c P) (h' : IsForm D u c Q) (ht : IsInside D t) (hu : IsInside D u)
    {n : ℕ} (hP : ∀ i ≤ n, coeff i P = 0) : coeff n Q = 0 := by
  choose s hs using fun j => (h j).imp fun _ => And.left
  have sum {ι : Type} (S : Finset ι) (f : ι → ℕ → ℂ_[p]) (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
      Tendsto (fun j => ∑ i ∈ S, f i j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S hf
  refine tendsto_nhds_unique (h'.tendsto hu hs n) ?_
  simp only [fun j => logCoeff_eq_sum ht.isParameter hu.isParameter (hs j).mem n, Finset.mul_sum]
  refine sum _ _ fun m hm => sum _ _ fun i hi => ?_
  have := (h.tendsto ht hs i).mul_const
    (coeff m (expansion z u t ^ i) * coeff (n - m) (expansion z u (derivation u t)))
  rw [Finset.mem_range] at hm hi
  rw [hP i (by omega), zero_mul] at this
  exact this.congr fun j => mul_assoc _ _ _

end IsForm

theorem isForm_zero (h : ∀ j, ∃ s, IsKummer Y c j s ∧ logDerivative D.coord s ∈ v) :
    IsForm D D.coord c 0 := by
  intro j
  obtain ⟨s', hs', hv⟩ := h j
  obtain ⟨s, hs⟩ := exists_isNormalized D hs'
  replace hv := add_mem (D.logDerivative_mem (hs.isKummer.div_mem hs')) hv
  rw [logDerivative_div _ hs.isKummer.ne_zero hs'.ne_zero, sub_add_cancel] at hv
  have hpow : logDerivative D.coord (s ^ p ^ j) ∈ D.ring := by
    rw [logDerivative, div_eq_mul_inv]
    exact mul_mem (D.derivation_mem hs.pow_mem_ring) (D.inv_mem hs.pow_mem_ring (pow_mem hs.mem _).2)
  have hring := D.constant_mul_mem
    (mem_algebraicClosure_iff.1 (inv_mem (natCast_mem X.constants (p ^ j)))) hpow
  rw [logDerivative_pow, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (NeZero.ne _))] at hring
  refine ⟨s, hs, fun i => ?_⟩
  rw [map_zero, zero_sub, norm_neg, norm_pow_mul_le_iff]
  exact D.norm_coeff_le (hring hv) i

theorem IsForm.exists_logDerivative_mem (h : IsForm D D.coord c P) (hZ : ZerosStep)
    (hY : IsGoodAt X Y v g) (hD : HasResidueDiscs Y v) (hP : ∀ i < 2 * g - 1, coeff i P = 0) (j : ℕ) :
    ∃ s, IsKummer Y c j s ∧ logDerivative D.coord s ∈ v := by
  obtain ⟨s, hs, hle⟩ := h j
  refine ⟨s, hs.isKummer, logDerivative_mem_of_coeff hY hD D hs.mem.1 (NeZero.ne (p ^ j))
    hs.isKummer.pow_mem hZ hs.pow_mem_ring hs.mem.2 fun i hi => ?_⟩
  have := hle i
  rwa [hP i hi, zero_sub, norm_neg, norm_pow_mul_le_iff] at this

end HodgeTate

structure IsHodgeTateMap (D : ResidueDisc Y v z) (g : ℕ) (t : X.Ω)
    (ω : X.cohomology p (Y ⊔ X.geometric) →ₗ[ℚ_[p]] PowerSeries ℂ_[p]) : Prop where
  limit : ∀ c : X.cohomology p (Y ⊔ X.geometric), (∀ σ, ‖c.1 σ‖ ≤ 1) → IsLogarithmicLimit z t (ω c)
  eq_zero_iff : ∀ c : X.cohomology p (Y ⊔ X.geometric), (∀ σ, ‖c.1 σ‖ ≤ 1) →
    (ω c = 0 ↔ ∀ j, ∃ s, IsKummer Y c.1 j s ∧ logDerivative D.coord s ∈ v)
  eq_zero_of_coeff : ∀ c, (∀ i < 2 * g - 1, coeff i (ω c) = 0) → ω c = 0
  equivariant : ∀ σ ∈ Y.fixingSubgroup, σ • z = z → ∀ c c' : X.cohomology p (Y ⊔ X.geometric),
    c'.1 = cyclotomic X σ • conjugation X σ c.1 →
    ∀ i, coeff i (ω c') = complexAction X σ (coeff i (ω c))

open HodgeTate in
theorem exists_isHodgeTateMap (hZ : ZerosStep) (hY : IsGoodAt X Y v g) (hD : HasResidueDiscs Y v)
    (D : ResidueDisc Y v z) : ∃ t ∈ (⊥ : X.Cover), IsParameter z t ∧ ∃ ω, IsHodgeTateMap D g t ω := by
  obtain ⟨t, htF, ht⟩ := exists_isInside D
  have scale (c : X.cohomology p (Y ⊔ X.geometric)) : ∃ a ≠ (0 : ℚ_[p]), ∀ σ, ‖(a • c).1 σ‖ ≤ 1 :=
    let ⟨n, hn⟩ := exists_pow_smul_integral c.2
    ⟨_, pow_ne_zero n (NeZero.ne (p : ℚ_[p])), hn⟩
  obtain ⟨ω, hω⟩ := exists_linearMap (p := p)
    (fun (c : X.cohomology p (Y ⊔ X.geometric)) P => IsForm D t c.1 P) (fun h h' => h.add h' ht)
    (fun h ha => h.smul ht ha) (fun h h' => h.unique h' ht)
    fun c => (scale c).imp fun a ha => ⟨ha.1, exists_isForm ht (a • c).2 ha.2⟩
  have form (c : X.cohomology p (Y ⊔ X.geometric)) (hc : ∀ σ, ‖c.1 σ‖ ≤ 1) : IsForm D t c.1 (ω c) := by
    obtain ⟨P, hP⟩ := exists_isForm ht c.2 hc
    rwa [hω hP]
  have integral (c : X.cohomology p (Y ⊔ X.geometric)) (hc : ∀ σ, ‖c.1 σ‖ ≤ 1)
      (h : ∀ i < 2 * g - 1, coeff i (ω c) = 0) :
      ∀ j, ∃ s, IsKummer Y c.1 j s ∧ logDerivative D.coord s ∈ v := by
    obtain ⟨Q, hQ⟩ := exists_isForm (isInside_coord D) c.2 hc
    exact hQ.exists_logDerivative_mem hZ hY hD fun n hn =>
      (form c hc).coeff_eq_zero hQ ht (isInside_coord D) fun i hi => h i (hi.trans_lt hn)
  have zero (c : X.cohomology p (Y ⊔ X.geometric)) (hc : ∀ σ, ‖c.1 σ‖ ≤ 1)
      (h : ∀ j, ∃ s, IsKummer Y c.1 j s ∧ logDerivative D.coord s ∈ v) : ω c = 0 := by
    ext n
    rw [map_zero]
    exact (isForm_zero h).coeff_eq_zero (form c hc) (isInside_coord D) ht fun _ _ => map_zero _
  refine ⟨t, htF, ht.isParameter, ω, fun c hc => (form c hc).isLogarithmicLimit ht,
    fun c hc => ⟨fun h => integral c hc fun i _ => by rw [h, map_zero], zero c hc⟩, fun c h => ?_,
    fun σ hσ hz c c' h i => ?_⟩
  · obtain ⟨a, ha, hc⟩ := scale c
    rw [← smul_eq_zero_iff_right ha, ← map_smul]
    exact zero _ hc (integral _ hc fun i hi => by rw [map_smul, PowerSeries.coeff_smul, h i hi, smul_zero])
  · obtain ⟨a, ha, hc⟩ := scale c
    have hform := (form _ hc).conjugate hσ hz ((bot_le : ⊥ ≤ Y) htF)
    rw [Submodule.coe_smul, map_smul, smul_comm, ← h, ← Submodule.coe_smul] at hform
    have := congrArg (coeff i) (hω hform)
    rw [PowerSeries.coeff_map, ω.map_smul, ω.map_smul, PowerSeries.coeff_smul,
      PowerSeries.coeff_smul] at this
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.coe_coe, map_mul, AlgEquiv.commutes] at this
    exact mul_left_cancel₀ ((map_ne_zero _).2 ha) this

end MainClauses.AnabelianReciprocity.PadicSection.Forms
