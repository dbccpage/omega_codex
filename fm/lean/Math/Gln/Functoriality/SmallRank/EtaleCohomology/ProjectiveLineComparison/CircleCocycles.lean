import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
section
open Set Filter Topology
noncomputable section
namespace UniformisedCohomology
namespace RealLineCocyclePeriod
variable {M : Type*} {ι : Type*}

def IsLocallyConstantOn {X : Type*} [TopologicalSpace X] (A : Set X) (f : X → M) : Prop :=
  ∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = f x

theorem IsLocallyConstantOn.of_subtype {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsOpen A) {f : X → M}
    (h : IsLocallyConstant fun t : A => f t) : IsLocallyConstantOn A f := by
  intro x hx
  have h1 := (IsLocallyConstant.iff_eventually_eq _).1 h ⟨x, hx⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  filter_upwards [h1, hA.mem_nhds hx] with y hy hyA
  exact hy ⟨y, hyA⟩ rfl

theorem IsLocallyConstantOn.to_subtype {X : Type*} [TopologicalSpace X] {A : Set X} {f : X → M}
    (h : IsLocallyConstantOn A f) : IsLocallyConstant fun t : A => f t := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  rw [nhds_subtype_eq_comap, eventually_comap]
  filter_upwards [h x x.2] with y hy t ht
  rw [← hy, ht]

theorem IsLocallyConstantOn.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {f : X → M}
    (h : IsLocallyConstantOn A f) {g : Y → X} (hg : Continuous g) : IsLocallyConstantOn (g ⁻¹' A) fun y => f (g y) :=
  fun y hy => (hg.tendsto y).eventually (h _ hy)

theorem IsLocallyConstantOn.const {X : Type*} [TopologicalSpace X] {A S : Set X} {f : X → M} (h : IsLocallyConstantOn A f)
    (hS : IsPreconnected S) (hSA : S ⊆ A) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have h1 : IsLocallyConstant fun t : S => f t := by
    have := (IsLocallyConstantOn.to_subtype (A := S) (f := f) (fun x hx => h x (hSA hx)))
    exact this
  exact h1.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

variable [AddCommGroup M]

theorem exists_sums (c : ℤ → M) : ∃ G : ℤ → M, ∀ j, G j = c j + G (j + 1) := by
  refine ⟨fun j => match j with
    | Int.ofNat k => -∑ i ∈ Finset.range k, c i
    | Int.negSucc k => ∑ i ∈ Finset.range (k + 1), c (-(i : ℤ) - 1), ?_⟩
  intro j
  rcases j with k | k
  · show -∑ i ∈ Finset.range k, c i = c (Int.ofNat k) + -∑ i ∈ Finset.range (k + 1), c i
    rw [Finset.sum_range_succ, Int.ofNat_eq_natCast]
    abel
  · rcases k with _ | k
    · show ∑ i ∈ Finset.range 1, c (-(i : ℤ) - 1) = c (Int.negSucc 0) + -∑ i ∈ Finset.range 0, c i
      simp
    · have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := by
        simp only [Int.negSucc_eq]; push_cast; ring
      rw [h1]
      show ∑ i ∈ Finset.range (k + 1 + 1), c (-(i : ℤ) - 1) = c (Int.negSucc (k + 1)) +
        ∑ i ∈ Finset.range (k + 1), c (-(i : ℤ) - 1)
      have h2 : -((k + 1 : ℕ) : ℤ) - 1 = Int.negSucc (k + 1) := by
        simp only [Int.negSucc_eq]; push_cast; ring
      rw [Finset.sum_range_succ, h2, add_comm]

variable {V : ι → Set ℝ} {w : ι → ι → ℝ → M}

def gridArc (s : ℝ) (j : ℤ) : Set ℝ := Ioo (((j : ℝ) - 1) * s) (((j : ℝ) + 1) * s)

theorem mem_arc_floor {s : ℝ} (hs : 0 < s) (x : ℝ) : x ∈ gridArc s ⌊x / s⌋ := by
  have h1 := (le_div_iff₀ hs).1 (Int.floor_le (x / s))
  have h2 := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one (x / s))
  exact ⟨by nlinarith, h2⟩

theorem arc_inter {s : ℝ} (hs : 0 < s) (j : ℤ) (x : ℝ) :
    x ∈ Ioo ((j : ℝ) * s) (((j : ℝ) + 1) * s) ↔ x ∈ gridArc s j ∧ x ∈ gridArc s (j + 1) := by
  simp only [gridArc, mem_Ioo, Int.cast_add, Int.cast_one, add_sub_cancel_right]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by nlinarith, h2⟩, h1, by nlinarith⟩
  · rintro ⟨⟨_, h2⟩, h3, _⟩
    exact ⟨h3, h2⟩

theorem arc_cases {s : ℝ} (hs : 0 < s) {x : ℝ} {j k : ℤ} (h : x ∈ gridArc s j) (h' : x ∈ gridArc s k) :
    j = k ∨ k = j + 1 ∨ j = k + 1 := by
  have h1 : ((j : ℝ) - 1) * s < ((k : ℝ) + 1) * s := h.1.trans h'.2
  have h2 : ((k : ℝ) - 1) * s < ((j : ℝ) + 1) * s := h'.1.trans h.2
  have h3 := lt_of_mul_lt_mul_right h1 hs.le
  have h4 := lt_of_mul_lt_mul_right h2 hs.le
  have h5 : j - 1 < k + 1 := by exact_mod_cast h3
  have h6 : k - 1 < j + 1 := by exact_mod_cast h4
  omega

theorem line_triv (hV : ∀ i, IsOpen (V i)) (hw : ∀ i j, IsLocallyConstantOn (V i ∩ V j) (w i j))
    (hc : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k → w i j x + w j k x = w i k x)
    {s : ℝ} (hs : 0 < s) (p : ℤ → ι) (hp : ∀ j, gridArc s j ⊆ V (p j)) :
    ∃ b : ι → ℝ → M, (∀ i, IsLocallyConstantOn (V i) (b i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → w i j x = b i x - b j x := by
  have hJ : ∀ j : ℤ, Ioo ((j : ℝ) * s) (((j : ℝ) + 1) * s) ⊆ gridArc s j ∩ gridArc s (j + 1) :=
    fun j x hx => (arc_inter hs j x).1 hx
  set mid : ℤ → ℝ := fun j => ((j : ℝ) + 1 / 2) * s with hmid
  have hm : ∀ j : ℤ, mid j ∈ Ioo ((j : ℝ) * s) (((j : ℝ) + 1) * s) := by
    intro j
    constructor <;> simp only [hmid] <;> nlinarith
  obtain ⟨G, hG⟩ := exists_sums fun j => w (p j) (p (j + 1)) (mid j)
  have step : ∀ (i : ι) (j : ℤ) (x : ℝ), x ∈ V i → x ∈ gridArc s j → x ∈ gridArc s (j + 1) →
      w i (p j) x + G j = w i (p (j + 1)) x + G (j + 1) := by
    intro i j x hi h1 h2
    have h3 : x ∈ Ioo ((j : ℝ) * s) (((j : ℝ) + 1) * s) := (arc_inter hs j x).2 ⟨h1, h2⟩
    have h4 : w (p j) (p (j + 1)) x = w (p j) (p (j + 1)) (mid j) :=
      (hw _ _).const isPreconnected_Ioo
        (fun y hy => ⟨hp _ (hJ j hy).1, hp _ (hJ j hy).2⟩) h3 (hm j)
    rw [hG j, ← hc i (p j) (p (j + 1)) x hi (hp _ h1) (hp _ h2), h4, add_assoc]
  refine ⟨fun i x => w i (p ⌊x / s⌋) x + G ⌊x / s⌋, ?_⟩
  have key : ∀ (i : ι) (j : ℤ) (x : ℝ), x ∈ V i → x ∈ gridArc s j →
      w i (p ⌊x / s⌋) x + G ⌊x / s⌋ = w i (p j) x + G j := by
    intro i j x hi hx
    rcases arc_cases hs (mem_arc_floor hs x) hx with h | h | h
    · rw [h]
    · have := step i ⌊x / s⌋ x hi (mem_arc_floor hs x) (h ▸ hx)
      rw [this, h]
    · have := step i j x hi hx (h ▸ mem_arc_floor hs x)
      rw [this, h]
  constructor
  · intro i x hx
    have hax := mem_arc_floor hs x
    have hop : IsOpen (gridArc s ⌊x / s⌋) := isOpen_Ioo
    filter_upwards [(hV i).mem_nhds hx, hop.mem_nhds hax,
      hw i (p ⌊x / s⌋) x ⟨hx, hp _ hax⟩] with y h1 h2 h3
    rw [key i _ y h1 h2, h3]
  · intro i j x hi hj
    have hq := hp _ (mem_arc_floor hs x)
    show w i j x = (w i (p ⌊x / s⌋) x + G ⌊x / s⌋) - (w j (p ⌊x / s⌋) x + G ⌊x / s⌋)
    rw [← hc i j _ x hi hj hq]
    abel

theorem line_period {L : ℝ} (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i)
    (hVL : ∀ i x, x ∈ V i → x + L ∈ V i)
    (hwL : ∀ i j x, x ∈ V i → x ∈ V j → w i j (x + L) = w i j x)
    {b : ι → ℝ → M} (hb : ∀ i, IsLocallyConstantOn (V i) (b i))
    (hbw : ∀ i j x, x ∈ V i → x ∈ V j → w i j x = b i x - b j x) :
    ∃ μ : M, ∀ i x, x ∈ V i → b i (x + L) = b i x + μ := by
  choose c hc using hcov
  set D : ℝ → M := fun x => b (c x) (x + L) - b (c x) x with hD
  have hDi : ∀ i x, x ∈ V i → D x = b i (x + L) - b i x := by
    intro i x hi
    have h1 := hbw i (c x) x hi (hc x)
    have h2 := hbw i (c x) (x + L) (hVL _ _ hi) (hVL _ _ (hc x))
    rw [hwL _ _ _ hi (hc x), h1] at h2
    simp only [hD]
    rw [sub_eq_sub_iff_add_eq_add] at h2 ⊢
    rw [add_comm, h2]
  have hloc : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hi := hc x
    have ht : Tendsto (fun y : ℝ => y + L) (𝓝 x) (𝓝 (x + L)) :=
      (continuous_id.add continuous_const).tendsto x
    filter_upwards [(hV _).mem_nhds hi, hb _ x hi, ht.eventually (hb _ _ (hVL _ _ hi))] with y h1 h2 h3
    rw [hDi _ y h1, hDi _ x hi, h2, h3]
  refine ⟨D 0, fun i x hi => ?_⟩
  rw [hloc.apply_eq_of_preconnectedSpace 0 x, hDi i x hi]
  abel

theorem line_period_int {L : ℝ} {V' : Set ℝ} {f : ℝ → M} {μ : M}
    (hVL : ∀ x, x ∈ V' ↔ x + L ∈ V') (hf : ∀ x, x ∈ V' → f (x + L) = f x + μ) (k : ℤ) :
    ∀ x, x ∈ V' → x + k * L ∈ V' ∧ f (x + k * L) = f x + k • μ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    have e : x + (((k : ℤ) + 1 : ℤ) : ℝ) * L = x + ((k : ℤ) : ℝ) * L + L := by push_cast; ring
    rw [e]
    exact ⟨(hVL _).1 h1, by rw [hf _ h1, h2, add_smul, one_smul, add_assoc]⟩
  | pred k ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    have e : x + ((-(k : ℤ) : ℤ) : ℝ) * L = x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * L + L := by push_cast; ring
    rw [e] at h1 h2
    refine ⟨(hVL _).2 h1, ?_⟩
    rw [hf _ ((hVL _).2 h1)] at h2
    rw [sub_smul, one_smul, ← add_sub_assoc, ← h2]
    abel
end RealLineCocyclePeriod
end UniformisedCohomology
end
end
section
open Set Filter Topology Real
noncomputable section
namespace UniformisedCohomology
namespace CircleCocycleVanishing
open RealLineCocyclePeriod
variable {M : Type*} [AddCommGroup M] {ι : Type*}

theorem exp_pow (m : ℕ) (x : ℝ) : Circle.exp x ^ m = Circle.exp ((m : ℝ) * x) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← Circle.exp_add]; congr 1; push_cast; ring

theorem exists_step {U : ι → Set Circle} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ u, ∃ i, u ∈ U i) :
    ∃ δ > 0, ∀ x : ℝ, ∃ i, Metric.ball x δ ⊆ Circle.exp ⁻¹' U i := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Icc (-π) π)
    (c := fun i => Circle.exp ⁻¹' U i) isCompact_Icc
    (fun i => (hU i).preimage Circle.exp.continuous)
    (fun x _ => mem_iUnion.2 (hcov _))
  refine ⟨δ, hδ, fun x => ?_⟩
  set a : ℝ := Complex.arg (Circle.exp x) with ha
  have hea : Circle.exp a = Circle.exp x := Circle.exp_arg _
  obtain ⟨i, hi⟩ := h a ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  refine ⟨i, fun y hy => ?_⟩
  have h1 : y - x + a ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
    simpa using hy
  have h2 := hi h1
  rw [mem_preimage, Circle.exp_add, hea, Circle.exp_sub, div_mul_cancel] at h2
  exact h2

theorem circle_kill (n m : ℕ) (hnm : n ∣ m) (hM : ∀ x : M, n • x = 0) {U : ι → Set Circle}
    {z : ι → ι → Circle → M} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ u, ∃ i, u ∈ U i)
    (hz : ∀ i j, IsLocallyConstantOn (U i ∩ U j) (z i j))
    (hc : ∀ i j k u, u ∈ U i → u ∈ U j → u ∈ U k → z i j u + z j k u = z i k u) :
    ∃ B : ι → Circle → M, (∀ i, IsLocallyConstantOn ((fun u : Circle => u ^ m) ⁻¹' U i) (B i)) ∧
      ∀ i j u, u ^ m ∈ U i → u ^ m ∈ U j → z i j (u ^ m) = B i u - B j u := by
  have hV : ∀ i, IsOpen (Circle.exp ⁻¹' U i) := fun i => (hU i).preimage Circle.exp.continuous
  obtain ⟨δ, hδ, hL⟩ := exists_step hU hcov
  choose p hp using fun j : ℤ => hL ((j : ℝ) * δ)
  obtain ⟨b, hb, hbw⟩ := line_triv (V := fun i => Circle.exp ⁻¹' U i)
    (w := fun i j x => z i j (Circle.exp x)) hV
    (fun i j => (hz i j).comp Circle.exp.continuous)
    (fun i j k x => hc i j k _) hδ p (fun j x hx => hp j (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by have := hx.1; nlinarith, by have := hx.2; nlinarith⟩))
  have hper : ∀ i x, x ∈ Circle.exp ⁻¹' U i ↔ x + 2 * π ∈ Circle.exp ⁻¹' U i := by
    intro i x
    simp only [mem_preimage, Circle.exp_add_two_pi]
  obtain ⟨μ, hμ⟩ := line_period (L := 2 * π) (V := fun i => Circle.exp ⁻¹' U i)
    (w := fun i j x => z i j (Circle.exp x)) hV
    (fun x => hcov _) (fun i x => (hper i x).1)
    (fun i j x _ _ => by simp only [Circle.exp_add_two_pi]) hb hbw
  set B : ι → Circle → M := fun i u => b i ((m : ℝ) * Complex.arg u) with hB
  have key : ∀ i x, Circle.exp ((m : ℝ) * x) ∈ U i → B i (Circle.exp x) = b i ((m : ℝ) * x) := by
    intro i x hx
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    have h1 := (line_period_int (hper i) (hμ i) ((m : ℤ) * k) _ hx).2
    have h2 : (((m : ℤ) * k : ℤ) : ℝ) * (2 * π) + (m : ℝ) * x =
        (m : ℝ) * Complex.arg (Circle.exp x) := by
      rw [hk]; push_cast; ring
    obtain ⟨q, rfl⟩ := hnm
    have h3 : (((n * q : ℕ) : ℤ) * k) • μ = 0 := by
      rw [show (((n * q : ℕ) : ℤ) * k) = (q * k) * (n : ℤ) by push_cast; ring, mul_smul,
        natCast_zsmul, hM, smul_zero]
    rw [h3, add_zero, add_comm, h2] at h1
    exact h1
  refine ⟨B, fun i u hu => ?_, fun i j u hi hj => ?_⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    have hx : Circle.exp ((m : ℝ) * x) ∈ U i := by rw [← exp_pow]; exact hu
    rw [← isLocalHomeomorph_circleExp.map_nhds_eq x, eventually_map]
    have ht : Tendsto (fun y : ℝ => (m : ℝ) * y) (𝓝 x) (𝓝 ((m : ℝ) * x)) :=
      (continuous_const.mul continuous_id).tendsto x
    filter_upwards [ht.eventually ((hV i).mem_nhds hx), ht.eventually (hb i _ hx)] with y h1 h2
    rw [key i y h1, key i x hx, h2]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [exp_pow] at hi hj ⊢
    rw [key i x hi, key j x hj]
    exact hbw i j _ hi hj
end CircleCocycleVanishing
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ)

abbrev ConstantCoefficientComplex (T : Type) [TopologicalSpace T] : D Λ (SpecContinuousFunctions T) := (singleTerm₂ Λ (SpecContinuousFunctions T)).obj ((cst Λ (SpecContinuousFunctions T)).obj M)
abbrev ConstantCohomology (T : Type) [TopologicalSpace T] (q : ℤ) : Type 1 := EtaleHypercohomology (ConstantCoefficientComplex M T) q

variable {M}
variable {T T' T'' : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace T'']

def plb {q : ℤ} (f : C(T', T)) (c : ConstantCohomology M T q) : ConstantCohomology M T' q := (DerivedArrowOver.cst (spc f) M).act c q

theorem cohomologyPullback_comp {q : ℤ} (f : C(T', T)) (g : C(T'', T')) (c : ConstantCohomology M T q) :
    plb (f.comp g) c = plb g (plb f c) := by
  unfold plb
  rw [DerivedArrowOver.act_act _ _ _ (spc_comp_spc g f) (d := 0) (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp]

theorem cohomologyPullback_id {q : ℤ} (c : ConstantCohomology M T q) : plb (ContinuousMap.id T) c = c := by
  unfold plb
  rw [spc_id_eq_id, DerivedArrowOver.cst_id, DerivedArrowOver.act_id_map _ _ (by omega), DerivedArrowOver.id_comp]

theorem cohomologyPullback_zero {q : ℤ} (f : C(T', T)) : plb f (0 : ConstantCohomology M T q) = 0 :=
  map_zero ((DerivedArrowOver.cst (spc f) M).actLinearMap q q (by omega))

theorem cohomologyPullback_sub {q : ℤ} (f : C(T', T)) (c c' : ConstantCohomology M T q) : plb f (c - c') = plb f c - plb f c' :=
  map_sub ((DerivedArrowOver.cst (spc f) M).actLinearMap q q (by omega)) c c'

theorem pullback_neg {q : ℤ} (f : C(T', T)) (c : ConstantCohomology M T q) : plb f (-c) = -plb f c :=
  map_neg ((DerivedArrowOver.cst (spc f) M).actLinearMap q q (by omega)) c

theorem cohomologyPullback_eq_zero_of_factor {q : ℤ} (f : C(T', T)) (g : C(T'', T')) (f' : C(T'', T)) (h : f.comp g = f')
    (c : ConstantCohomology M T q) (hc : plb f c = 0) : plb f' c = 0 := by
  rw [← h, cohomologyPullback_comp, hc, cohomologyPullback_zero]

variable (M) in
theorem ConstantSheafPullback.exists_constant_pullback_arrow (f : C(T', T)) : ∃ α : DerivedArrowOver (𝟙 (SpecContinuousFunctions T')) 0 (ConstantCoefficientComplex M T') ((derivedEtalePullback Λ (spc f)).obj (ConstantCoefficientComplex M T)),
    α.comp (DerivedArrowOver.cartesianArrow (spc f) (ConstantCoefficientComplex M T)) (spc f) 0 = DerivedArrowOver.cst (spc f) M :=
  ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bij (𝟙 _) (spc f) (Category.id_comp _) 0 0 (by omega) _).2 _

variable (M) in
def constantCoeffComparison (f : C(T', T)) : DerivedArrowOver (𝟙 (SpecContinuousFunctions T')) 0 (ConstantCoefficientComplex M T') ((derivedEtalePullback Λ (spc f)).obj (ConstantCoefficientComplex M T)) :=
  Classical.choose (ConstantSheafPullback.exists_constant_pullback_arrow M f)

theorem alp_comp_cart (f : C(T', T)) :
    (constantCoeffComparison M f).comp (DerivedArrowOver.cartesianArrow (spc f) (ConstantCoefficientComplex M T)) (spc f) 0 = DerivedArrowOver.cst (spc f) M :=
  Classical.choose_spec (ConstantSheafPullback.exists_constant_pullback_arrow M f)

theorem alp_acyclic (f : C(T', T)) : (constantCoeffComparison M f).Acyc := by
  have h : (constantCoeffComparison M f).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [alp_comp_cart]; exact DerivedArrowOver.cst_isCartesianOfDegree M)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 h).acyc

def pullbackClassTransport (f : C(T', T)) {q : ℤ} (x : PullbackHypercohomologyAlong (ConstantCoefficientComplex M T) (spc f) q) : ConstantCohomology M T' q := (constantCoeffComparison M f).act x q

theorem tra_bijective (f : C(T', T)) (q : ℤ) : Function.Bijective (pullbackClassTransport (M := M) f (q := q)) :=
  alp_acyclic f q q (by omega)

theorem tra_cart_act (f : C(T', T)) {q : ℤ} (c : ConstantCohomology M T q) :
    pullbackClassTransport f ((DerivedArrowOver.cartesianArrow (spc f) (ConstantCoefficientComplex M T)).act c q) = plb f c := by
  unfold pullbackClassTransport plb
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp (spc f)) (d := 0) (by omega) (by omega) (by omega), alp_comp_cart]

theorem tra_map_zero (f : C(T', T)) {q : ℤ} : pullbackClassTransport f (0 : PullbackHypercohomologyAlong (ConstantCoefficientComplex M T) (spc f) q) = 0 :=
  map_zero ((constantCoeffComparison M f).actLinearMap q q (by omega))

theorem tra_map_sub (f : C(T', T)) {q : ℤ} (x y : PullbackHypercohomologyAlong (ConstantCoefficientComplex M T) (spc f) q) : pullbackClassTransport f (x - y) = pullbackClassTransport f x - pullbackClassTransport f y :=
  map_sub ((constantCoeffComparison M f).actLinearMap q q (by omega)) x y

theorem cart_act_eq_zero_iff_pullback_eq_zero (f : C(T', T)) {q : ℤ} (c : ConstantCohomology M T q) :
    (DerivedArrowOver.cartesianArrow (spc f) (ConstantCoefficientComplex M T)).act c q = 0 ↔ plb f c = 0 := by
  rw [← tra_cart_act]
  constructor
  · intro h; rw [h, tra_map_zero]
  · intro h; exact (tra_bijective f q).1 (by rw [h, tra_map_zero])

theorem tra_res_eq_plb (f : C(T', T)) (g : C(T'', T')) (f' : C(T'', T)) (h : spc g ≫ spc f = spc f') {q : ℤ}
    (x : PullbackHypercohomologyAlong (ConstantCoefficientComplex M T) (spc f) q) : pullbackClassTransport f' (x.res (spc g) (spc f') h) = plb g (pullbackClassTransport f x) := by
  unfold pullbackClassTransport plb PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp (spc g)) (d := 0) (by omega) (by omega) (by omega),
    DerivedArrowOver.act_act _ _ _ (Category.comp_id (spc g)) (d := 0) (by omega) (by omega) (by omega)]
  congr 1
  apply ((DerivedArrowOver.cart_isCartesianOfDegree (spc f) (ConstantCoefficientComplex M T)).bij (spc g) (spc f') h 0 0 (by omega) _).1
  simp only
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp (spc g)) h h (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart,
    alp_comp_cart, DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id (spc g)) (Category.id_comp (spc f)) h (a := 0) (b := 0) (c := 0)
    (by omega) (by omega) (by omega), alp_comp_cart, DerivedArrowOver.cst_comp _ h]
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology

def circlesPowerMap (N m : ℕ) : C(Fin N × Circle, Fin N × Circle) :=
  ⟨fun p => (p.1, p.2 ^ m), continuous_fst.prodMk (continuous_snd.pow m)⟩

def CircleKill (Λ : Type) [CommRing Λ] (n : ℕ) : Prop :=
  ∀ (M : ModuleCat.{0} Λ) (N m : ℕ), n ∣ m → ∀ ξ : ConstantCohomology M (Fin N × Circle) 1, plb (circlesPowerMap N m) ξ = 0
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory Set Filter Topology
noncomputable section
namespace UniformisedCohomology
open RealLineCocyclePeriod CircleCocycleVanishing

instance CircleCoverCompactHausdorff.compactHausdorff_fin_prod_circle (N : ℕ) : CHaus (Fin N × Circle) := {}

theorem circleKill (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n] (hH1c : ConstantCoeffHOne Λ) : CircleKill Λ n := by
  intro M N m hnm ξ
  obtain ⟨ι, _, U, z, hU, hcov, hz, hc, hfin⟩ := hH1c (Fin N × Circle) M ξ
  have hM : ∀ x : M, n • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul Λ, Tor.tor, zero_smul]
  have per : ∀ k : Fin N, ∃ B : ι → Circle → M,
      (∀ i, IsLocallyConstantOn ((fun u : Circle => u ^ m) ⁻¹' (Prod.mk k ⁻¹' U i)) (B i)) ∧
      ∀ i j u, u ^ m ∈ Prod.mk k ⁻¹' U i → u ^ m ∈ Prod.mk k ⁻¹' U j →
        z i j (k, u ^ m) = B i u - B j u := fun k =>
    circle_kill (z := fun i j u => z i j (k, u)) n m hnm hM
      (fun i => (hU i).preimage (Continuous.prodMk_right k))
      (fun u => hcov (k, u))
      (fun i j => (IsLocallyConstantOn.of_subtype ((hU i).inter (hU j)) (hz i j)).comp (Continuous.prodMk_right k))
      (fun i j l u => hc i j l (k, u))
  choose B hB1 hB2 using per
  refine hfin (Fin N × Circle) (circlesPowerMap N m) (fun i t => B t.1 i t.2) (fun i => ?_) (fun i j t hi hj => ?_)
  · refine IsLocallyConstantOn.to_subtype (A := circlesPowerMap N m ⁻¹' U i) (f := fun t => B t.1 i t.2) ?_
    rintro ⟨k, u⟩ h
    filter_upwards [(continuous_snd.tendsto (k, u)).eventually (hB1 k i u h),
      (continuous_fst.tendsto (k, u)).eventually ((isOpen_discrete {k}).mem_nhds rfl)] with t h2 h3
    obtain ⟨k', u'⟩ := t
    obtain rfl : k' = k := h3
    exact h2
  · obtain ⟨k, u⟩ := t
    exact hB2 k i j u hi hj
end UniformisedCohomology
end
end
