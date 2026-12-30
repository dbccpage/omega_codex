import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.FramePlaces
import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.InfinitePlaces
import Gln.GaussianModel.FormsAsCovers.Boundary.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Limit FormsAsCovers.Graph Filter Topology NumberField MeasureTheory
open Tube (position)
open Bars (Whole Long)
open scoped Matrix
variable {n : ℕ} {c : Chain n} {k : GL (Fin n) 𝔸} {x : Fin n → 𝔸} {ρ : ℝ}

def Unseen (k : GL (Fin n) 𝔸) : Prop := ∀ i j, (k.1 - 1) i j ∈ null

theorem Unseen.sub (h : Unseen k) (m : Integral x) (i) : (k.1 *ᵥ x) i - x i ∈ null := by
  simpa [Matrix.sub_mulVec] using show ((k.1 - 1) *ᵥ x) i ∈ null from sum_mem fun j _ => mul_comm (x j) _ ▸ mul_null (m j) (h i j)

theorem Unseen.int (h : Unseen k) (m : Integral x) : Integral (k.1 *ᵥ x) := fun i => by simpa using add_mem (int_of_null (h.sub m i)) (m i)

theorem Standard.unseen (h : Standard c) (bar : Bar c ρ) (p : Unseen k) (q : Unseen k⁻¹) : Standard (k⁻¹ • c) ∧ Bar (k⁻¹ • c) ρ := by
  have B {l s} (B : Born c l s) : Born (k⁻¹ • c) l s := fun i l => have ⟨t, m, v⟩ := B i l
    ⟨_, (c.carries_smul _).mem_stab m, q.int v.int, by simpa only [sub_add_sub_cancel] using add_mem (q.sub v.int i) v.one,
      fun j l => by simpa only [sub_add_cancel] using add_mem (q.sub v.int j) (v.zero j l)⟩
  have A {l s} (A : HasIntegerLeadingCoords c l s) : HasIntegerLeadingCoords (k⁻¹ • c) l s := fun j l x m int z =>
    (A j l _ (mem_stab_moved.1 m) (p.int int) fun i l => by simpa using add_mem (p.sub int i) (z i l)).imp fun _ e => by simpa using sub_mem e (p.sub int j)
  have same {k : GL (Fin n) 𝔸} {x} (p : Unseen k) (m : Integral x) : cube n (k.1 *ᵥ x) = cube n x := by
    simp only [cube_apply, fun i => tile_chi.nice.congr (p.sub m i)]
  have e : k • cube n = cube n := Test.ext fun x => by
    by_cases m : Integral x
    · exact same q m
    rw [not_not.1 (mt (of_cube · |>.1) m)]
    exact by_contra fun z => m (by simpa only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] using p.int (of_cube z).1)
  have W := fun s => (c.carries_smul k⁻¹).upto_eq s (cube n)
  simp only [OrderIso.refl_apply, inv_inv, e] at W
  exact ⟨⟨fun s => isBall_smul (h.ball s) _, fun i => (h.bar i).imp fun _ => .imp B A⟩,
    fun i => (bar i).imp fun _ => .imp fun _ a => ⟨a.1, B a.2.1, A a.2.2.1, by simpa only [cubeUpto, W, sub_sub_sub_cancel_right] using a.2.2.2⟩⟩

theorem eventually_unseen : ∀ᶠ k : GL (Fin n) 𝔸 in 𝓝 1, realGL k = 1 → Unseen k :=
  (eventually_all.2 fun i => eventually_all.2 fun j => ((Units.continuous_val.sub (continuous_const (y := 1))).matrix_elem i j).snd.tendsto' (1 : GL (Fin n) 𝔸) 0 (by simp)
    ((isOpen_multiples two_ne_zero).mem_nhds (zero_mem _))).mono fun k h e i j => mem_null.2 ⟨sub_eq_zero.2
      ((congrArg (·.1 i j) e).trans (congrFun₂ (Matrix.map_one (Prod.fst : 𝔸 → ℝ) rfl rfl) i j).symm), h i j⟩

variable [HasField n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P] {τ : P → ℝ}

structure IsProfile (τ : P → ℝ) : Prop where
  flat : FlatOn {p | IsFinite (pair p).chain} τ
  nonneg (p : P) : 0 ≤ τ p
  le (R : ℝ) : ∃ K ≥ 0, ∀ σ, |σ| < R → ∀ p, graph (pair p).det σ ≤ K * τ p

theorem isProfile_theta {Φ : ℝ → ℝ} {φ : Exponent (base n)} (cont : Continuous Φ) (pos : ∀ σ, 0 < Φ σ)
    (sum : ∀ c : Chain (base n), c.IsFixed → IsFinite c → HasSum (fun σ => graph c σ * Φ σ) (c.val φ)) : IsProfile fun p : P => |(pair p).det.val φ| := by
  have z (c : Chain (base n)) (σ) := mul_nonneg (graph_nonneg c σ) (pos σ).le
  refine ⟨(FlatOn.of_unit ((PairPlaces.dets P).unit φ)).congr fun p m => .symm (abs_of_nonneg ((sum _ (pair p).det_fixed ((pair p).isFinite_det.2 m)).nonneg (z _))),
    fun _ => abs_nonneg _, fun R => ?_⟩
  obtain ⟨a, za, le⟩ := (isCompact_Icc (a := -R) (b := R)).exists_forall_le' cont.continuousOn fun σ _ => pos σ
  refine ⟨a⁻¹, by positivity, fun σ l p => le_of_ne_zero (by positivity) fun ne => (le_inv_mul_iff₀' za).2 ?_⟩
  have := graph_nonneg (pair p).det σ
  grw [le σ (abs_le.1 l.le), ← le_abs_self]
  exact le_hasSum (sum _ (pair p).det_fixed (isFinite_of_graph (pair p).det_fixed ne)) σ fun _ _ => z ..

variable [NeZero n] (T : IsProfile τ) (two : 2 ≤ frank n) (whole : ∀ᶠ p in almost P, Whole (pair p).chain)
include T two whole

theorem IsProfile.finite : ∃ ε > 0, ε ≤ Bars.slack n ∧ ∃ R : GL (Fin n) 𝔸 → ℝ, ∀ᶠ p in almost P, (pair p).chain.z = 0 → ∀ h ∈ linearGL n, ∀ ρ,
    Long ((ratGL (squares n).mat * h) • (pair p).chain) ε 2 ρ → ρ ≤ R h * τ p := by
  generalize squares n = Q
  choose K zK le using T.le
  have (R : ℕ) : ∀ᶠ p in almost P, ∀ a ∈ {a : GL (Fin n) 𝔸 × GL (Fin n) ℝ | a.1 ∈ linearGL n ∧ a.2 ∈ interior {g | Q.Near g} ∧ |position (a.1⁻¹ * up a.2)| < R},
      (pair p).chain.z = 0 → Tri ((ratGL Q.mat * a.1) • (pair p).chain) a.2 → ∀ ρ, Bar ((up a.2)⁻¹ • (ratGL Q.mat * a.1) • (pair p).chain) ρ → ρ ≤ K R * τ p := by
    refine eventually_of_nhds fun ⟨h, g⟩ ⟨lin, near, lt⟩ => ?_
    obtain ⟨f, ef⟩ : ∃ f : GL (Fin n) 𝔸 × GL (Fin n) ℝ → _, f = fun a => ratGL Q.mat * h * (ratGL Q.mat * a.1)⁻¹ * up a.2 := ⟨_, rfl⟩
    have cf : Tendsto f (𝓝 (h, g)) (𝓝 (up g)) := ef ▸ Continuous.tendsto' (by fun_prop) _ _ (by group)
    have real (g : GL (Fin n) ℝ) : realGL (up g) = g := realGL_joinGL g 1
    have cr := (continuous_realGL.tendsto' _ _ (real g)).comp cf
    have cu := (continuous_up.tendsto g).comp cr
    have ck := cu.inv.mul cf
    rw [inv_mul_cancel] at ck
    refine ⟨_, (cr.eventually (isOpen_interior.mem_nhds near)).and <| ((((continuous_absDet.tendsto _).comp (cu.const_mul h⁻¹)).log (absDet_pos _).ne').neg.abs.eventually_lt_const lt).and <|
      ck.eventually (eventually_unseen.and ((continuous_inv.tendsto' 1 1 inv_one).eventually eventually_unseen)), ?_⟩
    filter_upwards [bar_le_flat P Q two whole lin (T.flat.const_mul (K R)) (mul_nonneg (zK _) <| T.nonneg ·) (isOpen_lt continuous_abs continuous_const) (le R)]
      with p H a ⟨near, lt, u, v⟩ z t ρ bar
    have := t.unseen bar (v (by simp [real])) (by rw [inv_inv]; exact u (by simp [real]))
    simp only [Function.comp] at this
    rw [show ((up (realGL (f a)))⁻¹ * f a)⁻¹⁻¹ • (up a.2)⁻¹ • (ratGL Q.mat * a.1) • (pair p).chain = (up (realGL (f a)))⁻¹ • (ratGL Q.mat * h) • (pair p).chain by
      generalize realGL (f a) = g; simp only [smul_smul, ef]; congr 1; group] at this
    exact H _ ⟨near, lt⟩ (by simpa) this.1 ρ this.2
  obtain ⟨C, zC, compare⟩ := exists_compare (cube_nonneg (n := n)) cube_zero
  have small : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, |position (up g)| < 1 :=
    (((continuous_absDet.comp continuous_up).tendsto _).log (absDet_pos _).ne').neg.abs.eventually_lt_const (by simp)
  obtain ⟨ε, zε, lε, std⟩ := exists_standard (inter_mem (interior_mem_nhds.2 Q.eventually_near) (small.and (eventually_inv compare)))
  refine ⟨ε, zε, lε, fun h => C * K ⌈|position h⁻¹| + 1⌉₊, ?_⟩
  filter_upwards [eventually_countable_forall.2 this, whole] with p a w z h lin ρ ⟨t, y, d, bars, long⟩
  obtain ⟨-, g, m, -, T, b⟩ := std bars (w.smul _) (by simpa)
  rw [mul_assoc, ← div_le_iff₀' zC]
  refine a _ (h, g) ⟨lin, m.1, lt_of_lt_of_le ?_ (Nat.le_ceil _)⟩ z T _ fun k =>
    ⟨_, _, (bars.lt k).le, (b k).1, (b k).2, (div_le_iff₀' zC).2 ((long k).trans (le_trans ?_ (m.2.2 _ (bars.lt k).le)))⟩
  · rw [position, map_mul, Real.log_mul (absDet_pos _).ne' (absDet_pos _).ne', neg_add]
    exact (abs_add_le ..).trans_lt (add_lt_add_right m.2.1 _)
  rw [map_inv, inv_inv, smul_inv_smul]
  exact measureReal_mono (fun x m => ⟨integral_iff.2 m.2, fun j => (Bars.abs_real_le x j).trans m.1⟩) (isCompact_brick 1).measure_ne_top

variable (τ) in
def OnLeaf : Prop := ∀ K, ∃ C, ∀ᶠ p in almost P, ∀ (b : BlurredBall n n) E, (pair p).chain.IsSmoothedChain b → Weak b (.exp (-E)) →
  (pair p).chain.z ≤ K * (pair p).chain.mirror.z → (pair p).chain.mirror.z ≤ K * (pair p).chain.z → (pair p).chain.z * E ≤ C * (τ p + (pair p).chain.z)

theorem IsProfile.long_le (leaf : OnLeaf τ) : ∃ ε > 0, ∃ R : GL (Fin n) 𝔸 → ℝ, ∀ᶠ p in almost P, ∀ h ∈ linearGL n, ∀ ρ,
    Long ((ratGL (squares n).mat * h) • (pair p).chain) ε 2 ρ → ρ ≤ R h * (τ p + (pair p).chain.z) := by
  obtain ⟨ε, zε, le, R, fin⟩ := T.finite two whole
  obtain ⟨C, zC, inf⟩ := long_blurred n
  choose D leaf using fun K : ℕ => leaf K
  let K (h : GL (Fin n) 𝔸) := ⌈max (C / absDet h) (C * absDet h)⌉₊
  refine ⟨ε, zε, fun h => max (R h) (C * max 1 (D (K h))), ?_⟩
  filter_upwards [fin, whole, eventually_countable_forall.2 leaf] with p fin w leaf h lin ρ long
  have zτ := T.nonneg p
  generalize (pair p).chain = c at *
  obtain z | z := c.z_nonneg.eq_or_lt'
  · grw [z, add_zero, ← le_max_left]; exact fin z h lin ρ long
  grw [← le_max_right (R h)]
  obtain l | l := le_total ρ (C * c.z)
  · grw [← le_max_left, ← zτ]; simpa
  obtain ⟨lo, hi, b, E, B, weak, le⟩ := inf (w.smul _) (by simpa) le long (by simpa)
  obtain ⟨b, B, weak⟩ := weak.smul B (ratGL (squares n).mat * h)⁻¹
  have e (g : GL (Fin n) 𝔸) : (g • c).mirror.z = (absDet g)⁻¹ * c.mirror.z := by
    simpa [Tube.view] using Tube.view_mirror_z (c := c) (h := g⁻¹ * (ratGL (Tube.coords n).mat)⁻¹)
  simp only [e, smul_z, map_mul, absDet_rationalGL, one_mul, inv_smul_smul] at lo hi le B
  have := c.mirror.z_nonneg
  grw [le, ← le_max_right, mul_assoc, leaf (K h) b E B weak]
  · grw [← show C / absDet h ≤ K h from (le_max_left ..).trans (Nat.le_ceil _), lo]; exact le_of_eq (by ring)
  · grw [← show C * absDet h ≤ K h from (le_max_right ..).trans (Nat.le_ceil _), (inv_mul_le_iff₀ (absDet_pos h)).1 hi]; exact le_of_eq (by ring)

theorem IsProfile.lower (leaf : OnLeaf τ) (g) : ∃ ε > 0, ∃ N ≠ 0, ∃ R Z, Small (fun p : P => (pair p).chain) Z ∧
    ∀ᶠ p in almost P, ∀ ρ, Long ((ratGL (squares n).mat * resGL n g) • (pair p).chain) ε N ρ → ρ ≤ R * τ p + Z p := by
  obtain ⟨ε, z, R, h⟩ := T.long_le two whole leaf
  refine ⟨ε, z, 2, two_ne_zero, R (resGL n g), fun p => R (resGL n g) * (pair p).chain.z, ⟨1, one_ne_zero, _, abs_nonneg (R (resGL n g)), fun p => ?_⟩,
    h.mono fun p a ρ l => (a _ (restrictScalarsGL_mem ..) ρ l).trans_eq (mul_add ..)⟩
  dsimp only
  generalize (pair p).chain = c
  rw [abs_mul, abs_of_nonneg c.z_nonneg, legs]; gcongr; linarith [c.mirror.z_nonneg, c.fibreWeight_nonneg 1, c.mirror.fibreWeight_nonneg 1]

end FormsAsCovers.Boundary.Lower
