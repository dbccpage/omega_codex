import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.BoxProfileDependence

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space FormsAsCovers.Period Filter Topology MeasureTheory
open Grand.Limit (Divisors units)

variable {F P ι : Type} [Field F] [NumberField F] [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes F Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} {D : Base B (total P) 𝒯} {slow : P → ℝ}

theorem eventually_unit {u : P → ℝ} (m : u ∈ units P) : ∀ᶠ T in (total P).rich, T.Dom 1 u :=
  (Dominates.eventually (Y := total P) (H := 0) ⟨Divisors.unit_mem (add_mem (zero_mem _) m), Divisors.unit_mem (sub_mem (zero_mem _) m)⟩).mono
    fun T h => h 1 (by simpa using T.nef)

def growth (c : ℝ) : ℝ := 4 * c ^ 3 * (c + 1) ^ 2

theorem light_of_twists (J : ι) : ∀ᶠ T in (total P).rich, ∀ ⦃M⦄ ⦃b c : ℝ⦄, (∀ m : ℕ, T.mass (T.twist (-(m • D.fast)) M) ≤ c * m + b) → Light T (D.fibre J) M (T.cost 1 * c) := by
  filter_upwards [eventually_countable_forall.2 fun m => (D.fibre_class J m).eventually, eventually_absorbs (D.fibre_class J 0).convex,
    eventually_div (Space.mem_div (D.fibre_class J 0).convex), eventually_div (D.fibre_div J)] with T dom ⟨R, one, big⟩ f j M b c le
  refine ⟨T.cost 1 * b + T.mass M, fun m => ?_⟩
  obtain ⟨k, l⟩ := exists_nat_ge R
  have : (0 : ℝ) < k := by linarith
  have small := ((dom (k * m) R big).smul (c := -(k : ℝ)⁻¹) (a := (k : ℝ)⁻¹) (by simp)).mono ((inv_mul_le_one₀ this).2 l)
  have := T.cost_cut_constant_pos le_rfl
  grw [mass_third (T.ext_cone ⟨nsmul_mem j m, nsmul_nonneg (D.fibre_nonneg J) m⟩ M),
    show -(m • D.fibre J) = -(k : ℝ)⁻¹ • (k * m) • (D.fibre J - D.fast) + -(m • D.fast) by match_scalars <;> field_simp; ring,
    T.twist_add small.div (neg_mem (nsmul_mem f m)), small.mass_le le_rfl, le]
  linarith

theorem HasDegrees.light_of_steps (h : HasDegrees D slow) (J : ι) : ∀ᶠ T in (total P).rich, ∀ ⦃M⦄ ⦃b c x : ℝ⦄, 0 < x → 0 ≤ c →
    (∀ k : ℕ, T.mass (T.twist (-((k * x) • D.fast)) M) ≤ c * k + b) → Light T (D.fibre J) M (T.cost 1 * (c / x)) := by
  filter_upwards [light_of_twists (D := D) J, h.fast.eventually h.fast.1] with T light flat M b c x px pc le
  obtain ⟨R, one, dom⟩ := T.exists_dom flat.1.1
  have big : 1 ≤ (x + 1) * R := by nlinarith
  have small {r : ℝ} (p : 0 ≤ r) (l : r ≤ x + 1) := (dom.smul (c := r) (abs_le.2 ⟨by linarith, l⟩)).neg.mass_le big
  have := T.cost_cut_constant_pos big; have := T.cost_cut_constant_pos le_rfl
  refine light (b := b + T.cost ((x + 1) * R) * (T.cost 1 * (T.cost ((x + 1) * R) * T.mass M + T.mass M))) fun m => ?_
  obtain ⟨k, r, pr, lr, e⟩ : ∃ (k : ℕ) (r : ℝ), 0 ≤ r ∧ r ≤ x + 1 ∧ m = k * x + r := ⟨⌊m / x⌋₊, m - ⌊m / x⌋₊ * x,
    sub_nonneg.2 ((le_div_iff₀ px).1 (Nat.floor_le (by positivity))), by linarith [(div_lt_iff₀ px).1 (Nat.lt_floor_add_one (m / x))], by ring⟩
  have div (y : ℝ) := neg_mem (Submodule.smul_mem _ y flat.1.1)
  have eff := eff_smul flat.1 pr
  have tri := mass_first (T.ext_cone eff (T.twist (-((k * x) • D.fast)) M))
  rw [← T.twist_add (div _) (div _), T.cone_twist eff (div _)] at tri
  grw [← Nat.cast_smul_eq_nsmul ℝ, e, add_smul, neg_add_rev, tri, le,
    show -((k * x) • D.fast) = -((k * x - ⌊k * x⌋₊) • D.fast) + -(⌊k * x⌋₊ • D.fast) by module, T.twist_add (div _) (neg_mem (flat.nsmul _).1.1),
    small (sub_nonneg.2 (Nat.floor_le (by positivity))) (by linarith [Nat.lt_floor_add_one (k * x)]), (flat.nsmul _).mass_twist ((liesOn_cone eff M).of_smul pr),
    mass_third (T.ext_cone eff M), small pr lr, show c / x * (k * x + r) = c * k + c / x * r by field_simp]
  linarith [show 0 ≤ c / x * r by positivity]

theorem HasDegrees.light_le (h : HasDegrees D slow) (J : ι) {A : ℝ} (pos : 0 < A) : ∀ᶠ T in (total P).rich, ∀ R ≥ 1, T.Dom R (A • D.fast) →
    ∀ M, Light T (D.fibre J) M (T.cost 1 * (T.cost R * T.cost 1 * (T.cost R + 1) * T.mass M / A)) := by
  filter_upwards [light_of_twists (D := D) J, mass_pencil h.fast pos] with T light le R one dom M
  refine light (b := T.cost R * T.mass M) fun m => ?_
  convert le R one dom M (m / A) (by positivity) using 1
  · rw [smul_smul, div_mul_cancel₀ _ pos.ne', Nat.cast_smul_eq_nsmul]
  · ring

theorem HasDegrees.light (h : HasDegrees D slow) (J : ι) : ∀ᶠ T in (total P).rich, ∀ M, ∃ c, Light T (D.fibre J) M c := by
  filter_upwards [h.light_le J one_pos, eventually_div (Submodule.smul_mem _ (1 : ℝ) h.fast.1)] with T le div M
  obtain ⟨R, one, dom⟩ := T.exists_dom div
  exact ⟨_, le R one dom M⟩

variable (h : HasDegrees D slow) (J : ι) {A : ℝ} (pos : 0 < A)
include h pos

theorem HasDegrees.theta_le {θ V} (v : D.Cuts (B.prime J) θ V) {ε : ℝ} (pε : 0 < ε) : ∀ᶠ T in (total P).rich, ∀ ⦃ρ b t M c R⦄, HasSummands T ρ →
    T.IsTest (T.LiesOn (D.special (B.prime J))) b t → 1 ≤ R → T.Dom R (A • slow) → Light T (D.fibre J) M c →
      |t (T.cone V (T.cone (D.fibre J) M))| ≤ b * ρ * growth (T.cost R) / A * ((∫ y, θ y) + ε) * c := by
  obtain ⟨u, unit, x, ⟨px, lx⟩, le⟩ := h.above J v.1 v.2 ε pε
  obtain ⟨E, e, nonneg, eq⟩ : ∃ E ∈ (total P).Div, 0 ≤ E ∧ ∀ p, 0 < D.fibre J p → E p = 4 * (u p + x * slow p) :=
    ⟨(4 : ℝ) • (u + x • slow) ⊔ 0, sup_div (Submodule.smul_mem _ _ (add_mem (Space.mem_div (Divisors.unit_mem unit)) (Submodule.smul_mem _ _ h.pencil.1))) (zero_mem _),
      le_sup_right, fun p q => max_eq_left (mul_nonneg zero_le_four ((D.order_nonneg v.1 v.2 p).trans (le p q).1))⟩
  have j (m : ℕ) : IsFlat (total P) (D.special (B.prime J)) (m • D.fibre J) := let ⟨⟨_, a, e⟩, _, b, e'⟩ := D.flat_fibre (B.prime J) J
    ⟨nsmul_mem (D.fibre_div J) m, nsmul_nonneg (D.fibre_nonneg J) m, ⟨_, nsmul_mem a m, fun p q => by simp [e q]⟩, _, nsmul_mem b m, fun p q => by simp [← e' q]⟩
  have on {m : ℕ} {p} (q : 0 < (m • D.fibre J) p) : 0 < D.fibre J p := pos_of_mul_pos_right (by simpa using q) m.cast_nonneg
  have key (m : ℕ) := box_le (D.special_div _) (j m) v.isFlat e nonneg
    (let ⟨c, p, l⟩ := v.meet; ⟨(m + 1) * c, by positivity, fun y => by
      have a : 0 ≤ D.fibre J y := D.fibre_nonneg J y; have b : 0 ≤ V y := v.4 y
      grw [mul_assoc, ← le_of_abs_le (l y), Pi.inf_apply, Pi.inf_apply, abs_of_nonneg (le_min ((j m).2 y) b), mul_min_of_nonneg _ _ (by positivity)]
      exact min_le_min (by simp [add_mul, a]) (le_mul_of_one_le_left b (by simp))⟩)
    (by
      have k {p} (q : 0 < (m • D.fibre J ⊓ E) p) : 0 < D.fibre J p ∧ slow p = 0 := have o := on (lt_min_iff.1 q).1
        ⟨o, le_antisymm (not_lt.1 fun z => (lt_min_iff.1 q).2.ne' (by rw [eq p o, (le p o).2 z, mul_zero])) (h.pencil.2 p)⟩
      obtain ⟨⟨_, a, e⟩, _, b, e'⟩ := h.flat J v.1
      exact ⟨⟨_, a, fun p q => (v.eq (D.z_pos (k q).1)).trans (e (k q))⟩, _, b, fun p q => (congrArg Neg.neg (v.eq (D.z_pos (k q).1))).trans (e' (k q))⟩)
    fun p q => by grw [eq p (on q), v.eq (D.z_pos (on q)), (le p (on q)).1]
  have twist (m n : ℕ) := eventually_twist (v := -(4 * n : ℝ) • u + -((4 * n * x / A) • A • slow)) (j m).1 (neg_mem (nsmul_mem e n))
    (add_mem (Space.mem_div (Divisors.unit_mem (Submodule.smul_mem _ _ unit))) (by have := h.pencil.1; divisor)) fun p q => by simp [eq p (on q)]; field_simp; ring
  have dom (n : ℕ) := eventually_unit (Submodule.smul_mem _ (-(4 * n : ℝ)) unit)
  simp only [← eventually_countable_forall] at key twist dom
  filter_upwards [key, twist, dom, mass_pencil h.pencil pos, (D.isFlat_fibre (B.prime J) J).eventually (D.special_div _),
    liesOn_box (D.fibre_div J) (D.fibre_nonneg J) v.3 (.self v.3 v.4)] with T key twist dom pencil j ⟨eV, box⟩ ρ b t M c R sum test one big ⟨y, light⟩
  have := T.cost_cut_constant_pos one; have := T.cost_cut_constant_pos le_rfl; have := sum.1; have := test.2; have := px.trans lx
  refine le_of_multiples (b := b * ρ * growth (T.cost R) / A * ((∫ y, θ y) + ε) * y) fun m => ?_
  have := T.mass_nonneg (T.cone (m • D.fibre J) M)
  have k := key m (M := M) (b := T.cost 1 * T.cost R * T.mass (T.cone (m • D.fibre J) M))
    (c := T.cost 1 * T.cost R * (4 * x / A) * (T.cost 1 * (T.cost R + 1)) * T.mass (T.cone (m • D.fibre J) M)) sum test fun n => by
      rw [twist m n _ (liesOn_cone (j.nsmul m).1 M), T.twist_add (dom n).div (neg_mem (Submodule.smul_mem _ _ big.div))]
      grw [(dom n).mass_le le_rfl, pencil R one big _ _ (by positivity)]
      exact le_of_eq (by ring)
  rw [T.cone_comm eV (j.nsmul m).1, (j.multiples test (T.cone_comm eV j.1 M ▸ (box M).of_isBelow v.meet) m).2.1, T.cone_comm j.1 eV, abs_mul, Nat.abs_cast] at k
  have := T.cost_auxFunction_mono_of_nonneg zero_le_one one
  refine k.trans (le_of_le_of_eq (b := b * ρ * (T.cost R + 1) * (T.cost R * T.cost R * (4 * ((∫ y, θ y) + ε) / A) * (T.cost R * (T.cost R + 1)) * (c * m + y)))
    (by gcongr; exact light m) (by rw [growth]; ring))

theorem HasDegrees.box_le [Countable 𝒯] : ∀ᶠ T in (total P).rich, ∀ φ ∈ 𝒯, ∀ ⦃ρ b t M c R⦄, HasSummands T ρ →
    T.IsTest (T.LiesOn (D.special (B.prime J))) b t → 1 ≤ R → T.Dom R (A • slow) → Light T (D.fibre J) M c → D.IsThick T M J →
      |t (D.box T M J φ)| ≤ b * ρ * growth (T.cost R) / A * (∫ y, φ y) * c := by
  refine (eventually_countable_ball (Set.countable_coe_iff (s := (𝒯 : Set (Y → ℝ))).1 ‹_›)).2 fun φ m => ?_
  obtain ⟨V, near⟩ := D.exists_near h.supply (B.prime J) m
  choose! θ near using fun j => @id (D.Near (B.prime J) φ 1 j (V j))
  rename_i late
  filter_upwards [D.tendsto_box m late, eventually_swap (late.mono fun j k => h.theta_le J pos (near j k).1 (Nat.one_div_pos_of_nat (n := j)))]
    with T lim le ρ b t M c R sum test one big light thick
  have := T.cost_cut_constant_pos one; have := sum.1; have := test.2
  have : 0 ≤ growth (T.cost R) := by rw [growth]; positivity
  have : 0 ≤ c := light.elim fun b l => le_of_multiples (b := b) fun n => by simpa using (T.mass_nonneg _).trans (l n)
  have k := (((h.slack.const_add (∫ y, φ y)).add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (b * ρ * growth (T.cost R) / A)).mul_const c
  rw [add_zero, add_zero] at k
  refine le_of_tendsto_of_tendsto (lim sum test thick).abs k ((le.and late).mono fun j ⟨l, k⟩ => (l sum test one big light).trans ?_)
  have i := h.integrable (D.slack_mem j).1
  dsimp only
  grw [← integral_add' (h.supply.1 m).integrable i, ← integral_mono (h.integrable (near j k).1.1) ((h.supply.1 m).integrable.add i) (by simpa using (near j k).2.2)]

end FormsAsCovers.Summit.Fibres
