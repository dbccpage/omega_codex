import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Atoms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter MeasureTheory

variable {Ω K I W : Type*} [Field K] [MeasureSpace W]

structure HasProductFormula (v : W → AbsoluteValue K ℝ) (infinite : Set W) : Prop where
  integrable : ∀ a ≠ 0, Integrable fun w => Real.log (v w a)
  integral_eq : ∀ a ≠ 0, ∫ w, Real.log (v w a) = 0
  measurable : MeasurableSet infinite
  volume_eq : volume infinite = 1
  map_rat : ∀ w ∈ infinite, ∀ q : ℚ, v w q = |(q : ℝ)|

variable {v : W → AbsoluteValue K ℝ} {infinite : Set W}

theorem HasProductFormula.card_le (H : HasProductFormula v infinite) {h : W → ℝ} (hh : Integrable h)
    {S : Finset Ω} {a : Ω → K} (ha : ∀ z ∈ S, a z ≠ 0)
    (hfin : ∀ z ∈ S, ∀ᵐ w, w ∉ infinite → v w (a z) ≤ Real.exp (h w))
    (hinf : ∀ᵐ w, w ∈ infinite → ∑ z ∈ S, v w (a z) ^ 2 ≤ (2 * Real.exp (h w)) ^ 2) :
    S.card ≤ Real.exp (2 * (∫ w, h w) + 3) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using (Real.exp_pos _).le
  set n : ℝ := (S.card : ℝ) with hn
  have hpos : 0 < n := by simpa [hn] using hne
  have hind : Integrable (infinite.indicator fun _ => (3 - Real.log n) / 2) :=
    (integrable_indicator_iff H.measurable).2 (integrableOn_const (by simp [H.volume_eq]))
  have key : ∀ᵐ w, ∑ z ∈ S, Real.log (v w (a z)) ≤
      n * (h w + infinite.indicator (fun _ => (3 - Real.log n) / 2) w) := by
    filter_upwards [(eventually_all_finset S).2 hfin, hinf] with w h1 h2
    by_cases hw : w ∈ infinite
    · have h3 (z) (hz : z ∈ S) : 2 * Real.log (v w (a z)) ≤
          n / Real.exp (h w) ^ 2 * v w (a z) ^ 2 + (2 * h w - Real.log n - 1) := by
        have hv := (v w).pos (ha z hz)
        have := Real.log_le_sub_one_of_pos (x := n / Real.exp (h w) ^ 2 * v w (a z) ^ 2) (by positivity)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_div hpos.ne' (by positivity)] at this
        simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at this
        linarith
      have h4 := Finset.sum_le_sum h3
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        ← hn] at h4
      have h5 : n / Real.exp (h w) ^ 2 * ∑ z ∈ S, v w (a z) ^ 2 ≤ 4 * n :=
        (mul_le_mul_of_nonneg_left (h2 hw) (by positivity)).trans_eq (by field_simp; ring)
      rw [Set.indicator_of_mem hw]
      linarith
    · simpa [hw] using Finset.sum_le_card_nsmul S _ (h w) fun z hz =>
        (Real.log_le_iff_le_exp ((v w).pos (ha z hz))).2 (h1 z hz hw)
  have := integral_mono_ae (integrable_finsetSum S fun z hz => H.integrable _ (ha z hz))
    ((hh.add hind).const_mul n) key
  rw [integral_finsetSum S fun z hz => H.integrable _ (ha z hz),
    Finset.sum_eq_zero fun z hz => H.integral_eq _ (ha z hz), integral_const_mul,
    integral_add' hh hind, integral_indicator_const _ H.measurable] at this
  have := nonneg_of_mul_nonneg_right this hpos
  simp only [Measure.real, H.volume_eq, ENNReal.toReal_one, one_smul] at this
  rw [← Real.log_le_iff_le_exp hpos]
  linarith

theorem sum_sq_le_of_forall [CharZero K] {v : AbsoluteValue K ℝ} (hv : ∀ q : ℚ, v q = |(q : ℝ)|)
    {S : Finset Ω} {m : Ω → K} (hm : ∀ z ∈ S, m z ≠ 0) {c : ℝ}
    (h : ∀ a : Ω → K, ∑ z ∈ S, v (a z) ^ 2 ≤ 1 → v (∑ z ∈ S, m z * a z) ≤ c) :
    ∑ z ∈ S, v (m z) ^ 2 ≤ (2 * c) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using sq_nonneg (2 * c)
  have hpos : 0 < ∑ z ∈ S, v (m z) ^ 2 := Finset.sum_pos (fun z hz => pow_pos (v.pos (hm z hz)) 2) hne
  obtain ⟨R, hR, hsum⟩ : ∃ R > 0, ∑ z ∈ S, v (m z) ^ 2 = R ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hpos, (Real.sq_sqrt hpos.le).symm⟩
  choose! q hq hq' using fun z hz =>
    exists_rat_btwn (half_lt_self (div_pos (pow_pos (v.pos (hm z hz)) 2) hR))
  have h1 := h (fun z => q z / m z) <| calc
    _ ≤ ∑ z ∈ S, (v (m z) / R) ^ 2 := Finset.sum_le_sum fun z hz => by
        refine pow_le_pow_left₀ (v.nonneg _) ?_ 2
        rw [map_div₀, hv, abs_of_nonneg (le_trans (by positivity) (hq z hz).le),
          div_le_iff₀ (v.pos (hm z hz))]
        exact (hq' z hz).le.trans_eq (by ring)
    _ = 1 := by simp only [div_pow, ← Finset.sum_div, hsum]; field_simp
  rw [Finset.sum_congr rfl fun z hz => mul_div_cancel₀ _ (hm z hz), ← Rat.cast_sum, hv,
    Rat.cast_sum] at h1
  have h2 := Finset.sum_le_sum fun z hz => (hq z hz).le
  rw [← Finset.sum_div, ← Finset.sum_div, hsum, sq, mul_div_cancel_right₀ _ hR.ne'] at h2
  rw [hsum]
  exact pow_le_pow_left₀ hR.le (by linarith [le_abs_self (∑ z ∈ S, (q z : ℝ))]) 2

def Isolates (B : Set (Ω → K)) (r : Setoid Ω) (z : Ω) (S : Set Ω) : Prop :=
  ∃ φ ∈ B, Invariant r φ ∧ φ z = 1 ∧ ∀ z' ∈ S, φ z' = 0

variable [SemilatticeSup I]

structure CountData (v : W → AbsoluteValue K ℝ) (infinite : Set W) (r : I → Setoid Ω)
    (L : (Ω → K) →ₗ[K] K) where
  U : Set Ω
  away : Set W
  ball : W → ℝ → Set (Ω → K)
  base : Setoid Ω
  equivalent : Setoid Ω
  h : W → ℝ
  integrable : Integrable h
  formula : HasProductFormula v infinite
  tower : IsCompleteTower r
  atomic : ∀ i, IsAtomic L (r i)
  le_equivalent : ∀ i, r i ≤ equivalent
  mem : ∀ i z, mass L (r i) z ≠ 0 → z ∈ U
  one_mem : ∀ w, 1 ∈ ball w (h w)
  bound : ∀ᵐ w, ∀ c, ∀ φ ∈ ball w c, ∀ ψ ∈ ball w (h w), ∀ χ ∈ ball w (h w),
    v w (L (φ * ψ * χ)) ≤ Real.exp (c + 3 * h w)
  finite : ∀ z ∈ U, ∃ T : Finset Ω, ∀ z' ∈ U, equivalent z z' → ∃ x ∈ T, base z' x
  interpolate : ∀ i (S : Finset Ω), ↑S ⊆ U → (∀ z ∈ S, ∀ z' ∈ S, r i z z' → z = z') →
    ∀ᵐ w, w ∈ infinite → ∀ a : Ω → K, ∑ z ∈ S, v w (a z) ^ 2 ≤ 1 →
      ∃ φ ∈ ball w (h w), Invariant (r i) φ ∧ ∀ z ∈ S, φ z = a z
  isolate : ∀ i, ∀ z ∈ U, ∀ S : Finset Ω, ↑S ⊆ U → ∀ w ∉ infinite, w ∉ away →
    Isolates (ball w (h w)) (r i) z {z' | z' ∈ S ∧ ¬ r i z z'}
  isolate_fibre : ∀ i, ∀ z ∈ U, ∀ S : Finset Ω, ∀ w ∈ away,
    Isolates (ball w (h w)) (r i) z {z' | z' ∈ S ∧ base z z' ∧ ¬ r i z z'}
  isolate_class : ∀ x ∈ U, ∃ h' : W → ℝ, Integrable h' ∧ ∀ i, ∀ z ∈ U, equivalent x z → base x z →
    ∀ w, Isolates (ball w (h' w)) (r i) z {z' | z' ∈ U ∧ equivalent z z' ∧ ¬ base z z'}
  isolate_inequivalent : ∀ i, ∀ z ∈ U, ∀ S : Finset Ω, ↑S ⊆ U → ∀ᵐ w, w ∈ away →
    Isolates (ball w (h w)) (r i) z {z' | z' ∈ S ∧ ¬ equivalent z z'}
  isolate_above : ∀ i, ∀ z ∈ U, ∀ S : Finset Ω, ↑S ⊆ U → ∃ J : Set I, J.Countable ∧ ∀ᵐ w, w ∈ away →
    ∃ j ∈ J, Isolates (ball w (h w)) (r j) z {z' | z' ∈ S ∧ ¬ r i z z'}

namespace CountData
variable [CharZero K] {r : I → Setoid Ω} {L : (Ω → K) →ₗ[K] K} (D : CountData v infinite r L)

omit [CharZero K] in
theorem subset {i : I} {S : Finset Ω} (hS : AreAtoms L (r i) S) : ↑S ⊆ D.U :=
  fun z hz => D.mem i z (hS.mass_ne z hz)

theorem card_le {h' : W → ℝ} (hh : Integrable h') : ∃ N : ℕ, ∀ i S, AreAtoms L (r i) S →
    (∀ z ∈ S, ∀ᵐ w, w ∈ D.away → v w (mass L (r i) z) ≤ Real.exp (h' w)) → S.card ≤ N := by
  classical
  let k : W → ℝ := fun w => max (h' w) (D.h w + 3 * D.h w)
  have hk : Integrable k := hh.sup (D.integrable.add (D.integrable.const_mul 3))
  have hb : ∀ᵐ w, ∀ φ ∈ D.ball w (D.h w), v w (L φ) ≤ Real.exp (k w) :=
    D.bound.mono fun w hw φ hφ => by
      simpa using (hw _ φ hφ 1 (D.one_mem w) 1 (D.one_mem w)).trans
        (Real.exp_le_exp.2 (le_max_right (h' w) _))
  refine ⟨⌊Real.exp (2 * (∫ w, k w) + 3)⌋₊, fun i S hS haway => Nat.le_floor ?_⟩
  obtain ⟨T, hT⟩ := (D.atomic i).exists_support
  refine D.formula.card_le hk hS.mass_ne (fun z hz => ?_) ?_
  · filter_upwards [hb, haway z hz] with w h1 h2 hw
    by_cases ha : w ∈ D.away
    · exact (h2 ha).trans (Real.exp_le_exp.2 (le_max_left _ _))
    obtain ⟨φ, hφ, hi, h3, h4⟩ := D.isolate i z (D.subset hS hz) T (D.subset hT.toAreAtoms) w hw ha
    exact hT.eq_mass hi h3 (fun a ha hr => h4 a ⟨ha, hr⟩) ▸ h1 φ hφ
  · filter_upwards [hb, D.interpolate i T (D.subset hT.toAreAtoms) hT.eq_of_rel] with w h1 h2 hw
    refine le_trans ?_ (sum_sq_le_of_forall (D.formula.map_rat w hw) hT.mass_ne fun a ha => ?_)
    · choose! e he hr using fun z hz => hT.exists_rel le_rfl (hS.mass_ne z hz)
      exact Finset.sum_le_sum_of_injOn e
        (fun a ha b hb h => hS.eq_of_rel a ha b hb ((r i).trans (hr a ha) (h ▸ (r i).symm (hr b hb))))
        (Finset.image_subset_iff.2 he) (fun z hz => by rw [mass_congr L (hr z hz)])
        fun _ _ _ => sq_nonneg _
    · obtain ⟨φ, hφ, hi, h3⟩ := h2 hw a ha
      rw [← Finset.sum_congr rfl fun z hz => congrArg (mass L (r i) z * ·) (h3 z hz), ← hT.eq_sum φ hi]
      exact h1 φ hφ

theorem card_le_of_base (x y : Ω) : ∃ N : ℕ, ∀ i S, AreAtoms L (r i) S →
    (∀ z ∈ S, D.equivalent x z ∧ D.base z y) → S.card ≤ N := by
  by_cases hx : ∃ a ∈ D.U, D.equivalent x a ∧ D.base a y
  swap
  · exact ⟨0, fun i S hS h => by
      simpa [Finset.eq_empty_iff_forall_notMem] using fun z hz => hx ⟨z, D.subset hS hz, h z hz⟩⟩
  obtain ⟨a, ha, hxa, hay⟩ := hx
  obtain ⟨h', hh, hG⟩ := D.isolate_class a ha
  obtain ⟨N, hN⟩ := D.card_le (hh.add (D.integrable.const_mul 3))
  refine ⟨N, fun i S hS h => hN i S hS fun z hz => ?_⟩
  obtain ⟨T, hT⟩ := (D.atomic i).exists_support
  have hzU := D.subset hS hz
  filter_upwards [D.bound, D.isolate_inequivalent i z hzU T (D.subset hT.toAreAtoms)] with w h1 h2 hw
  obtain ⟨φ, hφ, iφ, φ1, φ0⟩ := hG i z hzU (D.equivalent.trans (D.equivalent.symm hxa) (h z hz).1)
    (D.base.trans hay (D.base.symm (h z hz).2)) w
  obtain ⟨ψ, hψ, iψ, ψ1, ψ0⟩ := D.isolate_fibre i z hzU T w hw
  obtain ⟨χ, hχ, iχ, χ1, χ0⟩ := h2 hw
  rw [← hT.eq_mass ((iφ.mul iψ).mul iχ) (by simp [φ1, ψ1, χ1]) fun b hb hr => ?_]
  · exact h1 _ φ hφ ψ hψ χ hχ
  by_cases h3 : D.base z b
  · simp [ψ0 b ⟨hb, h3, hr⟩]
  by_cases h4 : D.equivalent z b
  · simp [φ0 b ⟨D.subset hT.toAreAtoms hb, h4, h3⟩]
  · simp [χ0 b ⟨hb, h4⟩]

def part (x : Ω) : (Ω → K) →ₗ[K] K := withDensity L (classIndicator D.equivalent x)

omit [CharZero K] in
theorem mass_part (x : Ω) (i : I) (z : Ω) :
    mass (D.part x) (r i) z = classIndicator D.equivalent x z * mass L (r i) z :=
  mass_withDensity ((invariant_classIndicator _ x).mono (D.le_equivalent i)) z

omit [CharZero K] in
theorem areAtoms_of_part {x : Ω} {i : I} {S : Finset Ω} (hS : AreAtoms (D.part x) (r i) S) :
    AreAtoms L (r i) S ∧ ∀ z ∈ S, D.equivalent x z :=
  ⟨⟨hS.eq_of_rel, fun z hz => right_ne_zero_of_mul (D.mass_part x i z ▸ hS.mass_ne z hz)⟩, fun z hz =>
    by_contra fun h => hS.mass_ne z hz (by rw [D.mass_part, classIndicator_of_not_rel h, zero_mul])⟩

variable [Nonempty I]

theorem exists_support_part {x : Ω} (hx : x ∈ D.U) :
    ∃ S, ∀ᶠ i in atTop, IsSupport (D.part x) (r i) S := by
  classical
  refine D.tower.exists_support
    (fun i => (D.atomic i).withDensity ((invariant_classIndicator _ x).mono (D.le_equivalent i))) ?_
  obtain ⟨T, hT⟩ := D.finite x hx
  choose N hN using D.card_le_of_base x
  refine ⟨∑ y ∈ T, N y, fun i S hS => ?_⟩
  obtain ⟨hS, he⟩ := D.areAtoms_of_part hS
  calc S.card ≤ (T.biUnion fun y => S.filter (D.base · y)).card := Finset.card_le_card fun z hz => by
        simpa [hz] using hT z (D.subset hS hz) (he z hz)
    _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => hN y i _
      ⟨fun a ha b hb => hS.eq_of_rel a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1,
        fun a ha => hS.mass_ne a (Finset.mem_filter.1 ha).1⟩
      fun a ha => (Finset.mem_filter.1 ha).imp_left (he a))

theorem exists_above {i : I} {x : Ω} (hx : mass L (r i) x ≠ 0) : ∃ z, r i x z ∧ ∀ᶠ j in atTop,
    mass L (r j) z ≠ 0 ∧ ∀ᵐ w, w ∈ D.away → v w (mass L (r j) z) ≤ Real.exp (D.h w + 3 * D.h w) := by
  obtain ⟨S, hS⟩ := D.exists_support_part (D.mem i x hx)
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ S, r i x z := by
    obtain ⟨j, hj, hij⟩ := (hS.and (eventually_ge_atTop i)).exists
    exact hj.exists_rel (D.tower.antitone hij)
      (by rwa [D.mass_part, classIndicator_of_rel (D.equivalent.refl x), one_mul])
  refine ⟨z, hxz, (eventually_forall_ge_atTop.2 hS).mono fun j hj => ?_⟩
  obtain ⟨hA, he⟩ := D.areAtoms_of_part (hj j le_rfl).toAreAtoms
  have hzU := D.subset hA hz
  refine ⟨hA.mass_ne z hz, ?_⟩
  obtain ⟨J, hJ, hφ⟩ := D.isolate_above j z hzU S (D.subset hA)
  choose T hT using fun k => (D.atomic (j ⊔ k)).exists_support
  filter_upwards [D.bound, hφ, (ae_ball_iff hJ).2 fun k _ =>
    D.isolate_inequivalent (j ⊔ k) z hzU (T k) (D.subset (hT k).toAreAtoms)] with w h1 h2 h3 hw
  obtain ⟨k, hk, φ, hφ, iφ, φ1, φ0⟩ := h2 hw
  obtain ⟨ψ, hψ, iψ, ψ1, ψ0⟩ := h3 k hk hw
  have hi := (iφ.mono (D.tower.antitone le_sup_right)).mul iψ
  have h4 : L (φ * ψ) = D.part x (φ * ψ) :=
    (hT k).congr hi (((invariant_classIndicator _ x).mono (D.le_equivalent _)).mul hi) fun a ha => by
      by_cases h : D.equivalent x a
      · simp [classIndicator_of_rel h]
      · simp [ψ0 a ⟨ha, fun h' => h (D.equivalent.trans (he z hz) h')⟩]
  have h5 : D.part x (φ * ψ) = mass (D.part x) (r j) z :=
    (hj (j ⊔ k) le_sup_left).congr hi
      ((invariant_classIndicator _ z).mono (D.tower.antitone le_sup_left)) fun a ha => by
      by_cases h : r j z a
      · rw [classIndicator_of_rel h, ← hA.eq_of_rel z hz a ha h]; simp [φ1, ψ1]
      · simp [classIndicator_of_not_rel h, φ0 a ⟨ha, h⟩]
  rw [D.mass_part, classIndicator_of_rel (he z hz), one_mul] at h5
  simpa [h4, h5] using h1 _ φ hφ ψ hψ 1 (D.one_mem w)

include D in
theorem exists_support : ∃ S, ∀ᶠ i in atTop, IsSupport L (r i) S := by
  classical
  obtain ⟨N, hN⟩ := D.card_le (D.integrable.add (D.integrable.const_mul 3))
  refine D.tower.exists_support D.atomic ⟨N, fun i S hS => ?_⟩
  choose! e hr he using fun x hx => D.exists_above (hS.mass_ne x hx)
  obtain ⟨j, hj, hij⟩ := (((eventually_all_finset S).2 he).and (eventually_ge_atTop i)).exists
  have hsep {a b} (ha : a ∈ S) (hb : b ∈ S) (h : r i (e a) (e b)) : a = b :=
    hS.eq_of_rel a ha b hb ((r i).trans (hr a ha) ((r i).trans h ((r i).symm (hr b hb))))
  rw [← Finset.card_image_of_injOn (f := e) fun a ha b hb h => hsep ha hb (h ▸ (r i).refl _)]
  refine hN j _ ⟨?_, ?_⟩ ?_ <;> simp only [Finset.forall_mem_image]
  · exact fun a ha b hb h => by rw [hsep ha hb (D.tower.antitone hij h)]
  · exact fun a ha => (hj a ha).1
  · exact fun a ha => (hj a ha).2

end CountData
end MainClauses.AnabelianReciprocity.Forms.Transfer
