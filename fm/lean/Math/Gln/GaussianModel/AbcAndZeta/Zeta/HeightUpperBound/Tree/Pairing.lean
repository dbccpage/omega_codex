import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.TruncatedDigitProfiles
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Defs
later_mathlib

open Function Set MeasureTheory Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone
open ModP.DigitProfile
open Fintype (card)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι : Type} [Fintype ι]
  [DecidableEq ι] {t l q : ℕ} [NeZero q] {S : HeightBoundParameters L} {P : ℕ → Probe S}
  {γ : ModP.Profile} {a : DigitProfile} {ϱ : ℝ≥0} {b c : ι → DigitProfile}
  {g : (ι → 𝓞 L) ≃ₗ[𝓞 L] ι → 𝓞 L} {y : CenteredFamily X (ι → ZMod q)}

theorem indicator_onLowDigits {d : ℕ} {γ : ModP.Profile} {A hA} :
    (onLowDigits d γ).indicator A hA = onLowDigits d (γ.indicator A hA) := by
  ext j μ : 2
  by_cases j < d <;> simp [*]

omit [DecidableEq ι] in
theorem HasIsometricDigits.profileInner_le_of_pieces {Δ α : Type} [Fintype Δ] [Nonempty Δ]
    [MeasurableSpace α] [MeasurableSingletonClass α] {γ φ} (chart : HasIsometricDigits X γ φ)
    {a b c : ι → DigitProfile} {ϱ : ℝ≥0} (le : ∀ k, a k ≤ ϱ • γ) {label : ℝ → α}
    (measurable : Measurable label)
    (finite : (label '' support (γ 0)).Finite) {z : CenteredFamily X Δ}
    (piece : ∀ μ₀, γ 0 μ₀ ≠ 0 → ∀ A hA,
      (∀ μ ∈ A, label μ = label μ₀) → letI a' (k) := (a k).indicator A hA
      profileInner a' b ≤ ⟪z, digitFamily X a' φ⟫ + profileInner a' c) :
    profileInner a b ≤ ⟪z, digitFamily X a φ⟫ + profileInner a c := by
  let p (i k) := (a k).indicator (label ⁻¹' {i}) (measurable (.singleton i))
  have sum_eq : a = ∑ i ∈ finite.toFinset, p i := by
    ext k j μ : 3
    have zero (off : γ 0 μ = 0) : a k j μ = 0 := by
      simpa [off] using (le k j μ).trans (mul_le_mul_right (γ.antitone j.zero_le μ) ϱ)
    rw [Finset.sum_apply, DigitProfile.sum_apply, Finset.sum_eq_single (label μ)] <;>
      simp +contextual [p, eq_comm (a := label μ)]
    exact fun off => zero (by_contra (off μ · rfl))
  have compact (i k) : (p i k).IsCompactlySupported :=
    (chart.isCompactlySupported le k).of_le fun _ => indicator_le_self _ _
  rw [sum_eq] at le ⊢
  grw [chart.digitFamily_sum le, ← sum_inner_le_inner_coneSum, profileInner_sum_left compact,
    profileInner_sum_left compact, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨μ₀, mem, rfl⟩ := finite.mem_toFinset.1 hi
  exact piece μ₀ mem _ _ fun _ => id

theorem isCompactlySupported_onLowDigits (le : γ ≤ ϱ • S.fullWindow 0) (d : ℕ) :
    (onLowDigits d γ).IsCompactlySupported :=
  ⟨d, _, S.fullWindowLowerEnd_pos, S.upperEnd, fun j μ ne => by
  obtain ⟨lt, ne⟩ : j < d ∧ γ μ ≠ 0 := by simpa [DFunLike.ite_apply] using ne
  exact ⟨lt, by_contra fun off =>
    ne (by simpa [(S.fullWindow_apply μ).trans (if_neg off)] using le μ)⟩⟩

theorem shiftedPairing_le_shiftedPairing_refl (le : a ≤ ϱ • S.fullWindow) (c_le : ∀ k, c k ≤ a) :
    S.shiftedPairing g c y ≤ S.shiftedPairing (.refl ..) (fun _ => a) y := by
  let W := S.cubePoint ι 4 ∘ Prod.fst + (piIntCastHom ι L ∘ leastResidue (q := q)) ∘ Prod.snd
  calc _ = ⟪.prod 1 y, digitFamily X c (g ∘ W)⟫ := by simp only [W, map_comp_add]; rfl
    _ ≤ ⟪.prod 1 y, digitFamily X (fun _ => a) (g ∘ W)⟫ :=
        (((S.hasIsometricDigits_cubePoint ι X).add _).linearEquiv_comp g).inner_digitFamily_mono
          (fun _ => le) c_le _
    _ = _ := congrArg _ (digitFamily_const_comp ..)

theorem shiftedPairing_nonneg (le : a ≤ ϱ • S.fullWindow) :
    0 ≤ S.shiftedPairing (.refl ..) (fun _ => a) y :=
  (((S.hasIsometricDigits_cubePoint ι X).add _).inner_digitFamily_nonneg (fun _ => le) _).trans_eq
    (inner_comm ..)

theorem Probe.gain_add_le_shiftedPairing (P : Probe S) (le : γ ≤ ϱ • S.fullWindow 0) (ht : t < S.n)
    {m : ℕ} (same : ∀ μ, γ μ ≠ 0 → P.index μ = m) (q' : ℕ) [NeZero q'] :
    card ι * P.gain γ + 2 * S.shiftedPairing (.refl ..) (fun _ => onLowDigits t γ) y ≤
      S.shiftedPairing (q := q') (.refl ..) (fun _ => onLowDigits (t + 1) γ)
        (clipped (P.cubeStep y) leastResidue leastResidue) := by
  let a (d) := onLowDigits d γ
  let ψ := onAllDigits P.density
  have a_eq (d j μ) : a d j μ = if j < d then γ μ else 0 := DFunLike.ite_apply ..
  have stable : MeasurableSet {μ | P.density μ = 0} := by measurability
  obtain ⟨b, b_eq⟩ : ∃ b : DigitProfile,
      ∀ j μ, b j μ = if P.density μ = 0 then a t j μ else a (t + 1) j μ :=
    ⟨(a t).indicator _ stable + (a (t + 1)).indicator _ stable.compl,
      fun j μ => by split_ifs <;> simp [*]⟩
  have b_le : b ≤ a (t + 1) := le_def.2 fun j μ => by grind [zero_le]
  have interlaced : Interlaced b (a t) :=
    ⟨le_def.2 fun j μ => by grind [zero_le], le_def.2 fun j μ => by grind [drop_apply, zero_le]⟩
  have unstable (j μ) (ne : b j μ ≠ a t j μ) : P.IsDestabilizing m 0 μ (ψ j μ) := by
    rw [← same μ (by grind)]
    exact P.isDestabilizing_of_density_ne_zero (by grind)
  have digits (d) : logInner (a d) ψ = d * P.gain γ := by
    simp [a, ψ, gain, logInner_onLowDigits (isCompactlySupported_onLowDigits le _), mul_assoc,
      mul_div_assoc, integral_const_mul]
  have all : logInner b ψ = logInner (a (t + 1)) ψ := by
    unfold logInner
    congr with ⟨j, μ⟩
    by_cases P.density μ = 0 <;> simp [ψ, *]
  have top := S.box_le_smul_fullWindow ht le
  calc _ ≤ S.shiftedPairing (q := q') (S.stepCoords (.refl ..)) (Sum.elim (fun _ => b) fun _ => a t)
        (clipped (P.cubeStep y) leastResidue leastResidue) := by
        simpa [profileInner, all, digits, add_mul, mul_add] using
          P.le_shiftedPairing_cubeStep (ρ := fun _ => ψ) zero_le (fun _ : ι => b_le.trans top)
            (fun _ => interlaced) (fun _ => unstable) (.refl ..) y q'
    _ ≤ _ := shiftedPairing_le_shiftedPairing_refl top
        (Sum.rec (fun _ => b_le) fun _ => interlaced.le.trans b_le)

theorem profileInner_halfSumDensity_le (le : γ ≤ ϱ • S.fullWindow 0) (ht : t ≤ S.n) :
    letI a (_ : Leaf ι t) := onLowDigits t γ
    profileInner a (fun _ => onLowDigits 1 (halfSumDensity P t)) ≤
      S.shiftedPairing (.refl ..) a (tree X ι P t l) := by
  induction t generalizing l γ with
  | zero =>
    simpa [halfSumDensity, profileInner,
      logInner] using shiftedPairing_nonneg (S.box_le_smul_fullWindow ht le)
  | succ t ih =>
    have on_piece {γ' : ModP.Profile} (γ'_le : γ' ≤ ϱ • S.fullWindow 0) {m : ℕ}
        (same : ∀ μ, γ' μ ≠ 0 → (P t).index μ = m) :
        letI a (_ : Leaf ι (t + 1)) := onLowDigits (t + 1) γ'
        profileInner a (fun _ => onLowDigits 1 (halfSumDensity P (t + 1))) ≤
          S.shiftedPairing (.refl ..) a (tree X ι P (t + 1) l) := by
      let a (_ : Leaf ι t) := onLowDigits t γ'
      have per_leaf (s) : logInner (onLowDigits s γ') (onLowDigits 1 (halfSumDensity P s)) =
          (∑ s ∈ .range s, (P s).gain γ') / 2 := by
        cases s <;> simp [logInner_halfSumDensity _ _ (isCompactlySupported_onLowDigits γ'_le _)]
      calc _ = card (Leaf ι t) * (P t).gain γ' +
              2 * profileInner a fun _ => onLowDigits 1 (halfSumDensity P t) := by
            simp [a, profileInner, per_leaf, Leaf.card_eq, Finset.sum_range_succ]
            ring
        _ ≤ card (Leaf ι t) * (P t).gain γ' +
              2 * S.shiftedPairing (.refl ..) a (tree X ι P t (l + 1)) := by
            grw [ih γ'_le (by omega)]
        _ ≤ _ := (P t).gain_add_le_shiftedPairing γ'_le ht same _
    have finite : ((P t).index '' support (S.fullWindow 0)).Finite := by
      refine (finite_Iic ((P t).index S.fullWindowLowerEnd)).subset
        (forall_mem_image.2 fun μ ne => ?_)
      obtain ⟨-, bottom_lt, -⟩ := isSupportedIn_window _ _ _ ne
      have bottom_pos := S.fullWindowLowerEnd_pos
      exact Nat.floor_le_floor (by grw [bottom_lt])
    have inner_zero (a : Leaf ι (t + 1) → DigitProfile) : profileInner a 0 = 0 := by
      simp [profileInner, logInner]
    let a (γ') (_ : Leaf ι (t + 1)) := onLowDigits (t + 1) γ'
    let H (_ : Leaf ι (t + 1)) := onLowDigits 1 (halfSumDensity P (t + 1))
    let pairing (γ') := S.shiftedPairing (.refl ..) (a γ') (tree X ι P (t + 1) l)
    have piece (μ₀ A hA) (constant : ∀ μ ∈ A, (P t).index μ = (P t).index μ₀) :
        profileInner (a (γ.indicator A hA)) H ≤ pairing (γ.indicator A hA) :=
      on_piece ((indicator_le_self _ _).trans le)
        fun μ ne => constant μ (mem_of_indicator_ne_zero ne)
    have whole : profileInner (a γ) H ≤ pairing γ + profileInner (a γ) 0 :=
      ((S.hasIsometricDigits_cubePoint _ X).add _).profileInner_le_of_pieces
        (fun _ => S.box_le_smul_fullWindow ht le) (by fun_prop) finite fun μ₀ _ A hA constant => by
          rw [inner_zero, add_zero, indicator_onLowDigits]
          exact piece μ₀ A hA constant
    rwa [inner_zero, add_zero] at whole

theorem interlaced_take {h h' : ℝ} (le : h' ≤ h) (near : h ≤ h' + 1) :
    Interlaced (a.take ⌈h⌉₊) (a.take ⌈h'⌉₊) := by
  constructor <;> refine le_def.2 fun j μ => ?_ <;> simp only [drop_apply, take_apply, Nat.lt_ceil]
  · grind [zero_le]
  · grind [zero_le, a.antitone j.le_succ μ]

theorem logMass_take_le (compact : a.IsCompactlySupported) {K : ℝ} (one_le : 1 ≤ K) (h h' : ℝ) :
    letI ℓ := logMass (a.take 1)
    logMass (a.take ⌈h⌉₊) ≤ logMass (a.take ⌈h'⌉₊) + (ℓ / K * (h - h') ^ 2 + 2 * K * ℓ) := by
  obtain ⟨n, lo, pos, hi, inside⟩ := compact
  have := Fact.mk (Real.mulHaar_Ioc_lt_top pos hi)
  let m (j) := ∫ μ in Ioc lo hi, (a j μ : ℝ) ∂ Real.mulHaar
  have m_nonneg (j) : 0 ≤ m j := by positivity
  have m_le (j) : m j ≤ m 0 := integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (by simpa using (a 0).integrable_mul _ 1) (.of_forall (a.antitone j.zero_le))
  have sum_eq (i) : logMass (a.take i) = ∑ j ∈ .range i, m j := by
    have inside : (a.take i).IsSupportedIn i lo hi := by grind [IsSupportedIn, take_apply]
    simpa +contextual [logInner, logMass, take_apply, Finset.sum_congr rfl]
      using inside.logInner_eq_sum pos 1
  let d := ⌈|h - h'|⌉₊
  have digits : ⌈h⌉₊ ≤ ⌈h'⌉₊ + d := (Nat.ceil_mono (by grind)).trans (Nat.ceil_add_le ..)
  have d_le : d ≤ (h - h') ^ 2 / K + 2 * K := by
    have : |h - h'| ≤ (h - h') ^ 2 / K + K := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith), ← sq_abs]
      nlinarith [sq_nonneg (|h - h'| - K), abs_nonneg (h - h')]
    linarith [Nat.ceil_lt_add_one (abs_nonneg (h - h'))]
  calc logMass (a.take ⌈h⌉₊)
    _ ≤ ∑ j ∈ .range ⌈h'⌉₊, m j + ∑ j ∈ .range d, m (⌈h'⌉₊ + j) := by
        grw [sum_eq, ← Finset.sum_range_add, digits]
    _ ≤ ∑ j ∈ .range ⌈h'⌉₊, m j + m 0 * d := by
        grw [Finset.sum_le_sum (s := .range d) fun j _ => m_le _]
        simp [mul_comm]
    _ ≤ _ := by
        rw [sum_eq, sum_eq, Finset.sum_range_one]
        linear_combination m 0 * d_le

variable (S g b y) in
abbrev HeightBoundParameters.missedMass : ℝ := profileMass b - S.shiftedPairing g b y

theorem Probe.missedMass_cubeStep_le (P : Probe S) {τ : Fin 4 → ℝ≥0} {ρ : ℝ≥0}
    (hτ : τ ≤ share) (sum_eq : ∑ v, τ v + ρ = 1) (le : ∀ k, b k ≤ ϱ • S.fullWindow)
    (interlaced : ∀ k, Interlaced (b k) (c k))
    (cause : ∀ k j μ, b k j μ ≠ c k j μ → P.IsDestabilizing 0 τ μ ρ) (q' : ℕ) [NeZero q'] :
    S.missedMass (q := q') (Sum.elim b c) (S.stepCoords g)
        (clipped (P.cubeStep y) leastResidue leastResidue) ≤
      (1 - ρ) * S.missedMass b g y + (1 + ρ) * S.missedMass c g y := by
  have seen := P.le_shiftedPairing_cubeStep (ρ := ρ • 1) hτ le interlaced
    (by simpa using cause) g y q'
  have traded : ((∑ v, τ v :) : ℝ) = 1 - ρ := eq_sub_of_add_eq (mod_cast sum_eq)
  have halves : profileMass (Sum.elim b c) = profileMass b + profileMass c := Fintype.sum_sum_type _
  simp only [profileInner_smul_right, profileInner_one_right, traded] at seen
  linarith only [seen, halves]

section Walk

variable {J : Set ℝ} {ρ : ℕ → ℝ≥0} (le : a ≤ ϱ • S.fullWindow)
  (inside : ∀ {j μ}, a j μ ≠ 0 → μ ∈ J)
  (cause : ∀ s, ∃ τ ≤ share, ∑ v, τ v + ρ s = 1 ∧
    ∀ μ ∈ J, ρ s ≠ 0 → (P s).IsDestabilizing 0 τ μ (ρ s))
include le inside cause

theorem exists_missedMass_take_le {A B : ℝ} (nonneg : 0 ≤ A)
    (bound : ∀ h : ℝ, logMass (a.take ⌈h⌉₊) ≤ A * h ^ 2 + B) :
    ∃ g, ∃ u : Leaf ι t → ℝ, ∑ k, u k ^ 2 ≤ t * card (Leaf ι t) ∧ ∀ h,
      S.missedMass (fun k => a.take ⌈h + u k⌉₊) g (tree X ι P t l) ≤
        card (Leaf ι t) * (A * ((h - ∑ s ∈ .range t, (ρ s : ℝ) / 2) ^ 2 + t) + B) := by
  induction t generalizing l with
  | zero =>
    refine ⟨.refl .., 0, by simp, fun h => ?_⟩
    have missed := calc S.missedMass (fun _ => a.take ⌈h⌉₊) (.refl ..) (tree X ι P 0 l)
      _ ≤ profileMass fun _ : Leaf ι 0 => a.take ⌈h⌉₊ :=
          sub_le_self _ (shiftedPairing_nonneg ((a.take_le _).trans le))
      _ ≤ ∑ _k : Leaf ι 0, (A * h ^ 2 + B) := Finset.sum_le_sum fun _ _ => bound h
    simpa [mul_add] using missed
  | succ t ih =>
    obtain ⟨g, u, variance, missed⟩ := ih (l := l + 1)
    obtain ⟨τ, hτ, sum_eq, unstable⟩ := cause t
    obtain ⟨v, v_mem, drift, stable⟩ :
        ∃ v ∈ Icc (0 : ℝ) (1 / 2), ρ t * v = ρ t / 2 ∧ (ρ t = 0 → v = 0) :=
      ⟨if ρ t = 0 then 0 else 1 / 2, by split_ifs <;> simp [*, div_eq_mul_inv]⟩
    have v_sq : v ^ 2 ≤ 1 := by nlinarith [v_mem.1, v_mem.2]
    let m : ℝ := card (Leaf ι t)
    have doubles : card (Leaf ι (t + 1)) = 2 * m := by simp [m, Leaf.card_eq, field, pow_succ]
    refine ⟨S.stepCoords g, Sum.elim (v + u ·) (-v + u ·), ?variance, fun h => ?missed⟩
    case variance =>
      calc _ = ∑ k, (v + u k) ^ 2 + ∑ k, (-v + u k) ^ 2 := Fintype.sum_sum_type _
        _ = 2 * (v ^ 2 * m + ∑ k, u k ^ 2) := by
            simp [add_sq, Finset.sum_add_distrib, m]
            ring
        _ ≤ 2 * (1 * m + t * m) := by grw [variance, v_sq]
        _ = _ := by
            push_cast [doubles]
            ring
    case missed =>
      let b (h) (k) := a.take ⌈h + u k⌉₊
      let M (h) := S.missedMass (b h) g (tree X ι P t (l + 1))
      let w := h - ∑ s ∈ .range t, (ρ s : ℝ) / 2
      have ρ_le : (ρ t : ℝ) ≤ 1 := mod_cast le_add_self.trans sum_eq.le
      have step := (P t).missedMass_cubeStep_le (b := b (h + v)) (c := b (h + -v)) (g := g)
        (y := tree X ι P t (l + 1)) hτ sum_eq (fun _ => (a.take_le _).trans le)
        (fun _ => interlaced_take (by linarith [v_mem.1]) (by linarith [v_mem.2]))
        (fun k j μ ne => unstable μ (inside (j := j) fun zero => ne (by simp [b, take_apply, zero]))
          fun zero => ne (by simp [stable zero])) (S.side l)
      have halves : (fun k => a.take ⌈h + Sum.elim (v + u ·) (-v + u ·) k⌉₊) =
          Sum.elim (b (h + v)) (b (h + -v)) := by
        ext1 (k | k) <;> simp [b, add_assoc]
      let Q (w : ℝ) := A * (w ^ 2 + t) + B
      calc _ ≤ (1 - ρ t) * M (h + v) + (1 + ρ t) * M (h + -v) := by rwa [← halves] at step
        _ ≤ (1 - ρ t) * (m * Q (w + v)) + (1 + ρ t) * (m * Q (w - v)) := by
            gcongr
            all_goals exact (missed _).trans_eq (by ring)
        _ = 2 * m * (Q (w - ρ t * v) + A * (v ^ 2 - (ρ t * v) ^ 2)) := by ring
        _ ≤ 2 * m * (Q (w - ρ t / 2) + A * 1) := by
            grw [sub_le_self _ (sq_nonneg (ρ t * v : ℝ)), v_sq, drift]
        _ = _ := by
            push_cast [doubles, Finset.sum_range_succ, Q, w]
            ring

theorem missedMass_tree_le {K : ℝ} (one_le : 1 ≤ K) (few : t ≤ K ^ 2)
    (low : ∀ j μ, a j μ ≠ 0 → j < ∑ s ∈ .range t, (ρ s : ℝ) / 2 + 3) :
    S.missedMass (fun _ => a) (.refl ..) (tree X ι P t l) ≤
      15 * K * (card (Leaf ι t) * logMass (a.take 1)) := by
  set h := ∑ s ∈ .range t, (ρ s : ℝ) / 2 + 3
  set ℓ := logMass (a.take 1)
  let m : ℝ := card (Leaf ι t)
  have ℓ_nonneg : 0 ≤ ℓ := integral_nonneg fun _ => by positivity
  have compact : a.IsCompactlySupported :=
    ((isCompactlySupported_window _ S.fullWindowLowerEnd_pos _).smul ϱ).of_le le
  have moved := logMass_take_le compact one_le
  have none : logMass (a.take 0) = 0 := by simp [logMass, take_apply]
  obtain ⟨g, u, variance, missed⟩ := exists_missedMass_take_le (X := X) (ι := ι) (t := t) (l := l)
    le inside cause (A := ℓ / K) (B := 2 * K * ℓ) (by positivity)
    fun h => by simpa [none] using moved h 0
  let b (k) := a.take ⌈h + u k⌉₊
  have all : a.take ⌈h⌉₊ = a := by
    ext j μ : 2
    grind [take_apply, Nat.lt_ceil]
  have taken := calc profileMass (fun _ : Leaf ι t => a)
    _ ≤ ∑ k, (logMass (b k) + (ℓ / K * u k ^ 2 + 2 * K * ℓ)) :=
        Finset.sum_le_sum fun k _ => by simpa [all] using moved h (h + u k)
    _ = profileMass b + (ℓ / K * ∑ k, u k ^ 2 + m * (2 * K * ℓ)) := by
        simp [profileMass, m, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ profileMass b + (ℓ / K * (t * m) + m * (2 * K * ℓ)) := by grw [variance]
  have raised : S.shiftedPairing g b (tree X ι P t l) ≤
      S.shiftedPairing (.refl ..) (fun _ => a) (tree X ι P t l) :=
    shiftedPairing_le_shiftedPairing_refl le fun _ => a.take_le _
  calc _ ≤ m * ℓ * ((2 * t + 9) / K + 4 * K) := by
        linear_combination taken + raised + missed h
    _ ≤ m * ℓ * (11 * K + 4 * K) := by
        gcongr
        exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
    _ = _ := by ring

end Walk

variable (P) in
theorem exists_trades (lo : ℝ) : letI J := Icc lo (lo + S.leastWeight / S.n)
    ∃ ρ : ℕ → ℝ≥0, (∀ s, ∃ τ ≤ share, ∑ v, τ v + ρ s = 1 ∧
        ∀ μ ∈ J, ρ s ≠ 0 → (P s).IsDestabilizing 0 τ μ (ρ s)) ∧
      ∀ μ ∈ J, (∀ s, 2 * (P s).r ≤ 5 * μ) →
        halfSumDensity P S.n μ ≤ ∑ s ∈ .range S.n, (ρ s : ℝ) / 2 + 2 := by
  let η := S.leastWeight / S.n
  choose τ hτ ρ sum_eq on_interval using fun s => (P s).exists_trade lo (lo + η)
  refine ⟨ρ, fun s => ⟨τ s, hτ s, sum_eq s, fun μ mem => (on_interval s μ mem).1⟩,
    fun μ mem r_le => ?_⟩
  have r_pos := S.leastWeight_pos
  have near (s) := calc ((P s).density μ : ℝ)
    _ ≤ ρ s + 4 * (η / (P s).r) := by simpa using (on_interval s μ mem).2 (r_le s)
    _ ≤ ρ s + 4 * (η / S.leastWeight) := by grw [← (P s).le_r]
    _ = ρ s + 4 / S.n := by simp [η, field]
  calc (halfSumDensity P S.n μ : ℝ)
    _ ≤ ∑ s ∈ .range S.n, (ρ s + 4 / S.n : ℝ) / 2 := by
        push_cast [halfSumDensity_apply, Finset.sum_div]
        grw [near]
    _ = _ := by
        simp [add_div, Finset.sum_add_distrib]
        field [S.n_pos.ne']

theorem logMass_take_one_le (le : a ≤ (1 : ℝ≥0) • S.fullWindow) : logMass (a.take 1) ≤ S.Q := by
  have pos := S.fullWindowLowerEnd_pos
  have ratio : S.upperEnd / S.fullWindowLowerEnd = S.Q ^ (2 * S.w + 4) :=
    div_div_cancel₀ (by positivity [S.ϖ_pos])
  have le_window : a.take 1 ≤ window 1 S.fullWindowLowerEnd S.upperEnd := le_def.2 fun j μ => by
    cases j
    · simpa [take_apply, window_apply, S.n_pos] using le 0 μ
    · simp [take_apply]
  calc logMass (a.take 1)
    _ ≤ logMass (window 1 S.fullWindowLowerEnd S.upperEnd) :=
        integral_mono_of_nonneg (.of_forall fun _ => by positivity)
          (isCompactlySupported_window 1 pos _).integrable (.of_forall fun p => le_window p.1 p.2)
    _ = (2 * S.w + 4) * Real.log S.Q := by
        rw [logMass_window pos (div_le_self (by positivity) (S.one_le_Q_pow _)), ratio]
        simp
    _ ≤ S.Q := by linarith [S.mul_log_le, S.one_le_log_Q]

theorem profileMass_le_randomShiftPairing (le : a ≤ (1 : ℝ≥0) • S.fullWindow)
    (low : ∀ j μ, a j μ ≠ 0 → j ≤ halfSumDensity P S.n μ ∧ ∀ s, 2 * (P s).r ≤ 5 * μ) :
    letI κ := Leaf ι S.n
    profileMass (fun _ : κ => a) ≤ randomShiftPairing (fun _ : κ => a) (S.cubePoint κ 4)
      (S.cubePoint κ 4) (clippedTree X ι P) + S.errorUnit κ ^ 2 := by
  let κ := Leaf ι S.n
  let V (a) := S.shiftedPairing (.refl ..) (fun _ => a) (clippedTree X ι P)
  obtain ⟨K, K_eq⟩ : ∃ K : ℝ≥0, 15 * K = S.δ ^ 2 * S.n :=
    ⟨.mk (S.δ ^ 2 * S.n / 15) (by positivity), by simp [field]⟩
  have few : (S.n : ℝ) ≤ K ^ 2 := by
    have large : 4000 ^ 2 * S.n ≤ (15 * K : ℝ) ^ 2 := by
      grw [K_eq, S.le_sq_mul_n]
      exact le_of_eq (by ring)
    linarith [S.n.cast_nonneg (α := ℝ)]
  have one_le : (1 : ℝ) ≤ K :=
    (one_le_sq_iff₀ K.coe_nonneg).1 (few.trans' (mod_cast S.n_pos))
  let η := S.leastWeight / S.n
  have η_pos : 0 < η := by positivity [S.n_pos, S.leastWeight_pos]
  have inside := isSupportedIn_window S.n S.fullWindowLowerEnd S.upperEnd
  have on_piece (b) (b_le : b ≤ a) (i : ℕ) (constant : ∀ j μ, b j μ ≠ 0 → ⌊μ / η⌋₊ = i) :
      profileMass (fun _ : κ => b) - V b ≤ 15 * K * (card κ * logMass (b.take 1)) := by
    have place {j μ} (ne : b j μ ≠ 0) : μ ∈ Icc (i * η) (i * η + η) := by
      obtain ⟨-, bottom_lt, -⟩ := (inside.smul 1).of_le (b_le.trans le) ne
      have pos : 0 < μ := S.fullWindowLowerEnd_pos.trans bottom_lt
      rw [← constant j μ ne, ← add_one_mul, mem_Icc, ← le_div_iff₀ η_pos, ← div_le_iff₀ η_pos]
      exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
    obtain ⟨ρ, trades, level_le⟩ := exists_trades P (i * η)
    have below (j μ) (ne : b j μ ≠ 0) : j < ∑ s ∈ .range S.n, (ρ s : ℝ) / 2 + 3 := by
      obtain ⟨le_level, r_le⟩ := low j μ (ne_bot_of_le_ne_bot ne (b_le j μ))
      linarith [show (j : ℝ) ≤ halfSumDensity P S.n μ from mod_cast le_level,
        level_le μ (place ne) r_le]
    exact missedMass_tree_le (l := 0) (b_le.trans le) place trades one_le few below
  have finite : ((⌊· / η⌋₊) '' support (S.fullWindow 0)).Finite := by
    refine (finite_Iic ⌊S.upperEnd / η⌋₊).subset (forall_mem_image.2 fun μ ne => ?_)
    obtain ⟨-, -, le_top⟩ := inside ne
    exact Nat.floor_le_floor (by grw [le_top])
  let error (_ : κ) := (15 * K) • onLowDigits 1 1
  have error_eq (b) :
      profileInner (fun _ => b) error = 15 * K * (card κ * logMass (b.take 1)) := by
    have lowest : logInner b (onLowDigits 1 1) = logMass (b.take 1) := by
      unfold logInner logMass
      congr with ⟨_ | j, μ⟩ <;> simp [take_apply]
    simp [profileInner, error, logInner_smul_right, lowest, mul_left_comm]
  have seen : profileInner (fun _ : κ => a) 1 ≤ V a + profileInner (fun _ => a) error := by
    refine ((S.hasIsometricDigits_cubePoint κ X).add _).profileInner_le_of_pieces (fun _ => le)
      (by fun_prop) finite fun μ₀ _ A hA constant => ?_
    rw [profileInner_one_right, error_eq, ← sub_le_iff_le_add']
    exact on_piece (a.indicator A hA) (fun _ => indicator_le_self _ _) _
      fun _ μ ne => constant μ (mem_of_indicator_ne_zero ne)
  calc profileMass (fun _ : κ => a)
    _ ≤ V a + S.δ ^ 2 * (card κ * (S.n * logMass (a.take 1))) := by
        rw [profileInner_one_right, error_eq, K_eq] at seen
        linarith only [seen]
    _ ≤ V a + S.errorUnit κ ^ 2 := by
        grw [logMass_take_one_le le, HeightBoundParameters.errorUnit, mul_pow, S.lengthUnit_sq]

end HeightUpperBound
