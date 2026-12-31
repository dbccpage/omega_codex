import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.LocalPrimeSide
import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.DigitExchange
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP ModP.DigitProfile Module
  LatticeBox MeasureTheory Topology
open ModP.Profile (ramp)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {κ : Type} [Fintype κ] {m n r w : ℕ} {top : ℝ≥0} {a : κ → DigitProfile} {γ : κ → Profile}
  {f : κ → ℝ → ℕ} {t : ℝ} (count : ∀ k, IsBoundedCount (f k) n top)

theorem Frobenius.stairs_add_le_digitStaircase {p ν : ℕ} (φ : Frobenius κ p) (ht : 0 < t) {M : List ℕ}
    (above : 0 ∉ M) (ν_le : ν ≤ n) (hr : M.length + 2 * n ≤ r) (small : ∀ k, ∀ μ > t, γ k μ ≤ μ) :
    letI B := List.replicate ν 0 ++ M
    (∀ (i : ℕ) k μ, γ ((φ.c ^ i) k) (μ / p ^ i) ≠ 0 → B.count i ≤ f k μ) →
      φ.stairs ht γ B.length B + φ.weightedDigits ht B (((r - ν : ℕ) : ℝ≥0) • γ) ≤
        digitStaircase count r := by
  rw [map_smul]
  intro digits k j μ
  set B := List.replicate ν 0 ++ M
  let S := φ.stairs ht γ B.length B k j μ
  let g := φ.weightedDigits ht B γ k j μ
  show S + (r - ν : ℕ) * g ≤ digitStaircase count r k j μ
  have height : S ≤ B.length * g := by simpa using φ.stairs_le ht (A := B) le_rfl k j μ
  obtain zero | ne := eq_or_ne g 0
  · grw [height]
    simp [zero]
  obtain ⟨i, mem, lt⟩ := exists_mem_period ne
  rw [Multiset.coe_count] at lt
  have value : g = γ ((φ.c ^ i) k) (μ / p ^ i) := by simp [g, weightedDigits_apply_of_mem mem, lt]
  have digit : j < f k μ := lt.trans_le (digits i k μ (by rwa [← value]))
  have large : (2 ^ i * g : ℝ) ≤ μ := by
    grw [value, small _ _ ((lt_div_iff₀' (φ.pow_pos i)).2 mem.1), ← φ.one_lt.succ_le]
    all_goals simp [mul_div_cancel₀, ((mul_pos (φ.pow_pos i) ht).trans mem.1).le]
  have below_top : μ ≤ top := ((count k).support_subset digit.ne_zero).2
  have le_ramp : 2 ^ i * g ≤ ramp top μ :=
    le_min (NNReal.le_toNNReal_of_coe_le large) (large.trans below_top)
  suffices S + (r - ν : ℕ) * g ≤ (r - j : ℕ) * (2 ^ i * g) by
    grw [this, le_ramp, digitStaircase_apply, if_pos digit]
  obtain rfl | pos := eq_or_ne i 0
  ·
    have : j < ν := by simpa [B, List.count_eq_zero.2 above] using lt
    have steps : min B.length (ν - j) + (r - ν) = r - j := by grind
    simp [S, B, φ.stairs_apply ht above mem, value, ← steps, add_mul]
  ·
    have pays : B.length + (r - ν) ≤ (r - j) * 2 ^ i := by
      grw [← Nat.le_self_pow pos]
      grind [(count k).le μ]
    grw [height, ← add_mul, ← mul_assoc]
    gcongr
    exact mod_cast pays

namespace LocalFrame.IsFrobenius

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ : Type} [CommRing Λ]
  [DecidableEq κ] {Φ : LocalFrame X Λ κ κ} {φ : Frobenius κ Φ.p} {V : SampleSpace → Λ}
  (h : Φ.IsFrobenius φ)
include h

local notation "ζ" => SplittingHoms.digitPoint (toSplittingHoms Φ) X

local notation "β(" y ", " x ")" => Φ.pairing.pair y x

section Period

variable (ht : 0 < t)

local notation "𝐍" => φ.weightedDigits ht

theorem sum_pairing_le {ι : Type} (S : Finset ι) {d : ι → ℕ} (le : ∀ i ∈ S, d i ≤ n)
    (γ : ι → κ → Profile) (hV : UniformMod Φ.basis (Φ.p ^ n) V) (x : X) :
    letI b (i) := 𝐍 (.replicate (d i) 0) (γ i)
    ∑ i ∈ S, β(ζ (b i) V, x) ≤ β(ζ (∑ i ∈ S, b i) V, x) := by
  classical
  induction S using Finset.induction_on_max_value d with
  | empty => simp [Φ.digitPoint_zero]
  | insert i S new deepest ih =>
    rw [Finset.sum_insert new, Finset.sum_insert new]
    set K := Multiset.replicate (d i) 0
    set c := ∑ i ∈ S, 𝐍 (.replicate (d i) 0) (γ i)
    have central := h.isCentral_weightedDigits ht K (γ i)
    have under : EqOneOnSupport (φ.periodDigits ht K) c :=
      Finset.sum_induction _ _ (fun _ _ => .add) (by simp [EqOneOnSupport]) fun i' mem =>
        φ.eqOneOnSupport_weightedDigits ht (by simp [K, Multiset.replicate_le_replicate, deepest i' mem]) _
    have hV' : UniformMod Φ.basis (Φ.p ^ K.card) V := hV.mono (pow_dvd_pow _ (by simp [K, le])) .rfl
    have covers : HasWindowModulus Φ.p _ (𝐍 K (γ i) + c) :=
      ⟨_, central.isWindowSum, central.eqOneOnSupport.add under⟩
    calc _ ≤ β(ζ (𝐍 K (γ i)) V, x) + β(ζ c V, x) := by grw [ih (le · <| Finset.mem_insert_of_mem ·)]
      _ ≤ β(ζ (𝐍 K (γ i)) V ∔ ζ c V, x) :=
          Φ.pairing.pairing_add_le_pairing_coneAdd_left x (central.preservesInner hV' under).symm
      _ = _ := by rw [covers.digitPoint_add hV']

theorem profileInner_stairs_add_le_pairing {B B' : List ℕ} {δ x} (small : ∀ k, ∀ μ > t, γ k μ ≤ μ)
    (eq : B'.length = B.length) (few : B.length ≤ m) (hV : UniformMod Φ.basis (Φ.p ^ (2 * m)) V)
    (ha : EqOneOnSupport (φ.periodDigits ht B) a) (ha' : EqOneOnSupport (φ.periodDigits ht B') a)
    (hx : HasWindowModulus Φ.p (Φ.p ^ m) x) : letI S := φ.stairs ht γ B.length
    S B + 𝐍 B δ ≤ x → profileInner a (S B' + 𝐍 B δ) ≤ β(ζ a V, ζ x V) := by
  intro le
  set S := φ.stairs ht γ B.length
  set u := 𝐍 B δ
  let pairs (e) := β(ζ a V, ζ e V)
  have uniform {e} (le : e ≤ m) : UniformMod Φ.basis (Φ.p ^ e) V :=
    hV.mono (pow_dvd_pow _ (by omega)) .rfl
  have under {B : List ℕ} : EqOneOnSupport (φ.periodDigits ht B) (S B) :=
    φ.eqOneOnSupport_stairs ht le_rfl
  have covers : HasWindowModulus Φ.p (Φ.p ^ m) (a + S B') :=
    hasWindowModulus_of_periodDigits ht (M := B') (eq.trans_le few) (ha'.add under)
  have central : Φ.IsCentral _ _ u := h.isCentral_weightedDigits ht B δ
  have drops : Φ.IsPairingNonincreasing (Φ.p ^ m) (S B + u) :=
    h.isDroppable_add ht (h.isDroppable_stairs ht few) few under
  calc _ = ⟪ζ a V, ζ (S B') V⟫ + profileInner a u := by
        rw [profileInner_add_right covers.left_of_add.isCompactlySupported,
          covers.inner_digitPoint_eq_profileInner (uniform le_rfl)]
    _ ≤ pairs (S B') + profileInner a u := by grw [Φ.pairing.inner_le_pairing]
    _ = pairs (S B) + profileInner a u :=
        congrArg (· + _) (h.samePairing_stairs ht small hV (by omega) eq _).symm
    _ = pairs (S B + u) := by
        simpa using (central.pairing_add (uniform few) Φ.pairing (.zero _) (.zero _) under ha).symm
    _ ≤ pairs x :=
        drops.pairing_mono _ hx le (uniform le_rfl) (Φ.isFinitelySupported_digitPoint hV.isLocal)

variable (hw : (top : ℝ) ≤ Φ.p ^ (w + 1)) (hr : n * w + 2 * n ≤ r)
  (hV : UniformMod Φ.basis (Φ.p ^ (2 * n * (w + 1))) V)
include ht hw hr hV

theorem profileInner_le_pairing_of_valuesAbove_eq {ν : Fin (w + 1) → ℕ} (ν_le : ∀ i, ν i ≤ n)
    (inside : ∀ k, (a k).IsSupportedIn (ν 0) t (Φ.p * t))
    (sort : ∀ k j μ, a k j μ ≠ 0 → φ.valuesAbove f w k μ = ν) :
    profileInner a (digitStaircase count r + φ.preimageCountProfile count w) ≤
      β(ζ a V, ζ (digitStaircase count r) V) := by
  let M := (∑ i : Fin w, Multiset.replicate (ν i.succ) (i.1 + 1)).toList
  let B := List.replicate (ν 0) 0 ++ M
  let γ (k) := (ramp top).indicator _ (φ.measurable_valuesAbove count w k (.singleton ν))
  have length_eq : M.length = ∑ i : Fin w, ν i.succ := by simp [M]
  have length_le : M.length ≤ n * w := by
    simpa [length_eq, mul_comm] using Finset.univ.sum_le_card_nsmul _ _ fun i _ => ν_le (.succ i)
  have small (k μ) (lt : μ > t) : γ k μ ≤ μ :=
    (NNReal.coe_le_coe.2 (indicator_le_self ..)).trans (by simp [ramp, (ht.trans lt).le])
  have counts (i : ℕ) : B.count i = ∑ e : Fin (w + 1), if e = i then ν e else 0 := by
    rw [← Multiset.coe_count, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_replicate]
    simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_replicate, Fin.sum_univ_succ]
    rfl
  have digits (i : ℕ) (k μ) (ne : γ ((φ.c ^ i) k) (μ / Φ.p ^ i) ≠ 0) : B.count i ≤ f k μ := by
    have sort : φ.valuesAbove f w _ _ = ν := by_contra fun off => ne (if_neg off)
    obtain lt | le := lt_or_ge i (w + 1)
    · lift i to Fin (w + 1) using lt
      simp [counts, Fin.val_inj, ← sort, Frobenius.valuesAbove, mul_div_cancel₀ _ (φ.pow_pos _).ne']
    · simp [counts, fun e : Fin (w + 1) => (e.2.trans_le le).ne]
  set σ := digitStaircase count r
  let B' := List.replicate B.length 0
  let u := 𝐍 B (((r - ν 0 : ℕ) : ℝ≥0) • γ)
  have below : φ.stairs ht γ B.length B + u ≤ σ := φ.stairs_add_le_digitStaircase count ht
    (by simp [M, Multiset.mem_replicate]) (ν_le 0) (by omega) small digits
  have few : B.length ≤ n * (w + 1) := by grind
  have under : EqOneOnSupport (φ.periodDigits ht B) a :=
    φ.eqOneOnSupport_periodDigits ht inside (by simp [B])
  have under' : EqOneOnSupport (φ.periodDigits ht B') a :=
    φ.eqOneOnSupport_periodDigits ht inside (by simp [B', B])
  have modulus : HasWindowModulus Φ.p (Φ.p ^ (n * (w + 1))) σ :=
    hasWindowModulus_of_le_smul_countProfile count Φ.prime.out hw (digitStaircase_le count _)
  have moved : profileInner a (φ.stairs ht γ B.length B' + u) ≤ β(ζ a V, ζ σ V) :=
    h.profileInner_stairs_add_le_pairing ht small (by simp [B']) few (by rwa [← mul_assoc])
      under under' modulus below
  refine (profileInner_le_profileInner_of_le_on_support (inside · |>.isCompactlySupported ht)
    fun k j μ ne => le_of_eq ?_).trans moved
  obtain ⟨lt, mem⟩ : j < ν 0 ∧ μ ∈ period Φ.p t 0 := by simpa using inside k ne
  have value : γ k μ = ramp top μ := if_pos (sort k j μ ne)
  have steps : r - j + M.length = min B.length (B.length - j) + (r - ν 0) := by grind
  calc (σ + φ.preimageCountProfile count w) k j μ = (r - j + M.length : ℕ) * ramp top μ := by
        rw [← sort k j μ ne, φ.valuesAbove_zero] at lt
        simp [σ, digitStaircase_apply, φ.preimageCountProfile_apply, lt, sort k j μ ne,
          length_eq, add_mul]
    _ = φ.stairs ht γ B.length (B' ++ []) k j μ + (r - ν 0 : ℕ) * γ k μ := by
        rw [φ.stairs_apply ht List.not_mem_nil mem, steps, value, Nat.cast_add, add_mul]
    _ = (φ.stairs ht γ B.length B' + u) k j μ := by
        simp [u, φ.weightedDigits_apply_of_mem mem, counts, lt]

theorem profileInner_le_pairing {χ : κ → Profile} (inside : ∀ k μ, χ k μ ≠ 0 → μ ∈ Ioc t (Φ.p * t))
    (ha : ∀ k j μ, a k j μ = if j < f k μ then χ k μ else 0) :
    profileInner a (digitStaircase count r + φ.preimageCountProfile count w) ≤
      β(ζ a V, ζ (digitStaircase count r) V) := by
  set σ := digitStaircase count r
  let S := Fintype.piFinset fun _ : Fin (w + 1) => Finset.Iic n
  let b (ν) := 𝐍 (.replicate (ν 0) 0)
    fun k => (χ k).indicator _ (φ.measurable_valuesAbove count w k (.singleton ν))
  have b_apply (ν k j μ) : b ν k j μ = if φ.valuesAbove f w k μ = ν then a k j μ else 0 := by
    obtain rfl | ne := eq_or_ne (φ.valuesAbove f w k μ) ν
    · by_cases zero : χ k μ = 0 <;> simp [b, φ.weightedDigits_replicate_apply, φ.valuesAbove_zero,
        ha, zero, inside k μ, -mem_Ioc]
    · simp [b, φ.weightedDigits_replicate_apply, ne]
  have split : ∑ ν ∈ S, b ν = a := by
    ext k j μ : 3
    simp [DigitProfile.sum_apply, b_apply, S, Frobenius.valuesAbove, (count _).le]
  have ν_le (ν) (mem : ν ∈ S) (i) : ν i ≤ n := by simpa using Fintype.mem_piFinset.1 mem i
  have support (ν k) : (b ν k).IsSupportedIn (ν 0) t (Φ.p * t) := fun j μ => by
    simp +contextual [b, φ.weightedDigits_replicate_apply]
  calc _ = ∑ ν ∈ S, profileInner (b ν) (σ + φ.preimageCountProfile count w) := by
        rw [← split, profileInner_sum_left (support · · |>.isCompactlySupported ht)]
    _ ≤ ∑ ν ∈ S, β(ζ (b ν) V, ζ σ V) := Finset.sum_le_sum fun ν mem =>
        h.profileInner_le_pairing_of_valuesAbove_eq count ht hw hr hV (ν_le ν mem) (support ν)
          (by simp +contextual [b_apply])
    _ ≤ β(ζ (∑ ν ∈ S, b ν) V, ζ σ V) :=
        h.sum_pairing_le ht S (ν_le · · 0) _ (hV.mono (pow_dvd_pow _ (by grind)) .rfl) _
    _ = _ := by rw [split]

end Period

variable (hw : (top : ℝ) ≤ Φ.p ^ (w + 1)) (hr : n * w + 2 * n ≤ r)
  (hV : UniformMod Φ.basis (Φ.p ^ (2 * n * (w + 1))) V)
  {ι : Type} [Fintype ι] {a : ι → κ → DigitProfile} (sum_eq : ∑ i, a i = countProfile count)
  {t : ι → ℝ} (ht : ∀ i, 0 < t i) (inside : ∀ i k, (a i k).IsSupportedIn n (t i) (Φ.p * t i))
include hw hr hV sum_eq ht inside

theorem localPrimeSide_add_profileMass_le :
    φ.localPrimeSide w f + profileMass (digitStaircase count r) ≤ ∑ i,
    β(Φ.digitPoint X (a i) V, Φ.digitPoint X (digitStaircase count r) V) :=
  calc _ = ∑ i, profileInner (a i) (digitStaircase count r + φ.preimageCountProfile count w) := by
        rw [sum_profileInner_eq count sum_eq, profileInner_add_right
          (isCompactlySupported_countProfile count), profileInner_digitStaircase, add_comm,
          Frobenius.preimageCountProfile, profileInner_sum_right
            (isCompactlySupported_countProfile count)]
        simp only [profileInner_dilateWeight, Frobenius.localPrimeSide]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h.profileInner_le_pairing count (ht i) hw hr hV
        (fun k _ ne => (inside i k ne).2) (apply_eq_ite_of_sum_eq count sum_eq i)

end LocalFrame.IsFrobenius

end FiltrationCone
