import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.PairingPeriodic
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP DigitProfile Module LatticeBox
open Multiset hiding zero_le
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {κ : Type} [Fintype κ] {t : ℝ} {n r R : ℕ} {s : ℝ≥0} {M : Multiset ℕ} {A B : List ℕ}
  {γ : κ → Profile}

namespace Frobenius

variable {p : ℕ} (φ : Frobenius κ p) (ht : 0 < t) {j : ℕ} {k : κ} {μ : ℝ}

def stairs (γ : κ → Profile) : ℕ → List ℕ → κ → DigitProfile
  | 0, _ => 0
  | r + 1, A => stairs γ r A.tail + φ.weightedDigits ht A γ

theorem stairs_le (le : ↑A ≤ M) : φ.stairs ht γ r A ≤ φ.weightedDigits ht M ((r : ℝ≥0) • γ) := by
  induction r generalizing A with
  | zero => simp [stairs]
  | succ r ih =>
    grw [stairs, ih (le.trans' A.tail_sublist.subperm), φ.weightedDigits_mono ht le le_rfl,
      Nat.cast_succ, add_smul, one_smul, LinearMap.map_add]

theorem stairs_apply (above : 0 ∉ A) (mem : μ ∈ period p t 0) :
    φ.stairs ht γ r (.replicate n 0 ++ A) k j μ = min r (n - j) * γ k μ := by
  have count_eq : A.count 0 = 0 := List.count_eq_zero.2 above
  induction r generalizing n with
  | zero => simp [stairs]
  | succ r ih =>
    obtain _ | n := n
    · simpa [weightedDigits_apply_of_mem mem, count_eq] using φ.stairs_le ht (A := A) le_rfl k j μ
    have step : min (r + 1) (n + 1 - j) = min r (n - j) + if j < n + 1 then 1 else 0 := by grind
    simp [List.replicate_succ, stairs, ih, weightedDigits_apply_of_mem mem, count_eq, step, add_mul,
      -Nat.cast_tsub, -Nat.cast_min]

theorem eqOneOnSupport_stairs (le : ↑A ≤ M) :
    EqOneOnSupport (φ.periodDigits ht M) (φ.stairs ht γ r A) :=
  (φ.eqOneOnSupport_weightedDigits ht le_rfl _).of_le (φ.stairs_le ht le)

end Frobenius

namespace LocalFrame.IsFrobenius

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ : Type} [CommRing Λ]
  [DecidableEq κ] {Φ : LocalFrame X Λ κ κ} {φ : Frobenius κ Φ.p} {V : SampleSpace → Λ}
  (h : Φ.IsFrobenius φ) (ht : 0 < t)
include h

local notation "ζ" => SplittingHoms.digitPoint (toSplittingHoms Φ) X
local notation "𝐍" => φ.weightedDigits ht
local notation "𝐒" => φ.stairs ht γ

local notation "β(" y ", " x ")" => Φ.pairing.pair y x

local infix:50 " ∼ " => Φ.pairing.SamePairing

theorem isDroppable_stairs (le : A.length ≤ n) : Φ.IsPairingNonincreasing (Φ.p ^ n) (𝐒 r A) := by
  induction r generalizing A with
  | zero => exact .zero (h.isDroppable ht (γ := γ) (M := A) le).hasWindowModulus
  | succ r ih =>
    exact h.isDroppable_add ht (ih (List.length_tail.trans_le (by omega))) le
      (φ.eqOneOnSupport_stairs ht A.tail_sublist.subperm)

variable (small : ∀ k, ∀ μ > t, γ k μ ≤ μ) (hV : UniformMod Φ.basis (Φ.p ^ n) V)
include small hV

theorem samePairing_stairs_succ {i} (lt : A.length < n) (eq : (i :: B).length = A.length)
    (le : (B : Multiset ℕ) ≤ A) (same : ζ (𝐒 r A.tail) V ∼ ζ (𝐒 r B) V) :
    ζ (𝐒 (r + 1) A) V ∼ ζ (𝐒 (r + 1) (i :: B)) V := by
  let N (A : List ℕ) := ζ (𝐍 A γ) V
  have tops : N A ∼ N (i :: B) := h.samePairing_weightedDigits ht (le_cons_self _ i)
    (cons_le_cons i le) (hV.mono (pow_dvd_pow _ lt) .rfl) eq small
  have clean {A B : List ℕ} (lt : A.length < n) (le : (B : Multiset ℕ) ≤ A) :
      Φ.PreservesInner (ζ (𝐒 r B) V) (N A) :=
    (h.isCentral_weightedDigits ht A γ).preservesInner (hV.mono (pow_dvd_pow _ lt.le) .rfl)
      (φ.eqOneOnSupport_stairs ht le)
  have sum {A} (lt : A.length < n) : ζ (𝐒 (r + 1) A) V = ζ (𝐒 r A.tail) V ∔ N A :=
    (h.isDroppable_stairs ht (r := r + 1) lt.le).hasWindowModulus.digitPoint_add hV
  have lt' : (i :: B).length < n := eq.trans_lt lt
  intro y
  calc β(y, ζ (𝐒 (r + 1) A) V) = β(y, ζ (𝐒 r B) V ∔ N A) := by
        rw [sum lt, same.coneAdd (clean lt A.tail_sublist.subperm) (clean lt le)]
    _ = β(y, N (i :: B) ∔ ζ (𝐒 r B) V) := by
        rw [coneAdd_comm, tops.coneAdd (clean lt le).symm (clean lt' (le_cons_self _ i)).symm]
    _ = β(y, ζ (𝐒 (r + 1) (i :: B)) V) := by rw [sum lt', coneAdd_comm, List.tail_cons]

theorem samePairing_stairs (lt : r = 0 ∨ A.length < n) (eq : B.length = A.length) :
    ζ (𝐒 r A) V ∼ ζ (𝐒 r B) V := by
  induction r generalizing A B with
  | zero => exact fun _ => rfl
  | succ r ih =>
  obtain rfl | ⟨m, hA⟩ : A = [] ∨ ∃ m, A.length = m + 1 := by cases A <;> simp
  · simp_all [LocalPairing.SamePairing]
  suffices shift : ∀ C, ζ (𝐒 (r + 1) A) V ∼ ζ (𝐒 (r + 1) ((C ++ A).take (m + 1))) V by
    simpa [eq, hA] using shift B
  intro C
  induction C with
  | nil => exact fun _ => by simp [← hA]
  | cons i C shifted =>
    set D := C ++ A
    have length {e} (le : e ≤ m + 1) : (D.take e).length = e := by
      simpa [D, hA] using le.trans le_add_self
    have lt : (D.take (m + 1)).length < n := by simpa [length le_rfl, hA] using lt
    have tails : ζ (𝐒 r (D.take (m + 1)).tail) V ∼ ζ (𝐒 r (D.take m)) V :=
      ih (.inr (List.length_tail.trans_lt (by omega))) (by simp [length, -List.length_take])
    have step : ζ (𝐒 (r + 1) (D.take (m + 1))) V ∼ ζ (𝐒 (r + 1) (i :: D.take m)) V :=
      h.samePairing_stairs_succ ht small hV lt (by simp [length, -List.length_take])
        (List.take_sublist_take_left m.le_succ).subperm tails
    exact fun y => (shifted y).trans (step y)

theorem pairing_digitPoint_le_pairing_info (hr : R + r ≤ n) (le : (R : ℝ≥0) • γ ≤ s • 1) {y : X}
    [IsCentered y] (hy : IsFinitelySupported y) :
    β(y, ζ (𝐍 (replicate r 0) ((R : ℝ≥0) • γ)) V) ≤
      β(y, s • info X (coordMod Φ.basis (Φ.p ^ n) ∘ V)) := by
  obtain ⟨i, high⟩ : ∃ i : ℕ, s / t < Φ.p ^ i := pow_unbounded_of_one_lt _ φ.one_lt_cast
  let S (i) := 𝐒 R (.replicate (n - 1) i)
  let top := 𝐍 (replicate n i) (s • 1)
  have drops (i) : Φ.IsPairingNonincreasing (Φ.p ^ n) (S i) := h.isDroppable_stairs ht (by simp)
  have below (k j μ) : 𝐍 (replicate r 0) ((R : ℝ≥0) • γ) k j μ ≤ S 0 k j μ := by
    rw [φ.weightedDigits_replicate_apply]
    split_ifs with mem
    · have value : S 0 k j μ = min R (n - 1 - j) * γ k μ := by
        rw [← φ.stairs_apply ht List.not_mem_nil (by simpa using mem.2), List.append_nil]
      simp [value, show min R (n - 1 - j) = R by omega]
    · simp
  have above : S i ≤ top := (φ.stairs_le ht le_rfl).trans
    (φ.weightedDigits_mono ht ((replicate_le_replicate i).2 (n.sub_le 1)) le)
  have light (k j μ) (pos : μ > 0) : top k j μ ≤ μ := by
    obtain zero | ne := eq_or_ne (top k j μ) 0
    · simp [zero, pos.le]
    obtain ⟨i', mem, digit⟩ := Frobenius.exists_mem_period ne
    obtain rfl : i' = i := eq_of_mem_replicate (count_pos.1 digit.pos)
    have value : top k j μ = s := by
      rw [φ.weightedDigits_apply_of_mem mem, if_pos digit]
      simp
    grw [value, (div_lt_iff₀ ht).1 high, mem.1]
  calc _ ≤ β(y, ζ (S 0) V) :=
        (h.isDroppable ht (by simpa using le_add_self.trans hr)).pairing_mono _
          (drops 0).hasWindowModulus below hV hy
    _ = β(y, ζ (S i) V) := h.samePairing_stairs ht small hV (by simp; omega) (by simp) y
    _ ≤ β(y, ζ top V) :=
        (drops i).pairing_mono _ (h.isDroppable ht (by simp)).hasWindowModulus above hV hy
    _ = β(y, ζ top (boxRep Φ.basis ∘ coordMod Φ.basis (Φ.p ^ n) ∘ V)) :=
        h.samePairing_boxRep ht light (card_replicate ..) hV y
    _ = _ := by rw [digitPoint_weightedDigits_boxRep ht (card_replicate ..) hV.uniform]

omit small in
include ht in
theorem mul_lebesgueWeight_le_pairing_info {a : κ → DigitProfile} {t' : ℝ≥0}
    (inside : ∀ k, (a k).IsSupportedIn r t t') (short : t' ≤ Φ.p * t) (hr : r ≤ n)
    (hs : n * t' ≤ s) :
    (n - r) * ∑ k, lebesgueWeight (a k) ≤
      β(ζ a V, s • info X (coordMod Φ.basis (Φ.p ^ n) ∘ V)) := by
  let γ (_ : κ) := Profile.ramp t'
  let e := 𝐍 (replicate r 0) γ
  let R : ℝ≥0 := (n - r : ℕ)
  let b := 𝐍 (replicate r 0) (R • γ)
  have value {k j μ} (ne : a k j μ ≠ 0) : (e k j μ : ℝ) = μ := by
    obtain ⟨lt, lower, upper⟩ := inside k ne
    simp [e, γ, φ.weightedDigits_replicate_apply, Profile.ramp, lt, lower, upper,
      upper.trans short, (ht.trans lower).le]
  have covers : HasWindowModulus Φ.p (Φ.p ^ n) (a + b) :=
    hasWindowModulus_of_periodDigits ht (M := replicate r 0) (by simpa) <| .add
      (φ.eqOneOnSupport_periodDigits ht (inside · |>.mono le_rfl le_rfl short) (by simp))
      (φ.eqOneOnSupport_weightedDigits ht le_rfl _)
  have small (k μ) (lt : μ > t) : γ k μ ≤ μ := by simp [γ, Profile.ramp, (ht.trans lt).le]
  have bounded : R • γ ≤ s • 1 := fun _ _ =>
    (mul_le_mul' (Nat.cast_le.2 (n.sub_le r)) (min_le_right ..)).trans (by simpa)
  calc _ = profileInner a b := by
        simp [b, R, profileInner, logInner_smul_right, Finset.mul_sum, hr,
          logInner_eq_lebesgueWeight fun _ _ => value, e]
    _ = ⟪ζ a V, ζ b V⟫ := (covers.inner_digitPoint_eq_profileInner hV).symm
    _ ≤ β(ζ a V, ζ b V) := Φ.pairing.inner_le_pairing ..
    _ ≤ _ := h.pairing_digitPoint_le_pairing_info ht small hV (by omega) bounded
        (Φ.isFinitelySupported_digitPoint hV.isLocal)

end LocalFrame.IsFrobenius

end FiltrationCone
