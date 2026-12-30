import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdeal

namespace Hironaka

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def tangentDerivations (P : Ideal S) : Submodule S (Derivation k S S) where
  carrier := {D : Derivation k S S | ∀ x ∈ P, D x ∈ P}
  add_mem' := by
    intro D D' hD hD' x hx
    have h := P.add_mem (hD x hx) (hD' x hx)
    simpa using h
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro a D hD x hx
    have h := Ideal.mul_mem_left P a (hD x hx)
    simpa [smul_eq_mul] using h

theorem mem_tangentDerivations (P : Ideal S) (D : Derivation k S S) :
    D ∈ tangentDerivations k P ↔ ∀ x ∈ P, D x ∈ P := Iff.rfl

theorem smul_mem_tangentDerivations (P : Ideal S) {p : S} (hp : p ∈ P)
    (D : Derivation k S S) : p • D ∈ tangentDerivations k P := by
  rw [mem_tangentDerivations]
  intro x _
  have h := Ideal.mul_mem_right (D x) P hp
  simpa [smul_eq_mul] using h

theorem mem_tangentDerivations_span_singleton (x : S) (D : Derivation k S S) :
    D ∈ tangentDerivations k (Ideal.span ({x} : Set S)) ↔
      D x ∈ Ideal.span ({x} : Set S) := by
  rw [mem_tangentDerivations]
  constructor
  · intro hD
    exact hD x (Ideal.subset_span (Set.mem_singleton x))
  · intro hD y hy
    refine deriv_mem_of_mem_span D le_rfl ?_ hy
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hD

theorem tangentDerivations_top :
    tangentDerivations k (⊤ : Ideal S) = (⊤ : Submodule S (Derivation k S S)) := by
  refine eq_top_iff.mpr ?_
  intro D _
  rw [mem_tangentDerivations]
  intro x _
  exact Submodule.mem_top

def logDerivIdeal (P J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D ∈ tangentDerivations k P, ∃ y ∈ J, D y = x}

private theorem logDerivIdeal_def (P J : Ideal S) :
    logDerivIdeal k P J =
      J ⊔ Ideal.span {x : S | ∃ D ∈ tangentDerivations k P, ∃ y ∈ J, D y = x} := rfl

theorem le_logDerivIdeal (P J : Ideal S) : J ≤ logDerivIdeal k P J := by
  rw [logDerivIdeal_def]
  exact le_sup_left

theorem derivation_apply_mem_logDerivIdeal (P J : Ideal S) (D : Derivation k S S)
    (hD : D ∈ tangentDerivations k P) {x : S} (hx : x ∈ J) :
    D x ∈ logDerivIdeal k P J := by
  rw [logDerivIdeal_def]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, hD, x, hx, rfl⟩)

theorem logDerivIdeal_le_iff (P J K : Ideal S) :
    logDerivIdeal k P J ≤ K ↔
      J ≤ K ∧ ∀ D ∈ tangentDerivations k P, ∀ x ∈ J, D x ∈ K := by
  rw [logDerivIdeal_def, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D hD x hx => h2 ⟨D, hD, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, hD, y, hy, rfl⟩
    exact h2 D hD y hy

theorem logDerivIdeal_mono (P : Ideal S) : Monotone (logDerivIdeal k P : Ideal S → Ideal S) := by
  intro I J h
  rw [logDerivIdeal_le_iff]
  refine ⟨h.trans (le_logDerivIdeal k P J), fun D hD x hx => ?_⟩
  exact derivation_apply_mem_logDerivIdeal k P J D hD (h hx)

theorem logDerivIdeal_le_logDerivIdeal (P : Ideal S) {I J : Ideal S} (h : I ≤ J) :
    logDerivIdeal k P I ≤ logDerivIdeal k P J :=
  logDerivIdeal_mono k P h

theorem logDerivIdeal_le_derivIdeal (P J : Ideal S) :
    logDerivIdeal k P J ≤ derivIdeal k J := by
  rw [logDerivIdeal_le_iff]
  refine ⟨le_derivIdeal k J, fun D _ x hx => ?_⟩
  exact derivation_apply_mem_derivIdeal k J D hx

theorem logDerivIdeal_top_base (J : Ideal S) :
    logDerivIdeal k (⊤ : Ideal S) J = derivIdeal k J := by
  refine le_antisymm (logDerivIdeal_le_derivIdeal k ⊤ J) ?_
  rw [derivIdeal_le_iff]
  refine ⟨le_logDerivIdeal k ⊤ J, fun D x hx => ?_⟩
  refine derivation_apply_mem_logDerivIdeal k ⊤ J D ?_ hx
  rw [mem_tangentDerivations]
  intro y _
  exact Submodule.mem_top

theorem logDerivIdeal_top (P : Ideal S) : logDerivIdeal k P (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (le_logDerivIdeal k P ⊤)

theorem logDerivIdeal_bot (P : Ideal S) : logDerivIdeal k P (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [logDerivIdeal_le_iff]
  refine ⟨le_rfl, fun D _ x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem logDerivIdeal_sup (P I J : Ideal S) :
    logDerivIdeal k P (I ⊔ J) = logDerivIdeal k P I ⊔ logDerivIdeal k P J := by
  refine le_antisymm ?_ ?_
  · rw [logDerivIdeal_le_iff]
    refine ⟨sup_le (le_sup_of_le_left (le_logDerivIdeal k P I))
      (le_sup_of_le_right (le_logDerivIdeal k P J)), ?_⟩
    intro D hD x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : D a ∈ logDerivIdeal k P I := derivation_apply_mem_logDerivIdeal k P I D hD ha
    have h2 : D b ∈ logDerivIdeal k P J := derivation_apply_mem_logDerivIdeal k P J D hD hb
    have h3 := Submodule.add_mem_sup h1 h2
    simpa using h3
  · exact sup_le (logDerivIdeal_mono k P le_sup_left) (logDerivIdeal_mono k P le_sup_right)

theorem logDerivIdeal_iSup_le {ι : Sort*} (P : Ideal S) (J : ι → Ideal S) :
    logDerivIdeal k P (⨆ i, J i) ≤ ⨆ i, logDerivIdeal k P (J i) := by
  rw [logDerivIdeal_le_iff]
  refine ⟨iSup_mono fun i => le_logDerivIdeal k P (J i), ?_⟩
  intro D hD x hx
  refine Submodule.iSup_induction
    (motive := fun z : S => D z ∈ ⨆ i, logDerivIdeal k P (J i)) J hx ?_ ?_ ?_
  · intro i y hy
    exact le_iSup (fun i => logDerivIdeal k P (J i)) i
      (derivation_apply_mem_logDerivIdeal k P (J i) D hD hy)
  · simpa only [map_zero] using Submodule.zero_mem (⨆ i, logDerivIdeal k P (J i))
  · intro a b ha hb
    simpa only [map_add] using Submodule.add_mem (⨆ i, logDerivIdeal k P (J i)) ha hb

theorem mul_derivIdeal_le_logDerivIdeal (P J : Ideal S) :
    P * derivIdeal k J ≤ logDerivIdeal k P J := by
  refine Ideal.mul_le.mpr ?_
  intro p hp d hd
  have hdef : derivIdeal k J
      = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl
  rw [hdef] at hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
  clear hd hdef
  rw [mul_add]
  refine Ideal.add_mem _ (le_logDerivIdeal k P J (Ideal.mul_mem_left J p ha)) ?_
  clear ha
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨D, y, hy, rfl⟩ := hx
      have h2 := derivation_apply_mem_logDerivIdeal k P J (p • D)
        (smul_mem_tangentDerivations k P hp D) hy
      simpa [smul_eq_mul] using h2
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm p c, mul_assoc]
      exact Ideal.mul_mem_left _ c ihx

def logDerivIdealIter (P : Ideal S) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => logDerivIdeal k P (logDerivIdealIter P r J)

theorem logDerivIdealIter_zero (P J : Ideal S) : logDerivIdealIter k P 0 J = J := rfl

theorem logDerivIdealIter_succ (P : Ideal S) (r : ℕ) (J : Ideal S) :
    logDerivIdealIter k P (r + 1) J = logDerivIdeal k P (logDerivIdealIter k P r J) := rfl

theorem logDerivIdealIter_one (P J : Ideal S) :
    logDerivIdealIter k P 1 J = logDerivIdeal k P J := rfl

theorem logDerivIdealIter_add (P : Ideal S) (r s : ℕ) (J : Ideal S) :
    logDerivIdealIter k P (r + s) J =
      logDerivIdealIter k P r (logDerivIdealIter k P s J) := by
  induction r with
  | zero => rw [Nat.zero_add, logDerivIdealIter_zero]
  | succ r ih => rw [Nat.succ_add, logDerivIdealIter_succ, logDerivIdealIter_succ, ih]

theorem le_logDerivIdealIter (P : Ideal S) (r : ℕ) (J : Ideal S) :
    J ≤ logDerivIdealIter k P r J := by
  induction r with
  | zero => exact (logDerivIdealIter_zero k P J).ge
  | succ r ih =>
      rw [logDerivIdealIter_succ]
      exact ih.trans (le_logDerivIdeal k P _)

theorem logDerivIdealIter_mono (P : Ideal S) (r : ℕ) :
    Monotone (logDerivIdealIter k P r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [logDerivIdealIter_zero, logDerivIdealIter_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [logDerivIdealIter_succ, logDerivIdealIter_succ]
      exact logDerivIdeal_mono k P (ih h)

theorem logDerivIdealIter_le_of_le (P : Ideal S) {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    logDerivIdealIter k P r J ≤ logDerivIdealIter k P r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, logDerivIdealIter_add]
  exact le_logDerivIdealIter k P d _

theorem logDerivIdealIter_le_succ (P : Ideal S) (r : ℕ) (J : Ideal S) :
    logDerivIdealIter k P r J ≤ logDerivIdealIter k P (r + 1) J := by
  rw [logDerivIdealIter_succ]
  exact le_logDerivIdeal k P _

theorem logDerivIdealIter_top_base (r : ℕ) (J : Ideal S) :
    logDerivIdealIter k (⊤ : Ideal S) r J = derivIdealIter k r J := by
  induction r with
  | zero => rw [logDerivIdealIter_zero, derivIdealIter_zero]
  | succ r ih =>
      rw [logDerivIdealIter_succ, derivIdealIter_succ, ih, logDerivIdeal_top_base]

theorem logDerivIdealIter_le_derivIdealIter (P : Ideal S) (r : ℕ) (J : Ideal S) :
    logDerivIdealIter k P r J ≤ derivIdealIter k r J := by
  induction r with
  | zero => rw [logDerivIdealIter_zero, derivIdealIter_zero]
  | succ r ih =>
      rw [logDerivIdealIter_succ, derivIdealIter_succ]
      exact (logDerivIdeal_le_derivIdeal k P _).trans (derivIdeal_mono k ih)

theorem logDerivIdealIter_iSup_le {ι : Sort*} (P : Ideal S) (r : ℕ) (J : ι → Ideal S) :
    logDerivIdealIter k P r (⨆ i, J i) ≤ ⨆ i, logDerivIdealIter k P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [logDerivIdealIter_succ]
      refine le_trans (logDerivIdeal_mono k P ih) ?_
      refine le_trans (logDerivIdeal_iSup_le k P fun i => logDerivIdealIter k P r (J i)) ?_
      exact iSup_mono fun i => le_of_eq (logDerivIdealIter_succ k P r (J i)).symm

end Hironaka
