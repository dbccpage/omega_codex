import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat
set_option autoImplicit false
namespace ArtinGaloisProofs.CompleteRingCompactness

variable {A : Type} [CommRing A] (I : ℕ → Ideal A) {ι : Type} [Finite ι]

theorem ph (T : ℕ → Set (ι → A)) (hdec : ∀ n, T (n + 1) ⊆ T n) (hne : ∀ n, (T n).Nonempty) (m : ℕ)
    [Finite (A ⧸ I m)] : ∃ w : ι → A, ∀ n, ∃ w' ∈ T n, ∀ k, w' k - w k ∈ I m := by
  choose f hf using hne
  have hanti : Antitone T := antitone_nat_of_succ_le hdec
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun n => fun k => Ideal.Quotient.mk (I m) (f n k))
  have hs := Set.infinite_coe_iff.mp hc
  obtain ⟨n0, hn0⟩ := hs.nonempty
  refine ⟨f n0, fun n => ?_⟩
  obtain ⟨n1, hn1, hle⟩ := hs.exists_gt n
  refine ⟨f n1, hanti hle.le (hf n1), fun k => ?_⟩
  have h1 : (fun k => Ideal.Quotient.mk (I m) (f n1 k)) = c := hn1
  have h0 : (fun k => Ideal.Quotient.mk (I m) (f n0 k)) = c := hn0
  have := congrFun (h1.trans h0.symm) k
  exact Ideal.Quotient.eq.mp this

theorem lim_pt (hmono : ∀ m, I (m + 1) ≤ I m) (hfin : ∀ m, Finite (A ⧸ I m))
    (hcomp : ∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)
    (S : ℕ → Set (ι → A)) (hcl : ∀ m w w', w ∈ S m → (∀ k, w' k - w k ∈ I m) → w' ∈ S m)
    (hdec : ∀ m, S (m + 1) ⊆ S m) (hne : ∀ m, (S m).Nonempty) : ∃ w, ∀ m, w ∈ S m := by
  have hanti : Antitone S := antitone_nat_of_succ_le hdec
  let E : ℕ → (ι → A) → Prop := fun m w => ∀ n, ∃ w' ∈ S (n + m), ∀ k, w' k - w k ∈ I m
  have hext : ∀ m w, E m w → ∃ w', E (m + 1) w' ∧ ∀ k, w' k - w k ∈ I m := by
    intro m w hw
    have := hfin (m + 1)
    let T : ℕ → Set (ι → A) := fun n => {v | v ∈ S (n + (m + 1)) ∧ ∀ k, v k - w k ∈ I m}
    have hTd : ∀ n, T (n + 1) ⊆ T n := fun n v hv => ⟨hanti (by omega) hv.1, hv.2⟩
    have hTn : ∀ n, (T n).Nonempty := by
      intro n
      obtain ⟨v, hv, hvk⟩ := hw (n + 1)
      exact ⟨v, by rw [show n + (m + 1) = n + 1 + m by omega]; exact hv, hvk⟩
    obtain ⟨w', hw'⟩ := ph I T hTd hTn (m + 1)
    refine ⟨w', fun n => ?_, fun k => ?_⟩
    · obtain ⟨v, hv, hvk⟩ := hw' n
      exact ⟨v, hv.1, hvk⟩
    · obtain ⟨v, hv, hvk⟩ := hw' 0
      have h1 := hmono m (hvk k)
      have h2 := hv.2 k
      have : w' k - w k = (v k - w k) - (v k - w' k) := by ring
      rw [this]
      exact (I m).sub_mem h2 h1
  have h0 : ∃ w, E 0 w := by
    have := hfin 0
    obtain ⟨w, hw⟩ := ph I S hdec hne 0
    exact ⟨w, fun n => by simpa using hw n⟩
  let seq : ∀ m, {w // E m w} := fun m => Nat.rec ⟨h0.choose, h0.choose_spec⟩
    (fun m x => ⟨(hext m x.1 x.2).choose, (hext m x.1 x.2).choose_spec.1⟩) m
  have hstep : ∀ m k, (seq (m + 1)).1 k - (seq m).1 k ∈ I m := fun m k =>
    (hext m (seq m).1 (seq m).2).choose_spec.2 k
  choose a ha using fun k => hcomp (fun m => (seq m).1 k) (fun m => hstep m k)
  refine ⟨a, fun m => ?_⟩
  obtain ⟨v, hv, hvk⟩ := (seq m).2 0
  rw [zero_add] at hv
  exact hcl m v a hv (fun k => by
    have : a k - v k = (a k - (seq m).1 k) - (v k - (seq m).1 k) := by ring
    rw [this]; exact (I m).sub_mem (ha k m) (hvk k))

end ArtinGaloisProofs.CompleteRingCompactness
