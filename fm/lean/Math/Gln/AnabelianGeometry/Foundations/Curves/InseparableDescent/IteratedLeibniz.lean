import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.DualDerivations

noncomputable section

open Classical

namespace PadicSections.G.IteratedLeibnizRule

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset Finset

theorem leib {A : Type} [CommRing A] (d : A →+ A) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (n : ℕ) (a b : A) :
    d^[n] (a * b) = ∑ ij ∈ antidiagonal n, (n.choose ij.1 : A) * (d^[ij.1] a * d^[ij.2] b) := by
  have h1 : d 1 = 0 := by
    have := hd 1 1
    simp only [mul_one, one_mul] at this
    exact left_eq_add.1 this
  have hnat : ∀ m : ℕ, d (m : A) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, map_add, ih, h1, add_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      sum_antidiagonal_choose_succ_mul (fun i j => d^[i] a * d^[j] b) n, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    have hs := mem_antidiagonal.1 hij
    rw [hd, hd, hnat, ← Nat.choose_symm_of_eq_add hs.symm]
    simp only [Function.iterate_succ_apply']
    ring

theorem derivationPthIterate_holds : DerivationPthIterate := by
  intro R _ p hp hc S δ h
  let d : S →+ S :=
    { toFun := fun a => ⟨δ a, (h a a.2 a a.2).1⟩
      map_zero' := Subtype.ext (derOn_zero h)
      map_add' := fun a b => Subtype.ext (h a a.2 b b.2).2.1 }
  have hd : ∀ a b : S, d (a * b) = a * d b + b * d a := fun a b => Subtype.ext (h a a.2 b b.2).2.2
  have hco : ∀ (n : ℕ) (a : S), ((d^[n] a : S) : R) = δ^[n] a := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  intro a ha b hb
  refine ⟨?_, ?_, ?_⟩
  · rw [← hco p ⟨a, ha⟩]; exact (d^[p] _).2
  · calc δ^[p] (a + b) = ((d^[p] (⟨a, ha⟩ + ⟨b, hb⟩) : S) : R) := (hco p (⟨a, ha⟩ + ⟨b, hb⟩)).symm
      _ = δ^[p] a + δ^[p] b := by
        rw [iterate_map_add, Subfield.coe_add, hco, hco]
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
    have hz : ∀ i, i < m → ((m + 1).choose (i + 1) : S) = 0 := by
      intro i hi
      apply Subtype.ext
      rw [show (((m + 1).choose (i + 1) : S) : R) = ((m + 1).choose (i + 1) : R) from
        map_natCast S.subtype _, ZeroMemClass.coe_zero]
      exact (CharP.cast_eq_zero_iff R (m + 1) _).2 (hp.dvd_choose_self (by omega) (by omega))
    calc δ^[m + 1] (a * b) = ((d^[m + 1] (⟨a, ha⟩ * ⟨b, hb⟩) : S) : R) := (hco (m + 1) (⟨a, ha⟩ * ⟨b, hb⟩)).symm
      _ = ((∑ ij ∈ antidiagonal (m + 1), ((m + 1).choose ij.1 : S) *
            (d^[ij.1] ⟨a, ha⟩ * d^[ij.2] ⟨b, hb⟩) : S) : R) := by rw [leib d hd]
      _ = a * δ^[m + 1] b + b * δ^[m + 1] a := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ']
        rw [sum_eq_zero (fun i hi => by rw [hz i (mem_range.1 hi), zero_mul])]
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
          Nat.sub_zero, Function.iterate_zero, id, zero_add]
        rw [Subfield.coe_add, Subfield.coe_mul, Subfield.coe_mul, hco, hco]
        ring

end PadicSections.G.IteratedLeibnizRule
