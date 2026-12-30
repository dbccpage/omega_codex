import Mathlib

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace TorsionBasisLift

variable {G : Type} [AddCommGroup G] {l : ℕ} {d : ℕ}

def lift (hdiv : ∀ x : G, ∃ y, l • y = x) (e : Fin d → G) (i : Fin d) : ℕ → G
  | 0 => 0
  | 1 => e i
  | (j + 2) => Classical.choose (hdiv (lift hdiv e i (j + 1)))

variable (hdiv : ∀ x : G, ∃ y, l • y = x) (e : Fin d → G)

theorem lift_succ (he : ∀ i, l • e i = 0) (i : Fin d) (j : ℕ) :
    l • lift hdiv e i (j + 1) = lift hdiv e i j := by
  rcases j with _ | j
  · simp [lift, he i]
  · show l • Classical.choose (hdiv (lift hdiv e i (j + 1))) = _
    exact Classical.choose_spec (hdiv _)

theorem lift_pow (he : ∀ i, l • e i = 0) (i : Fin d) (j m : ℕ) :
    l ^ m • lift hdiv e i (j + m) = lift hdiv e i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_nsmul, ← add_assoc, smul_comm, lift_succ hdiv e he, ih]

theorem lift_tors (he : ∀ i, l • e i = 0) (i : Fin d) (j : ℕ) : l ^ j • lift hdiv e i j = 0 := by
  have := lift_pow hdiv e he i 0 j
  rw [zero_add] at this
  rw [this]
  rfl

theorem indep (he : ∀ i, l • e i = 0)
    (hind : ∀ a : Fin d → ℤ, ∑ i, a i • e i = 0 → ∀ i, (l : ℤ) ∣ a i) :
    ∀ (j : ℕ) (a : Fin d → ℤ), ∑ i, a i • lift hdiv e i j = 0 → ∀ i, (l : ℤ) ^ j ∣ a i := by
  intro j
  induction j with
  | zero => intro a _ i; simp
  | succ j ih =>
    intro a ha i
    have h1 : ∑ i, a i • e i = 0 := by
      have := congrArg (fun x => (l ^ j) • x) ha
      simp only [Finset.smul_sum, smul_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm, add_comm j 1, lift_pow hdiv e he i 1 j]
      rfl
    have hl := hind a h1
    choose b hb using hl
    have h2 : ∑ i, b i • lift hdiv e i j = 0 := by
      rw [← ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i, mul_comm, mul_zsmul, ← lift_succ hdiv e he i j]
      norm_cast
    obtain ⟨c, hc⟩ := ih b h2 i
    exact ⟨c, by rw [hb i, hc, pow_succ]; ring⟩

theorem surj (he : ∀ i, l • e i = 0)
    (hind : ∀ a : Fin d → ℤ, ∑ i, a i • e i = 0 → ∀ i, (l : ℤ) ∣ a i) (hl : 0 < l) (j : ℕ)
    (hc : Nat.card {x : G // l ^ j • x = 0} = l ^ (d * j)) (y : G) (hy : l ^ j • y = 0) :
    ∃ a : Fin d → ℕ, (∀ i, a i < l ^ j) ∧ y = ∑ i, a i • lift hdiv e i j := by
  let F : (Fin d → Fin (l ^ j)) → {x : G // l ^ j • x = 0} := fun a =>
    ⟨∑ i, (a i : ℕ) • lift hdiv e i j, by
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_comm, lift_tors hdiv e he i j, smul_zero]⟩
  have hF : Function.Injective F := by
    intro a b hab
    have h0 : ∑ i, (((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)) • lift hdiv e i j = 0 := by
      have := congrArg Subtype.val hab
      simp only [F] at this
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul, this, sub_self]
    funext i
    obtain ⟨c, hc⟩ := indep hdiv e he hind j _ h0 i
    apply Fin.ext
    have ha := (a i).2
    have hb := (b i).2
    have : (((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)) = 0 := by
      by_contra hne
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hne hc
      have h1 : ((l : ℤ) ^ j) ≤ |(((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ))| := by
        rw [hc, abs_mul, abs_of_pos (by positivity)]
        have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
        nlinarith [pow_pos (show (0 : ℤ) < l by exact_mod_cast hl) j]
      have h2 : |(((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ))| < (l : ℤ) ^ j := by
        have ha' : ((a i : ℕ) : ℤ) < (l : ℤ) ^ j := by exact_mod_cast (a i).2
        have hb' : ((b i : ℕ) : ℤ) < (l : ℤ) ^ j := by exact_mod_cast (b i).2
        rw [abs_lt]; constructor <;> linarith [((a i : ℕ) : ℤ).le_refl, show (0:ℤ) ≤ ((a i : ℕ) : ℤ) from by positivity, show (0:ℤ) ≤ ((b i : ℕ) : ℤ) from by positivity]
      linarith
    omega
  have hpos : 0 < Nat.card {x : G // l ^ j • x = 0} := by rw [hc]; exact pow_pos hl _
  haveI : Finite {x : G // l ^ j • x = 0} := (Nat.card_pos_iff.1 hpos).2
  have hcard : Nat.card {x : G // l ^ j • x = 0} ≤ Nat.card (Fin d → Fin (l ^ j)) := by
    rw [hc, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← pow_mul, mul_comm]
  obtain ⟨a, ha⟩ := (hF.bijective_of_nat_card_le hcard).2 ⟨y, hy⟩
  exact ⟨fun i => a i, fun i => (a i).2, (congrArg Subtype.val ha).symm⟩

end TorsionBasisLift
end G
end PadicSections
