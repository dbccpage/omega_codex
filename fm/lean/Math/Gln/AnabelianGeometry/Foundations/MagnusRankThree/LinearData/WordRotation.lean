import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

section
variable {E R : Type} [DecidableEq E] [Ring R]

theorem mapDomain_cons_apply_cons (x : E) (f : List E →₀ R) (b : E) (m : List E) :
    f.mapDomain (fun l => x :: l) (b :: m) = if b = x then f m else 0 := by
  split_ifs with hb
  · subst hb
    exact Finsupp.mapDomain_apply_of_injective (fun a c h => List.cons_injective h) f m
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨l, hl⟩
    exact hb (List.cons.inj hl).1.symm

theorem mapDomain_concat_apply_concat (x : E) (f : List E →₀ R) (b : E) (m : List E) :
    f.mapDomain (fun l => l ++ [x]) (m ++ [b]) = if b = x then f m else 0 := by
  split_ifs with hb
  · subst hb
    exact Finsupp.mapDomain_apply_of_injective (fun a c h => List.append_cancel_right h) f m
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨l, hl⟩
    have := List.append_inj' hl rfl
    exact hb (List.singleton_inj.1 this.2).symm

theorem apply_append_comm_of_rotate (T : List E → R) (hT : ∀ b m, T (b :: m) = T (m ++ [b])) :
    ∀ u v, T (u ++ v) = T (v ++ u) := by
  intro u
  induction u with
  | nil => intro v; simp
  | cons a u ih =>
    intro v
    rw [List.cons_append, hT, List.append_assoc, ih]
    simp

theorem letter_eq_or_eq_of_commutator_eq (x y : E) (hxy : x ≠ y) (f f' : List E →₀ R)
    (h : f.mapDomain (fun l => x :: l) - f.mapDomain (fun l => l ++ [x]) =
      f'.mapDomain (fun l => y :: l) - f'.mapDomain (fun l => l ++ [y])) :
    ∀ m ∈ f.support, ∀ a ∈ m, a = x ∨ a = y := by
  have h2 : f.mapDomain (fun l => x :: l) - f'.mapDomain (fun l => y :: l) =
      f.mapDomain (fun l => l ++ [x]) - f'.mapDomain (fun l => l ++ [y]) :=
    sub_eq_sub_iff_sub_eq_sub.mp h
  let T : List E → R := fun w =>
    (f.mapDomain (fun l => x :: l) - f'.mapDomain (fun l => y :: l)) w
  have hL : ∀ b m, T (b :: m) = (if b = x then f m else 0) - (if b = y then f' m else 0) := by
    intro b m
    show (f.mapDomain (fun l => x :: l) - f'.mapDomain (fun l => y :: l)) (b :: m) = _
    rw [Finsupp.sub_apply, mapDomain_cons_apply_cons, mapDomain_cons_apply_cons]
  have hR : ∀ b m, T (m ++ [b]) = (if b = x then f m else 0) - (if b = y then f' m else 0) := by
    intro b m
    show (f.mapDomain (fun l => x :: l) - f'.mapDomain (fun l => y :: l)) (m ++ [b]) = _
    rw [h2, Finsupp.sub_apply, mapDomain_concat_apply_concat, mapDomain_concat_apply_concat]
  have hrot := apply_append_comm_of_rotate T (fun b m => by rw [hL, hR])
  intro m hm a ha
  by_contra hne
  push_neg at hne
  obtain ⟨m1, m2, rfl⟩ := List.append_of_mem ha
  have e1 : T (x :: (m1 ++ a :: m2)) = f (m1 ++ a :: m2) := by
    rw [hL]; simp [hxy]
  have e2 : T (x :: (m1 ++ a :: m2)) = 0 := by
    have : x :: (m1 ++ a :: m2) = (x :: m1) ++ (a :: m2) := rfl
    rw [this, hrot, List.cons_append, hL]; simp [hne.1, hne.2]
  exact (Finsupp.mem_support_iff.1 hm) (e1.symm.trans e2)

theorem mapDomain_cons_eq_mapDomain_concat (x : E) (f : List E →₀ R) (hf : ∀ m ∈ f.support, ∀ a ∈ m, a = x) :
    f.mapDomain (fun l => x :: l) = f.mapDomain (fun l => l ++ [x]) := by
  have key : ∀ m : List E, (∀ a ∈ m, a = x) → x :: m = m ++ [x] := by
    intro m
    induction m with
    | nil => intro _; rfl
    | cons b m ih =>
      intro hb
      have hbx : b = x := hb b (by simp)
      subst hbx
      rw [List.cons_append, ← ih (fun a ha => hb a (by simp [ha]))]
  exact Finsupp.mapDomain_congr (fun m hm => key m (hf m hm))

end

theorem wordBracket_single {E R : Type} [Ring R] (x : Fin 3 → E) (k : Fin 3) (f : List E →₀ R) :
    wordBracket x (Pi.single k 1) f =
      f.mapDomain (fun l => x k :: l) - f.mapDomain (fun l => l ++ [x k]) := by
  unfold wordBracket
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem eq_zero_of_forall_eq_wordBracket_letter (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g) :
    (∀ d, 2 ≤ d → ∀ h : ModPWordComb p (SL g), M3Homog d h →
      (∀ k : Fin 3, ∃ f : ModPWordComb p (SL g), h = wordBracket (rankThreeLetter g hg) (Pi.single k 1) f) → h = 0) := by
  intro d _ h _ hk
  obtain ⟨f0, h0⟩ := hk 0
  obtain ⟨f1, h1⟩ := hk 1
  obtain ⟨f2, h2⟩ := hk 2
  rw [wordBracket_single] at h0 h1 h2
  have n01 : rankThreeLetter g hg 0 ≠ rankThreeLetter g hg 1 := by simp [rankThreeLetter]
  have n02 : rankThreeLetter g hg 0 ≠ rankThreeLetter g hg 2 := by simp [rankThreeLetter]
  have n12 : rankThreeLetter g hg 1 ≠ rankThreeLetter g hg 2 := by simp [rankThreeLetter]
  have A := letter_eq_or_eq_of_commutator_eq _ _ n01 f0 f1 (h0.symm.trans h1)
  have B := letter_eq_or_eq_of_commutator_eq _ _ n02 f0 f2 (h0.symm.trans h2)
  have C : ∀ m ∈ f0.support, ∀ a ∈ m, a = rankThreeLetter g hg 0 := by
    intro m hm a ha
    rcases A m hm a ha with e | e
    · exact e
    · rcases B m hm a ha with e' | e'
      · exact e'
      · exact absurd (e.symm.trans e') n12
  rw [h0, mapDomain_cons_eq_mapDomain_concat _ f0 C, sub_self]

end MagnusRankThree
end PadicSections
