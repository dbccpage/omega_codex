import Gln.GaussianModel.Ramanujan.Module.Symmetric.DescentBasis

noncomputable section

namespace FormsAsCovers.Hall.Angles.OnLines

open RamanujanBound.Symmetric Finset

variable {r : ℕ} [NeZero r] {e : Fin r → ℤ}

theorem tie_le_tie {i k : Fin r} : invIndexAddThree i ≤ invIndexAddThree k ↔ k ≤ i := by rw [invIndexAddThree, invIndexAddThree, inv_le_inv₀ (by positivity) (by positivity)]; simp

variable (r) in
def stair : RamanujanBound.Symmetric.Descent (1 : Fin r → ℤ) where
  deg := r
  exp := Finsupp.equivFunOnFinite.symm fun s => if s.2 = 1 then s.1 else r - 1 - s.1
  valid i := by simp; omega
  mem := by simp
  reduced j c h := by
    have t := top_top (e := 1) (d := c) j
    have u (i) := congr($h (i, 1))
    have v (i) := congr($h (i, 0))
    simp [lead] at u v
    generalize top 1 c j = S at *
    have out (n) (l : n < r) : ⟨n, l⟩ ∉ S := by
      induction n with
      | zero => exact fun m => by have := u ⟨0, l⟩; rw [ite_eq_left m] at this; simp at this
      | succ n ih =>
        refine fun m => (t _ m _ (ih (by omega))).not_ge (add_le_add (Int.cast_le.2 ?_) (tie_le_tie.2 (by simp)))
        have a := u ⟨n, by omega⟩; have b := u ⟨n + 1, l⟩
        simp [m, ih] at a b ⊢; omega
    have l := Nat.sub_one_lt (NeZero.ne r)
    simpa [out] using v ⟨_, l⟩

theorem eq_stair (he : ∀ i, e i = 0 ∨ e i = 1) (b : RamanujanBound.Symmetric.Descent e) (h : b.deg = r) : e = 1 ∧ b.exp = (stair r).exp := by
  obtain ⟨_, d, v, b, _⟩ := b
  subst h
  obtain ⟨L, hL⟩ : ∃ L : Fin r → ℤ, ∀ i, L i = d (i, 1) + e i := ⟨_, fun _ => rfl⟩
  have gap (c : ℤ) (l : c < r) (p : ∀ i, c < L i → 0 < d (i, 1)) : ∃ i k, L i = c + 1 ∧ L k = c ∧ e k ≤ e i ∧ (e k = e i → k ≤ i) := by
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin r), ∀ i, i ∈ S ↔ c < L i := ⟨univ.filter fun i => c < L i, by simp⟩
    have le : term S ≤ d := fun ⟨i, b⟩ => by
      have := v i; have := hL i; have := p i; have := hS i
      fin_cases b <;> simp <;> grind
    obtain ⟨a, rfl⟩ := le_iff_exists_add'.1 le
    have : ¬ Top e a S := fun t => b ⟨#S, by simpa using card_le_univ S⟩ a (by rw [lead, (top_top _).unique t (card_top _)])
    simp only [RamanujanBound.Symmetric.Top, not_forall, not_lt] at this
    obtain ⟨i, hi, k, hk, h⟩ := this
    have := le_of_height_le h; have p := hL i; have q := hL k; have := he i; have := he k
    simp [hi, hk] at p q
    rw [hS] at hi hk
    refine ⟨i, k, by omega, by omega, by omega, fun _ => tie_le_tie.1 ?_⟩
    rwa [height, height, show 2 * a (i, 1) + e i = 2 * a (k, 1) + e k by omega, add_le_add_iff_left] at h
  have step (c) (p : 0 < c) (l) := gap c l fun i _ => by have := hL i; have := he i; omega
  have onto : Ioc 0 (r : ℤ) = univ.image L := eq_of_subset_of_card_le (fun c m => by
    simp only [mem_Ioc, mem_image, mem_univ, true_and] at m ⊢
    by_contra! n
    obtain ⟨i, -, h, -⟩ := gap (c - 1) (by omega) fun i _ => by have := hL i; have := he i; have := n i; omega
    exact n i (by omega)) (card_image_le.trans (by simp))
  have inj : L.Injective := by simpa using injOn_of_card_image_eq (s := univ) (f := L) (by simp [← onto])
  have mem (i) : 0 < L i ∧ L i ≤ r := mem_Ioc.1 (by simp [onto])
  have up (n : ℕ) (i) (h : L i = n + 1) : e i = 1 ∧ n ≤ i := by
    induction n generalizing i with
    | zero =>
      refine ⟨by_contra fun z => ?_, by simp⟩
      obtain ⟨-, k, -, h, -⟩ := gap 0 (by have := i.2; omega) fun k _ => by
        have := hL k; have := he k; have := @inj k i; grind
      exact (mem k).1.ne' h
    | succ n ih =>
      obtain ⟨j, k, p, q, _, _⟩ := step (n + 1) (by omega) (by have := mem i; omega)
      obtain rfl := @inj j i (by omega)
      have := ih k q; have := he j; have : k ≠ j := by rintro rfl; omega
      omega
  have up' (i) := up (L i - 1).toNat i (by have := mem i; omega)
  have eq (i : Fin r) : L i = i + 1 := by
    induction i using WellFoundedLT.induction with | _ i ih
    have := up' i; have := mem i
    by_contra n
    have l : (⟨(L i - 1).toNat, by omega⟩ : Fin r) < i := Fin.mk_lt_of_lt_val (by omega)
    exact l.ne (inj ((ih _ l).trans (by simp only; omega)))
  refine ⟨funext fun i => (up' i).1, Finsupp.ext fun ⟨i, k⟩ => ?_⟩
  have := v i; have := hL i; have := eq i; have := (up' i).1
  fin_cases k <;> simp [stair] <;> omega

end FormsAsCovers.Hall.Angles.OnLines
