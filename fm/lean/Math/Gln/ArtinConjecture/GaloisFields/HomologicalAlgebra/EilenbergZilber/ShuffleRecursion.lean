import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ComparisonHomotopy
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EilenbergZilber.ShuffleBoundary
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.EilenbergZilberCocycle
variable {V : Type}

def L {W : Type} (m : ℕ) (x : ℕ → W) : List W := List.ofFn fun i : Fin m => x i.val

theorem L_succ {W : Type} (m : ℕ) (x : ℕ → W) : L (m + 1) x = x 0 :: L m (fun n => x (n + 1)) := by
  simp [L, List.ofFn_succ]

theorem L_erase {W : Type} (m k : ℕ) (hk : k ≤ m) (x : ℕ → W) :
    (L (m + 1) x).eraseIdx k = L m (x ∘ ArtinGalois.GaussianPrismHomotopy.sk k) := by
  apply List.ext_getElem
  · simp [L, List.length_eraseIdx]
    omega
  · intro i h1 h2
    rw [List.getElem_eraseIdx]
    simp only [L, List.getElem_ofFn, Function.comp_apply, ArtinGalois.GaussianPrismHomotopy.sk]
    split_ifs <;> rfl

def inv (n : ℕ) (A : Finset ℕ) : ℕ :=
  ((Finset.range n \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card

theorem inv_eq (n : ℕ) (A : Finset ℕ) :
    inv n A = ∑ i ∈ Finset.range n, if i ∈ A then 0 else (A.filter (i < ·)).card := by
  simp only [inv, Finset.card_filter, Finset.sum_product]
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [h]

def sc (A : Finset ℕ) : Finset ℕ := A.map ⟨Nat.succ, Nat.succ_injective⟩

theorem zero_notMem_sc (A : Finset ℕ) : 0 ∉ sc A := by simp [sc]

theorem inv_sc (n : ℕ) (A : Finset ℕ) : inv (n + 1) (sc A) = inv n A + A.card := by
  simp [inv_eq, Finset.sum_range_succ', sc, Finset.filter_map]

theorem inv_succ_insert_zero (n : ℕ) (A : Finset ℕ) : inv (n + 1) (insert 0 (sc A)) = inv n A := by
  simp [inv_eq, Finset.sum_range_succ', sc, Finset.filter_map, Finset.filter_insert]

def pt (A : Finset ℕ) (x' x : ℕ → V) (n : ℕ) : V × V :=
  (x' (A.filter (· < n)).card, x (n - (A.filter (· < n)).card))

def cons {W : Type} (a : W) (w : ℕ → W) : ℕ → W
  | 0 => a
  | n + 1 => w n

theorem pt_insert_zero_eq_cons (A : Finset ℕ) (x' x : ℕ → V) :
    pt (insert 0 (sc A)) x' x = cons (x' 0, x 0) (pt A (fun n => x' (n + 1)) x) := by
  funext m
  rcases m with _ | m
  · simp [pt, cons]
  · simp [pt, cons, Finset.filter_insert, sc, Finset.filter_map]

theorem pt_sc (A : Finset ℕ) (x' x : ℕ → V) :
    pt (sc A) x' x = cons (x' 0, x 0) (pt A x' (fun n => x (n + 1))) := by
  funext m
  rcases m with _ | m
  · simp [pt, cons]
  · have h : (A.filter (· < m)).card ≤ m :=
      (Finset.card_le_card fun a ha => Finset.mem_range.2 (Finset.mem_filter.1 ha).2).trans
        (Finset.card_range m).le
    simp [pt, cons, sc, Finset.filter_map]
    congr 1
    omega

def G (n p : ℕ) (C : (ℕ → V × V) → ℂ) (x' x : ℕ → V) : ℂ :=
  ∑ A ∈ Finset.powersetCard p (Finset.range n), (-1) ^ inv n A * C (pt A x' x)

theorem shuffleSum_eq_recursion (p p' : ℕ) (C : (ℕ → V × V) → ℂ) (x' x : ℕ → V) :
    ArtinGalois.GaussianPrismHomotopy.shN p p' C x' x = G (p + p') p C x' x := rfl

theorem range_sc (n : ℕ) : Finset.range (n + 1) = insert 0 (sc (Finset.range n)) := by
  ext i
  rcases i with _ | i <;> simp [sc]

theorem G_zero (n : ℕ) (C : (ℕ → V × V) → ℂ) (x' x : ℕ → V) :
    G (n + 1) 0 C x' x = G n 0 (fun w => C (cons (x' 0, x 0) w)) x' (fun i => x (i + 1)) := by
  simp only [G, Finset.powersetCard_zero, Finset.sum_singleton]
  rw [show (∅ : Finset ℕ) = sc ∅ by simp [sc], inv_sc, pt_sc]
  simp [sc]

theorem G_succ (n p : ℕ) (C : (ℕ → V × V) → ℂ) (x' x : ℕ → V) :
    G (n + 1) (p + 1) C x' x =
      G n p (fun w => C (cons (x' 0, x 0) w)) (fun i => x' (i + 1)) x
      + (-1) ^ (p + 1) * G n (p + 1) (fun w => C (cons (x' 0, x 0) w)) x' (fun i => x (i + 1)) := by
  simp only [G]
  rw [range_sc, Finset.powersetCard_succ_insert (zero_notMem_sc _), Finset.sum_union]
  · rw [sc, Finset.powersetCard_map, Finset.powersetCard_map, Finset.sum_map, Finset.sum_image, Finset.sum_map,
      Finset.mul_sum, add_comm]
    · congr 1
      · refine Finset.sum_congr rfl fun A _ => ?_
        rw [← inv_succ_insert_zero n A, ← pt_insert_zero_eq_cons]
        rfl
      · refine Finset.sum_congr rfl fun A hA => ?_
        rw [← mul_assoc, ← pow_add, add_comm (p + 1), ← (Finset.mem_powersetCard.1 hA).2, ← inv_sc, ← pt_sc]
        rfl
    · intro A hA B hB h
      simp only [Finset.mem_coe, Finset.mem_map] at hA hB
      obtain ⟨A, _, rfl⟩ := hA
      obtain ⟨B, _, rfl⟩ := hB
      have hA0 := zero_notMem_sc A
      have hB0 := zero_notMem_sc B
      have := congrArg (fun s => Finset.erase s 0) h
      simpa [sc, Finset.mapEmbedding] using this
  · rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hB
    exact zero_notMem_sc _ ((Finset.mem_powersetCard.1 hA).1 (Finset.mem_insert_self _ _))

theorem G_eq_sh : ∀ (n p p' : ℕ), n = p + p' → ∀ (c : List (V × V) → ℂ) (x' x : ℕ → V),
    G n p (fun w => c (L (n + 1) w)) x' x = ArtinGaloisProofs.EilenbergZilberSlant.sh (L (p + 1) x') (L (p' + 1) x) c := by
  intro n
  induction n with
  | zero =>
    intro p p' h c x' x
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
    simp [G, inv, pt, L, ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left, ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
  | succ n ih =>
    intro p p' h c x' x
    have hc : ∀ w, L (n + 1 + 1) (cons (x' 0, x 0) w) = (x' 0, x 0) :: L (n + 1) w := fun w =>
      L_succ (n + 1) (cons (x' 0, x 0) w)
    rw [L_succ p x', L_succ p' x, ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, ← L_succ p x', ← L_succ p' x,
      if_neg (by simp [L]; omega), zero_add]
    rcases p with _ | p
    · obtain ⟨rfl⟩ : p' = n + 1 := by omega
      rw [G_zero]
      simp only [hc]
      rw [ih 0 n (by omega) (fun l => c ((x' 0, x 0) :: l))]
      simp [L, ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]
    · rw [G_succ]
      simp only [hc]
      rw [ih p p' (by omega) (fun l => c ((x' 0, x 0) :: l))]
      congr 1
      rcases p' with _ | p'
      · rw [G, Finset.powersetCard_eq_empty.2 (by simp; omega), Finset.sum_empty]
        simp [L, ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
      · rw [ih (p + 1) p' (by omega) (fun l => c ((x' 0, x 0) :: l))]
        simp [L, zsmul_eq_mul]

end ArtinGaloisProofs.EilenbergZilberCocycle
