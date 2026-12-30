import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open QuaternionForms Submodule Finset
open scoped ENNReal

variable {R N N' : Type} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

section

variable {G : Gauge R} {X Y Z : Submodule R N}

theorem null_mono (h : G X Y = 0) (l : Y ≤ Z) : G X Z = 0 := G.zero_trans h (G.eq_zero l)

theorem null_sup (h : G X Z = 0) (k : G Y Z = 0) : G (X ⊔ Y) Z = 0 := by simpa [h, k] using G.sup_le_add X Y Z

theorem null_map (h : G X Y = 0) (f : N →ₗ[R] N') : G (X.map f) (Y.map f) = 0 := by simpa [h] using G.map_le f X Y

theorem le_of_null (h : G X Y = 0) : G X Z ≤ G Y Z := by simpa [h] using G.triangle X Y Z

theorem gauge_sup_le (h : Y ≤ Z) : G (X ⊔ Y) Z ≤ G X Z := by simpa [G.eq_zero h] using G.sup_le_add X Y Z

theorem gauge_iSup_le {ι : Type} {X : ι → Submodule R N} {r} (h : ∀ s : Finset ι, G (s.sup X) Y ≤ r) : G (⨆ i, X i) Y ≤ r := by
  classical
  have m : Monotone fun s : Finset ι => s.sup X := fun _ _ => Finset.sup_mono
  exact (G.mono_left (iSup_le fun i => le_iSup_of_le {i} (by simp))).trans ((G.iSup_left m.directed_le Y).trans_le (iSup_le h))

theorem sum_inf_chain {Q : ℕ → Submodule R N} (h : Antitone Q) (l : X ≤ Q 0) (n) : ∑ j ∈ range n, G (X ⊓ Q j) (Q (j + 1)) = G X (Q n) := by
  induction n with
  | zero => exact (G.eq_zero l).symm
  | succ n k => rw [sum_range_succ, k, ← G.inf_right, inf_of_le_right (h n.le_succ)]

theorem map_pow_le {f : Module.End R N} (h : X.map f ≤ X) : Antitone fun n : ℕ => X.map (f ^ n) :=
  antitone_nat_of_succ_le fun n => by grw [pow_succ, Module.End.mul_eq_comp, map_comp, h]

theorem map_comm {f g : Module.End R N} (h : Commute f g) : (X.map g).map f = (X.map f).map g := by rw [← map_comp, ← map_comp]; exact congrArg (X.map ·) h.eq

end

variable (G : Gauge R) (c : Module.End R N) {Y Z Z' : Submodule R N}

def cone (Z Z' : Submodule R N) : ℝ≥0∞ := G Z (Z.map c ⊔ Z')

variable {c}

theorem cone_mono (l : Z ≤ Y) (y : Y.map c ≤ Y) (z : Z.map c ≤ Z) (z' : Z'.map c ≤ Z') (fin : G Y Z' ≠ ∞) : cone G c Z Z' ≤ cone G c Y Z' := by
  have key {Z} (l : Z ≤ Y) (z : Z.map c ≤ Z) : cone G c Z Z' = G (Z ⊓ Z'.comap c) Z' := (ENNReal.add_right_inj (ne_top_of_le_ne_top fin (G.mono_left (z.trans l)))).1 <| by
    rw [G.map_add_comap c (map_le_iff_le_comap.1 z'), cone, ← G.sup_left, sup_of_le_right z]
  grw [key l z, key le_rfl y, l]

variable {P Q : ℕ → Submodule R N} (up : Monotone P) (down : Antitone Q) (p : ∀ i, (P i).map c ≤ P i) (q : ∀ j, (Q j).map c ≤ Q j) (fin : ∀ i j, G (Q i) (Q j) ≠ ∞)
include up down p q fin

theorem sum_diagonal_le (r : ℕ) : ∑ i ∈ range r, cone G c (P (i + 1) ⊓ Q i) (P i ⊔ Q (i + 1)) ≤ cone G c (Q 0) (Q r) := by
  have keeps (i) : (P i ⊓ Q 0).map c ≤ P i ⊓ Q 0 := (map_inf_le _).trans (inf_le_inf (p i) (q 0))
  refine le_trans ?_ (cone_mono G inf_le_right (q 0) (keeps r) (q r) (fin _ _))
  induction r with
  | zero => simp
  | succ r h =>
    grw [sum_range_succ, h, ← cone_mono G (Z := P r ⊓ Q 0 ⊔ P (r + 1) ⊓ Q r) (sup_le (inf_le_inf_right _ (up r.le_succ)) (inf_le_inf_left _ (down r.zero_le))) (keeps _)
      ((Submodule.map_sup ..).trans_le (sup_le_sup (keeps r) ((map_inf_le _).trans (inf_le_inf (p _) (q r))))) (q _) (ne_top_of_le_ne_top (fin _ _) (G.mono_left inf_le_right))]
    simp only [cone, G.sup_left, Submodule.map_sup]
    exact add_le_add (G.anti_right (sup_le (sup_le_sup_left ((map_mono inf_le_right).trans (q r)) _) (le_sup_of_le_right (down r.le_succ))))
      (G.anti_right (by grw [keeps]; order))

theorem sum_cells_le {r : ℕ} {b : ℝ≥0∞} (h : ∀ j, cone G c (Q j) (Q (j + r)) ≤ b) (m : ℕ) :
    ∑ i ∈ range r, ∑ j ∈ range m, cone G c (P (i + 1) ⊓ Q j) (P i ⊔ Q (j + 1)) ≤ (m + r) * b := by
  have key (d) := (sum_diagonal_le G (Q := fun j => Q (d + j - r)) up (fun _ _ _ => down (by omega)) p (fun _ => q _) (fun _ _ => fin _ _) r).trans
    ((G.anti_right (sup_le_sup_left (down (by omega)) _)).trans (h _))
  refine le_trans ?_ ((sum_le_card_nsmul (range (m + r)) _ _ fun d _ => key d).trans (by simp))
  rw [sum_comm (s := range (m + r))]
  refine sum_le_sum fun i l => ?_
  rw [Finset.mem_range] at l
  exact sum_le_sum_of_injOn (· + r - i) (fun _ _ _ _ => by grind) (by grind) (fun j _ => by rw [show j + r - i + i - r = j by omega, show j + r - i + (i + 1) - r = j + 1 by omega]) (by simp)

end FormsAsCovers.Summit.Far.Tiles
