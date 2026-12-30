import Gln.ForMathlib.Convex.Bounded
import Gln.ForMathlib.ValuedLattice.Basic

open Set

theorem Set.mem_uIcc_of_apply {α β : Type*} [Lattice α] [Lattice β] {e : α → β}
    (le_iff : ∀ {a b}, e a ≤ e b ↔ a ≤ b) {x y z : α} (mem : e z ∈ uIcc (e x) (e y)) :
    z ∈ uIcc x y :=
  have mono : Monotone e := fun _ _ => le_iff.2
  ⟨le_iff.1 ((mono.map_inf_le x y).trans mem.1), le_iff.1 (mem.2.trans (mono.le_map_sup x y))⟩

namespace MetricLattice

variable {L E : Type*} [Lattice L] [MetricLattice L] [AddCommGroup E] [Module ℝ E] {u : E → L}
  {h : E →ₗ[ℝ] ℝ} (val_eq : ∀ a, val (u a) = h a)
include val_eq

theorem sup_inf_sup_le_of_convexOn
    (convex : ConvexOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊔ u (a 1) ⊔ (u (a 2) ⊔ u (a 3))))
    (b : E) {p q r : E} (mem : r ∈ segment ℝ p q) : (u b ⊔ u p) ⊓ (u b ⊔ u q) ≤ u b ⊔ u r := by
  let w (a : E) := u (b - r + a) ⊔ u a
  let start := ![b - r, 0, b - r, 0]
  have affine (a) : val (w a) = val (w 0) + h a := by
    simpa [w, start] using
      convex.apply_add_eq_of_le_on_line (v := fun _ => a) (M := 0) (by simp [val_eq]) start
  have pairs : ConvexOn ℝ univ fun z : E × E => val (w z.1 ⊔ w z.2) := by
    simpa [start, Function.comp_def] using!
      (convex.translate_right start).comp_linearMap (.pi ![.fst .., .fst .., .snd .., .snd ..])
  obtain ⟨θ, θ', hθ, hθ', sum, eq⟩ := mem
  have left : val (w r ⊔ w p) ≤ θ * val (w p) + θ' * val (w q ⊔ w p) := by
    simpa [eq, ← add_smul, sum] using pairs.2 (mem_univ (p, p)) (mem_univ (q, p)) hθ hθ' sum
  have right : val (w q ⊔ w r) ≤ θ * val (w q ⊔ w p) + θ' * val (w q) := by
    simpa [eq, ← add_smul, sum] using pairs.2 (mem_univ (q, p)) (mem_univ (q, q)) hθ hθ' sum
  have mean : θ * val (w p) + θ' * val (w q) = val (w r) := by
    have linear : θ * h p + θ' * h q = h r := by simp [← eq]
    linear_combination θ * affine p + θ' * affine q - affine r + linear + val (w 0) * sum
  have join : val (w q ⊔ w p) ≤ val (w r ⊔ w p ⊔ (w q ⊔ w r)) := val_mono (by order)
  have meet : val ((w r ⊔ w p) ⊓ (w q ⊔ w r)) ≤ val (w r) := by
    linear_combination val_sup_add_val_inf (w r ⊔ w p) (w q ⊔ w r) + left + right + join + mean +
      val (w q ⊔ w p) * sum
  have middle : w r = u b ⊔ u r := by simp [w]
  calc _ ≤ (w r ⊔ w p) ⊓ (w q ⊔ w r) := by
        simp only [middle, w]
        order
    _ = w r := (eq_of_le_of_val_le (le_inf le_sup_left le_sup_right) meet).symm
    _ = _ := middle

theorem inf_le_inf_sup_inf_of_concaveOn
    (concave : ConcaveOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊓ u (a 1) ⊓ (u (a 2) ⊓ u (a 3))))
    (b : E) {p q r : E} (mem : r ∈ segment ℝ p q) : u b ⊓ u r ≤ u b ⊓ u p ⊔ u b ⊓ u q :=
  sup_inf_sup_le_of_convexOn (L := Lᵒᵈ) (h := -h) (congrArg Neg.neg <| val_eq ·) concave.neg b mem

end MetricLattice
