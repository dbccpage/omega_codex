import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Tao \(S_6\) collar arithmetic and the exterior-\(K_6\) coloring obstruction

The Rust certificate `tao_collar::certify_krawczyk_ball` recomputes a left
inverse \(Y_{\mathrm{alg}}\) of the algebraic Jacobian over \(\mathbb{Q}(\sqrt{3})\)
and checks \(Y_{\mathrm{alg}} J = I\). On the canonical exponent matrix that
computation returns \(\|Y_{\mathrm{alg}}\|_\infty \le 683/168\).

The Lipschitz comparison on the dephased box of radius \(1/1000\) is
\(\kappa \le 40 \pi \|Y_{\mathrm{alg}}\|_\infty / 1000\). With \(\pi < 22/7\)
this file proves \(\kappa \le 7513/14700 < 1\). With \(\pi > 333/106\) the same
bound gives a defect slope above \(1/2\): the infinity norm of the thirty real
orthogonality residuals grows at least half as fast as the phase distance.

A proper coloring by five colors cannot embed \(K_6\). The five atlas rows do
not supply a colored graph, so this obstruction is not applied to them here.
-/

namespace MUB.TaoS6Collar

/-- \(\sqrt{3} < 97/56\), because \(97^2 = 3 \cdot 56^2 + 1\). -/
theorem sqrt3_witness :
    (97 : ℤ) ^ 2 = 3 * (56 : ℤ) ^ 2 + 1 := by
  norm_num

theorem sqrt3_lt_97_over_56 :
    Real.sqrt 3 < ((97 : ℚ) / 56 : ℝ) :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

/-- Elementary contraction constant at radius `1/1000` and norm `683/168`. -/
theorem kappa_elementary :
    (40 : ℚ) * (22 / 7) * (683 / 168) * (1 / 1000) = 7513 / 14700 := by
  norm_num

theorem kappa_elementary_lt_one :
    (7513 : ℚ) / 14700 < 1 := by
  norm_num

/-- Defect slope from `π > 333/106` and the elementary contraction constant. -/
theorem defect_slope_above_half :
    (1 - (7513 : ℚ) / 14700) * 2 * (333 / 106) / (683 / 168) > 1 / 2 := by
  norm_num

theorem collar_radius_positive :
    0 < (1 : ℚ) / 1000 := by
  norm_num

/-- Six vertices cannot be properly colored by five colors when every pair is an edge. -/
theorem k6_not_properly_five_colored
    (color : Fin 6 → Fin 5)
    (proper : ∀ i j : Fin 6, i ≠ j → color i ≠ color j) : False := by
  have injective_color : Function.Injective color := by
    intro i j h_eq
    by_cases h : i = j
    · exact h
    · exact absurd h_eq (proper i j h)
  have card_le : Fintype.card (Fin 6) ≤ Fintype.card (Fin 5) :=
    Fintype.card_le_of_injective color injective_color
  simp [Fintype.card_fin] at card_le

/-- A proper 5-coloring of `edge` admits no embedded `K_6`. -/
theorem proper_five_coloring_excludes_k6
    {n : ℕ} (edge : Fin n → Fin n → Prop) (color : Fin n → Fin 5)
    (proper : ∀ i j : Fin n, i ≠ j → edge i j → color i ≠ color j)
    (embed : Fin 6 → Fin n)
    (embed_injective : Function.Injective embed)
    (clique : ∀ i j : Fin 6, i ≠ j → edge (embed i) (embed j)) : False := by
  refine k6_not_properly_five_colored (fun i => color (embed i)) ?_
  intro i j h_ne h_color
  have h_vertices : embed i ≠ embed j := fun h_eq => h_ne (embed_injective h_eq)
  exact proper (embed i) (embed j) h_vertices (clique i j h_ne) h_color

#print axioms sqrt3_witness
#print axioms sqrt3_lt_97_over_56
#print axioms kappa_elementary
#print axioms kappa_elementary_lt_one
#print axioms defect_slope_above_half
#print axioms collar_radius_positive
#print axioms k6_not_properly_five_colored
#print axioms proper_five_coloring_excludes_k6

end MUB.TaoS6Collar
