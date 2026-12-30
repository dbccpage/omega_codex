import Gln.GaussianModel.Cohomology.Classes.Product.ExternalProduct
import Gln.GaussianModel.Cohomology.Variety.Smooth

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Filter

variable {k : Type} [Field k] {W X Y Z : Variety k} [W.Projective] [X.Projective] [Y.Projective] [Z.Projective] [W.IsSmooth] [X.IsSmooth] {R S T N N' M : Type}
  [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring T] [Algebra k T] [Norm T] [Neumann T]
  [Ring N] [Algebra k N] [Norm N] [Neumann N] [Ring N'] [Algebra k N'] [Norm N'] [Neumann N'] [Ring M] [Algebra k M] [Norm M] [Neumann M]
  (P : Pairing k R S N) (f : Map Y X) [f.Linear]

theorem eventually_cap_cl : ∀ᶠ d in atTop, ∀ (R S N : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S]
    [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k R S N) (E : X.Rep R) (F : Y.Rep S), E.Syzygy d → F.IsSheaf →
      (P.product (E.pull f) F).IsSheaf ∧ cap P f E.cl F.cl = (P.product (E.pull f) F).cl := by
  filter_upwards [eventually_pull_box_cl f (.id Y) fun _ _ _ h => .of_injective (Map.pullLin_injective _ (.of_bijective Function.bijective_id) h)]
    with d h R S N _ _ _ _ _ _ _ _ _ _ _ _ P E F s t
  have l := P.product_congr (.refl (E.pull f)) (Pairing.like_pull_self F)
  exact (h R S N P E F s t).imp l.isSheaf (·.trans l.cl)

theorem exists_norm_cap_le : ∃ C ≥ (0 : ℝ), ∀ (R S N : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S]
    [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k R S N) (x : ClassSpace X R) (y : ClassSpace Y S), ‖cap P f x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨A, A0, a⟩ := exists_norm_pull_le (f.pair (.id Y))
  obtain ⟨B, B0, b⟩ := exists_norm_box_le X Y
  exact ⟨A * B, mul_nonneg A0 B0, fun R S N _ _ _ _ _ _ _ _ _ _ _ _ P x y => by grw [cap_def, a, b]; simp only [mul_assoc, le_refl]⟩

theorem cap_one (x : ClassSpace X R) : cap P f x 1 = pull f (map P.left x) := by rw [cap_def, box_one, pull_pull, Map.fst_pair]
theorem one_cap (y : ClassSpace Y S) : cap P f 1 y = map P.right y := by rw [cap_def, one_box, pull_pull, Map.snd_pair, pull_id]
theorem cap_twist (g : Y.G) (x : ClassSpace X R) (y : ClassSpace Y S) : cap P f x (twist g y) = twist g (cap P f x y) := by
  have e := twist_box P 0 g x y
  rw [twist_zero] at e
  rw [cap_def, cap_def, ← e]; exact (pull_twist ..).trans (congrArg (twist · _) (by simp : f.deg 0 + g = g))
theorem twist_cap (g : X.G) (x : ClassSpace X R) (y : ClassSpace Y S) : cap P f (twist g x) y = twist (f.deg g) (cap P f x y) := by
  have e := twist_box P g 0 x y
  rw [twist_zero] at e
  rw [cap_def, cap_def, ← e]; exact (pull_twist ..).trans (congrArg (twist · _) (add_zero (f.deg g)))
theorem map_cap (φ : N →ₐ[k] M) (x : ClassSpace X R) (y : ClassSpace Y S) : map φ (cap P f x y) = cap (P.map φ) f x y := by
  rw [cap_def, cap_def, map_pull, map_box]
theorem cap_map (φ : T →ₐ[k] R) (ψ : M →ₐ[k] S) (x : ClassSpace X T) (y : ClassSpace Y M) : cap P f (map φ x) (map ψ y) = cap (P.comap φ ψ) f x y := by
  rw [cap_def, cap_def, box_map]
theorem cap_pull (g : Map X W) [g.Linear] (x : ClassSpace W R) (y : ClassSpace Y S) : cap P f (pull g x) y = cap P (g.comp f) x y := by
  have e := pull_box_left P g x y
  simp [cap_def, ← e, Map.prodMap]
theorem pull_cap (g : Map Z Y) [g.Linear] [g.FiniteTor] (x : ClassSpace X R) (y : ClassSpace Y S) : pull g (cap P f x y) = cap P (f.comp g) x (pull g y) := by
  have e := pull_box P (.id X) g x y
  rw [pull_id] at e
  simp [cap_def, ← e, Map.prodMap]
theorem push_cap (g : Map Z Y) [g.Linear] (x : ClassSpace X R) (z : ClassSpace Z S) : push g (cap P (f.comp g) x z) = cap P f x (push g z) := by
  rw [cap_def, cap_def, ← pull_graph_push, push_box, push_id]
theorem cap_comm (x : ClassSpace X R) (y : ClassSpace X S) : cap P (.id X) x y = cap P.symm (.id X) y x := by simp [cap_def, ← box_comm P]

theorem cap_assoc (Q : Pairing k N T M) (P' : Pairing k S T N') (Q' : Pairing k R N' M) (a : Q.left.comp P.left = Q'.left)
    (b : Q.left.comp P.right = Q'.right.comp P'.left) (c : Q.right = Q'.right.comp P'.right) (x : ClassSpace X R) (y : ClassSpace X S) (z : ClassSpace Y T) :
    cap Q f (cap P (.id X) x y) z = cap Q' f x (cap P' f y z) := by
  have e := pull_box Q' (.id X) (f.pair (.id Y)) x (box P' y z)
  rw [pull_id] at e
  have : (((X.fst X).comp ((X.prod X).fst Y)).pair ((X.snd X).prodMap (.id Y))).FiniteTor := inferInstance
  rw [cap_def, cap_def, cap_def, cap_def, ← e, ← pull_box_left, box_assoc P Q P' Q' a b c, pull_pull, pull_pull, pull_pull]
  simp [Map.prodMap]

end GaussianCohomology.ClassSpace
