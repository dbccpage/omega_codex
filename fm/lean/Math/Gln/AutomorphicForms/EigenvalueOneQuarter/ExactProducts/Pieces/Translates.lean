import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.PairDegree
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.ArrayImages
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.FormulaLattices

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f)

theorem val_sup_exchange {L : Type*} [Lattice L] [ValuedLattice L] (z z' o o' : L) :
    val (z ⊔ o') + val (z' ⊔ o) ≤ val (z' ⊔ o') + val (z ⊔ o) + (relVal o o' + relVal z' z) := by
  have first : val (z ⊔ o') ≤ val ((z' ⊔ o') ⊔ (z ⊔ o)) := val_mono (by order)
  have second := relVal_inf_le (z' ⊔ o) (z' ⊔ o') (z ⊔ o)
  have third : relVal (z' ⊔ o) (z' ⊔ o') ≤ relVal o o' := by
    simpa only [sup_comm z'] using relVal_sup_sup_le o o' z'
  have fourth : val ((z' ⊔ o) ⊓ ((z' ⊔ o') ⊓ (z ⊔ o))) ≤ val ((z' ⊔ o') ⊓ (z ⊔ o)) :=
    val_mono inf_le_right
  rw [relVal] at second
  linarith [relVal_sup_sup_le z' z o, val_sup_add_val_inf (z' ⊔ o') (z ⊔ o)]

section Matrices

include hf

theorem convexOn_labelJoin_frame {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight)
    (g : LocalPerm) : ConvexOn ℝ .univ fun a : κ → (Site →₀ ℝ) × ℝ =>
      f v fun i => labelJoin (p i) (frame g (a i)) := by
  obtain ⟨h, b, rfl⟩ := exists_frames p
  choose k hk using fun i => exists_labelJoin_frame (h i) g
  have form (a : κ → (Site →₀ ℝ) × ℝ) : (fun i => labelJoin (frames h b i) (frame g (a i))) =
      frames k fun i => joinCoords (b i, a i) := funext fun i => hk i _ _
  simp only [form]
  refine ⟨convex_univ, fun x _ y _ s t hs ht sum => ?_⟩
  have key := (hf.convexOn hv k).2 (Set.mem_univ fun i => joinCoords (b i, x i))
    (Set.mem_univ fun i => joinCoords (b i, y i)) hs ht sum
  have mean : (s • fun i => joinCoords (b i, x i)) + (t • fun i => joinCoords (b i, y i)) =
      fun i => joinCoords (b i, (s • x + t • y) i) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
      ← add_smul, sum, one_smul]
  rw [mean] at key
  exact key

theorem apply_labelJoin_frame_add {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight)
    (g : LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ) (c : (Site →₀ ℝ) × ℝ) :
    (f v fun i => labelJoin (p i) (frame g (a i + c))) =
      (f v fun i => labelJoin (p i) (frame g (a i))) + card ρ * c.2 := by
  obtain ⟨h, b, rfl⟩ := exists_frames p
  choose k hk using fun i => exists_labelJoin_frame (h i) g
  have form (a : κ → (Site →₀ ℝ) × ℝ) : (fun i => labelJoin (frames h b i) (frame g (a i))) =
      frames k fun i => joinCoords (b i, a i) := funext fun i => hk i _ _
  rw [form a, form fun i => a i + c]
  have sum : (fun i => joinCoords (b i, a i + c)) =
      (fun i => joinCoords (b i, a i)) + fun _ => joinCoords (0, c) := by
    funext i
    simp only [Pi.add_apply, ← map_add, Prod.mk_add_mk, add_zero]
  rw [sum]
  refine apply_frames_add hf hv k _ _ _ fun t => ⟨join 0 (frame g (t • c)).1, fun i => ?_⟩
  rw [← map_smul, Prod.smul_mk, smul_zero, ← hk, frame_origin]
  exact Prod.ext rfl (zero_add _)

end Matrices

def translate (g : LocalPerm) (w : PositivePrimitiveFormula O ProfileWithHeight ι) (a : (Site →₀ ℝ) × ℝ) : hf.place.Sub ι :=
  lat hf (w.relabel (labelJoin · (frame g a)))

section Translates

variable (g : LocalPerm) (w w' : PositivePrimitiveFormula O ProfileWithHeight ι)

open Label in
theorem val_translate_sup [DecidableEq ι] (a b : (Site →₀ ℝ) × ℝ) :
    val (translate hf g w a ⊔ translate hf g w' b) =
      (f (w.mapSup 1 w').rows fun i => labelJoin ((w.mapSup 1 w').label i)
        (frame g (Sum.elim (fun _ => a) (fun _ => b) i))) -
        (f w.eqn w.label + card w.Eqn * a.2 + (f w'.eqn w'.label + card w'.Eqn * b.2)) := by
  rw [translate, translate, ← Sub.mapSup_one, ← lat_mapSup, val_lat]
  refine congrArg₂ (· - ·) (congrArg (f (w.mapSup 1 w').rows)
    (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) ?_
  exact (hf.fromBlocks_eq _ _ w.surjective_eqn w'.surjective_eqn).trans (congrArg₂ (· + ·)
    (apply_labelJoin_const hf w.surjective_eqn w.label (frame g a))
    (apply_labelJoin_const hf w'.surjective_eqn w'.label (frame g b)))

theorem val_translate_sup_add (a b c : (Site →₀ ℝ) × ℝ) :
    val (translate hf g w (a + c) ⊔ translate hf g w' (b + c)) =
      val (translate hf g w a ⊔ translate hf g w' b) + card ι * c.2 := by
  classical
  have key := apply_labelJoin_frame_add hf (w.mapSup 1 w').surjective_rows (w.mapSup 1 w').label g
    (Sum.elim (fun _ => a) fun _ => b) c
  have form : (Sum.elim (fun _ => a + c) fun _ => b + c) =
      fun i : w.Var ⊕ w'.Var => Sum.elim (fun _ => a) (fun _ => b) i + c :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  rw [val_translate_sup, val_translate_sup, form]
  simp only [Fintype.card_sum, Nat.cast_add] at key
  simp only [Prod.snd_add]
  linarith

theorem relVal_translate_add (a b c : (Site →₀ ℝ) × ℝ) :
    relVal (translate hf g w (a + c)) (translate hf g w' (b + c)) =
      relVal (translate hf g w a) (translate hf g w' b) := by
  have self := val_translate_sup_add hf g w' w' b b c
  rw [sup_idem, sup_idem] at self
  rw [relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, val_translate_sup_add, self]
  ring

theorem relVal_translate_nsmul_le (a : (Site →₀ ℝ) × ℝ) (n : ℕ) :
    relVal (translate hf g w ((n : ℝ) • a)) (translate hf g w 0) ≤
      n * relVal (translate hf g w a) (translate hf g w 0) := by
  induction n with
  | zero => simp [relVal]
  | succ n ih =>
    have step := relVal_translate_add hf g w w a 0 ((n : ℝ) • a)
    rw [zero_add] at step
    rw [Nat.cast_succ, add_smul, one_smul, add_comm _ a]
    linarith [relVal_triangle (translate hf g w (a + (n : ℝ) • a)) (translate hf g w ((n : ℝ) • a))
      (translate hf g w 0)]

theorem mul_relVal_translate_le (a : (Site →₀ ℝ) × ℝ) {t : ℝ} (ht : 1 ≤ t) :
    t * relVal (translate hf g w a) (translate hf g w 0) ≤
      relVal (translate hf g w (t • a)) (translate hf g w 0) := by
  classical
  have pos : 0 < t := by linarith
  let pt (x : (Site →₀ ℝ) × ℝ) : w.Var ⊕ w.Var → (Site →₀ ℝ) × ℝ :=
    Sum.elim (fun _ => x) fun _ => 0
  have key := (convexOn_labelJoin_frame hf (w.mapSup 1 w).surjective_rows (w.mapSup 1 w).label g).2
    (Set.mem_univ (pt (t • a))) (Set.mem_univ (pt 0)) (inv_nonneg.2 pos.le)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ ht)) (add_sub_cancel _ _)
  have mean : t⁻¹ • pt (t • a) + (1 - t⁻¹) • pt 0 = pt a :=
    funext (Sum.rec (fun _ => by simp [pt, smul_smul, pos.ne']) fun _ => by simp [pt])
  rw [mean] at key
  have zero := val_translate_sup hf g w w 0 0
  rw [sup_idem] at zero
  rw [relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, val_translate_sup, val_translate_sup, zero]
  replace key := mul_le_mul_of_nonneg_left key pos.le
  simp only [smul_eq_mul, mul_add, ← mul_assoc, mul_sub, mul_inv_cancel₀ pos.ne', pt] at key
  simp only [Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
  linarith

theorem relVal_translate_le (a : (Site →₀ ℝ) × ℝ) :
    relVal (translate hf g w a) (translate hf g w 0) ≤
      relVal (translate hf g w' a) (translate hf g w' 0) := by
  refine le_of_not_gt fun lt => ?_
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.2 lt)
    (relVal (translate hf g w 0) (translate hf g w' 0) +
      relVal (translate hf g w' 0) (translate hf g w 0))
  have low := mul_relVal_translate_le hf g w a (t := (n + 1 : ℕ)) (by simp)
  have up := relVal_translate_nsmul_le hf g w' a (n + 1)
  have same := relVal_translate_add hf g w w' 0 0 (((n + 1 : ℕ) : ℝ) • a)
  rw [zero_add] at same
  generalize ((n + 1 : ℕ) : ℝ) • a = x at low up same
  rw [nsmul_eq_mul] at hn
  push_cast at low up
  linarith [relVal_triangle (translate hf g w x) (translate hf g w' x) (translate hf g w 0),
    relVal_triangle (translate hf g w' x) (translate hf g w' 0) (translate hf g w 0)]

theorem translate_zero : translate hf g w 0 = cp hf 0 (lat hf w) := by
  rw [copy_lat_eq_lat_relabel, translate, frame_origin]
  exact congrArg (fun F => lat hf (w.relabel F))
    (funext fun p => Prod.ext (copy_zero_smul p.1).symm (add_zero p.2))

theorem translate_box [DecidableEq ι] (a : (Site →₀ ℝ) × ℝ) :
    translate hf g (.box (0 : ι → ProfileWithHeight)) a = (cp hf 1 (hf.lattice (frame g a))).pow ι := by
  rw [copy_lattice]
  refine (lat_box hf fun _ : ι => labelJoin 0 (frame g a)).trans (congrArg Sub.box ?_)
  exact funext fun _ => congrArg hf.lattice (Prod.ext (copy_one_smul _).symm (zero_add _))

theorem relVal_translate_le_laplace (tail : Tail 1 f) (a : (Site →₀ ℝ) × ℝ) :
    relVal (translate hf g w a) (translate hf g w 0) ≤ card ι * laplace a := by
  classical
  have join (X Y : hf.place.Sub Unit) : cp hf 1 X ⊔ cp hf 1 Y = cp hf 1 (X ⊔ Y) :=
    (Hom.app_sup _ X Y).symm
  refine (relVal_translate_le hf g w (.box 0) a).trans ?_
  rw [translate_box, translate_box, relVal_pow, relVal_eq_val_sup_sub, join, val_copy₂, val_copy₂,
    hf.val_lattice_sup_lattice, hf.val_lattice, frame_origin, Prod.snd_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left ((tail g a).trans_eq (one_mul _)) (Nat.cast_nonneg _)

end Translates

theorem val_side_add_val_side_neg_le (tail : Tail 1 f) (A : hf.place.Sub ι) (g : LocalPerm)
    (ξ : Site →₀ ℝ) (c : ℝ) :
    val (side hf true (cp hf 0 A) (frame g (ξ, c))) +
        val (side hf true (cp hf 0 A) (frame g (-ξ, c))) ≤
      val (side hf true (cp hf 0 A) (0, 2 * c)) + val (side hf true (cp hf 0 A) 0) +
        2 * card ι * laplace (ξ, -c) := by
  classical
  have cont (p : ProfileWithHeight) : Continuous fun A : hf.place.Sub ι => val (side hf true (cp hf 0 A) p) :=
    continuous_val.comp ((continuous_copy₂ hf 0).sup continuous_const)
  refine (denseRange_lat hf).induction_on A (isClosed_le ((cont _).add (cont _))
    (((cont _).add (cont _)).add continuous_const)) fun w => ?_
  let o : PositivePrimitiveFormula O ProfileWithHeight ι := .box 0
  have form (a) : side hf true (cp hf 0 (lat hf w)) (frame g a) =
      translate hf g w 0 ⊔ translate hf g o a := by
    rw [translate_zero, translate_box]
    rfl
  have even : laplace (-ξ, -c) = laplace (ξ, -c) := by
    have : siteVariance (-ξ) = siteVariance ξ := by
      rw [← neg_one_smul ℝ ξ, siteVariance_smul]
      ring
    simp only [laplace, this]
  have hB := val_translate_sup_add hf g w o 0 (-ξ, c) (ξ, -c)
  have hC := val_translate_sup_add hf g w o 0 (0, 2 * c) (ξ, -c)
  have hO := relVal_translate_add hf g o o (-ξ, -c) 0 (ξ, c)
  rw [zero_add, show ((-ξ, c) + (ξ, -c) : (Site →₀ ℝ) × ℝ) = 0 by simp] at hB
  rw [zero_add, show ((0, 2 * c) + (ξ, -c) : (Site →₀ ℝ) × ℝ) = (ξ, c) by simp [two_mul]] at hC
  rw [zero_add, show ((-ξ, -c) + (ξ, c) : (Site →₀ ℝ) × ℝ) = 0 by simp] at hO
  have first := relVal_translate_le_laplace hf g o tail (-ξ, -c)
  have f₀ := form 0
  have f₁ := form (0, 2 * c)
  rw [frame_origin] at f₀
  rw [frame_zero] at f₁
  rw [even] at first
  rw [form, form, f₀, f₁]
  linarith [relVal_translate_le_laplace hf g w tail (ξ, -c), val_sup_exchange (translate hf g w 0)
    (translate hf g w (ξ, -c)) (translate hf g o 0) (translate hf g o (ξ, c))]

end ExactProducts
