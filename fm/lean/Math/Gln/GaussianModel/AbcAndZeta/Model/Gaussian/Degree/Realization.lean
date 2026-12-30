import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Degree.Convexity
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Degree.Basic
import Gln.GaussianModel.AbcAndZeta.Foundations.Place.Basic

open ValuedModule Matrix PlaceModule MetricLattice Discrete PartitionProfile

noncomputable section

namespace Gaussian.IsConvexDegree

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  {f : LabelledMatrixFun O (PartitionProfile × ℝ)} (hf : IsConvexDegree f)

local instance : MulAction (Multiplicative ℝ × Symmetry) (PartitionProfile × ℝ) where
  smul g p := (g.2 • p.1, p.2 - g.1.toAdd)
  one_smul p := Prod.ext (one_smul _ p.1) (sub_zero p.2)
  mul_smul g g' p := Prod.ext (mul_smul g.2 g'.2 p.1) (sub_add_eq_sub_sub_swap ..)

include hf in
theorem apply_smul (g : Multiplicative ℝ × Symmetry) {ρ κ} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O} (onto : v.mulVec.Surjective) (p) :
    f v ((g • ·) ∘ p) = f v p - g.1.toAdd * Fintype.card ρ :=
  calc _ = f v (Prod.map (g.2 • ·) id ∘ p) + Fintype.card ρ * -g.1.toAdd := hf.raise onto ..
    _ = _ := by
      rw [hf.invariant _ onto]
      ring

open Label in
def labelAction : hf.premodule.completion.Action (Multiplicative ℝ × Symmetry) :=
  (hf.exists_action _ hf.apply_smul).choose

open Label in
theorem labelAction_lattice (s g p) :
    (hf.labelAction (.ofAdd s, g)).app (hf.lattice p) = hf.lattice (g • p.1, p.2 - s) :=
  (hf.exists_action _ hf.apply_smul).choose_spec.1 (.ofAdd s, g) p

open Label in
def place : PlaceModule O where
  toValuedModule := _
  base := hf.lattice (0, 0)
  uniformizer := hf.labelAction.comp (.inl ..)
  uniformizer_le s hs := (hf.exists_action _ hf.apply_smul).choose_spec.2 (.ofAdd s, 1)
    fun _ => ⟨one_smul .., sub_le_self _ hs⟩
  val_base_pow s ι _ := by
    classical
    calc val ((hf.labelAction (.ofAdd s, 1)).app ((hf.lattice (0, 0)).pow ι))
      _ = val (Sub.box (hf.lattice ∘ fun _ : ι => (0, -s))) := by
          rw [Reduction.app_pow, labelAction_lattice, one_smul, zero_sub]
          rfl
      _ = _ := (hf.val_box _).trans (by simp [hf.one, mul_comm])

open Label in
def lattice (p : PartitionProfile × ℝ) : hf.place.Sub Unit := hf.toIsLogVolume.lattice p

theorem twist_lattice (s p) : twist s (hf.lattice p) = hf.lattice (p.1, p.2 - s) := by
  simpa using! hf.labelAction_lattice s 1 p

theorem lattice_zero_neg (φ) : hf.lattice (0, -φ) = hf.place.ball φ Unit := by
  simpa [ball, Sub.pow_unit] using! (hf.twist_lattice φ (0, 0)).symm

def action : hf.place.Action Symmetry where
  hom := hf.labelAction.comp (.inr ..)
  app_base g := by
    have fixed : g • (0 : PartitionProfile) = 0 := by
      simpa using smul_comm g (0 : NNReal) (0 : PartitionProfile)
    simpa [fixed] using! hf.labelAction_lattice 0 g (0, 0)
  app_twist g s S := congrArg (fun φ : Hom _ _ => φ.app S)
    ((MonoidHom.commute_inl_inr (.ofAdd s) g).map hf.labelAction).symm

theorem action_lattice (g p) :
    (hf.action.hom g).app (hf.lattice p) = hf.lattice (g • p.1, p.2) := by
  simpa using! hf.labelAction_lattice 0 g p

open Label in
theorem val_box (q : ρ → _) : val (Sub.box (hf.lattice ∘ q)) = ∑ j, (q j).2 := by
  classical exact (hf.toIsLogVolume.val_box q).trans (hf.one q)

open Label in
theorem val_bordered [DecidableEq ρ] (v : Matrix ρ κ O) (p : κ → _) (q) :
    val ((Sub.box (hf.lattice ∘ p)).mapSup v (.box (hf.lattice ∘ q))) =
      f v.bordered (Sum.elim p q) := hf.val_mapSup_box q v p

theorem lattice_mono (x) : Monotone (hf.lattice ⟨x, ·⟩) := fun β β' le => by
  simpa [hf.twist_lattice] using twist_antitone (hf.lattice (x, 0)) (neg_le_neg le)

theorem val_lattice_sup_lattice (p q) : val (hf.lattice p ⊔ hf.lattice q) = pairDegree f p q := by
  simpa using! hf.val_bordered (1 : Matrix Unit Unit O) (fun _ => p) fun _ => q

theorem val_lattice (p) : val (hf.lattice p) = p.2 := by
    simpa using hf.val_box fun _ : Unit => p

theorem val_ball_inf_mapSup [DecidableEq ρ] [DecidableEq κ] (v : Matrix ρ κ O) (q r) :
    val ((hf.place.ball 0 κ ⊓ .box (hf.lattice ∘ q)).mapSup v (.box (hf.lattice ∘ r))) -
      val (Sub.box (hf.lattice ∘ r)) = borderedDegree f (.fromRows 1 v) (Sum.elim q r) -
        borderedDegree f (.fromRows 1 (0 : Matrix ρ κ O)) (Sum.elim q r) := by
  let o := hf.place.ball 0 κ
  let P {ι : Type} [Fintype ι] (l : ι → _) := Sub.box (hf.lattice ∘ l)
  let A := o ⊓ P q
  have modular (u : Matrix ρ κ O) : borderedDegree f (.fromRows 1 u) (Sum.elim q r) +
      val (A.infComap u (P r)) = val o + val (P (Sum.elim q r)) := by
    have solutions : A.infComap u (P r) = o.infComap (.fromRows 1 u) (P (Sum.elim q r)) := by
      simp [A, P, Sub.ext_iff, Matrix.onTuples_fromRows, and_assoc]
    rw [solutions, ← val_mapSup_add_val_infComap o (.fromRows 1 u), add_left_inj]
    simpa [o, ball_eq_box (ι := κ), ← hf.lattice_zero_neg] using! (hf.val_bordered _ 0 _).symm
  have all : A.infComap 0 (P r) = A := by simp [Sub.ext_iff]
  linarith [modular v, modular 0, congrArg val all, val_mapSup_add_val_infComap A v (P r)]

section Frame

variable (g : LocalPerm)

local notation "U[" a "]" => lattice hf (frame g a)

theorem convexOn_val_mapSup (v : Matrix ρ κ O) (e : κ → Fin 4) (e' : ρ → Fin 4) :
    ConvexOn ℝ .univ fun a => val ((Sub.box (hf.lattice ∘ frame g ∘ a ∘ e)).mapSup v
      (.box (hf.lattice ∘ frame g ∘ a ∘ e'))) := by
  classical
  simpa only [hf.val_bordered, ← Sum.comp_elim] using!
    (hf.convexOn v.bordered_mulVec_surjective fun _ => g).comp_linearMap
      (.funLeft _ _ (Sum.elim e e'))

theorem sup_inf_sup_le_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    (U[b] ⊔ U[p]) ⊓ (U[b] ⊔ U[q]) ≤ U[b] ⊔ U[r] := by
  let v : Matrix Unit (Fin 3) O := of 1
  have one (i) : replicateCol Unit (v · i) = 1 := Matrix.ext (by simp [v])
  have join (a : Fin 4 → _) : U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3]) =
      (Sub.box (hf.lattice ∘ frame g ∘ a ∘ .succ)).mapSup v U[a 0] :=
    eq_of_forall_ge_iff fun _ => by
      simp [Sub.mapSup_le_iff, Sub.mem_box_hom, one, Sub.one_mem_hom_iff_le, Fin.forall_fin_succ]
      tauto
  have convex : ConvexOn ℝ .univ fun a : Fin 4 →
      _ => val (U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3])) := by
    simpa only [join, Sub.box_unit] using! hf.convexOn_val_mapSup g v .succ 0
  exact sup_inf_sup_le_of_convexOn (h := .snd ..) (hf.val_lattice <| frame g ·) convex b mem

theorem inf_le_inf_sup_inf_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    U[b] ⊓ U[r] ≤ U[b] ⊓ U[p] ⊔ U[b] ⊓ U[q] := by
  let v : Matrix (Fin 3) Unit O := selectionMatrix O default
  let P (a : Fin 4 → _) := Sub.box (hf.lattice ∘ frame g ∘ a ∘ .succ)
  have meet (a) : U[a 0] ⊓ U[a 1] ⊓ (U[a 2] ⊓ U[a 3]) = U[a 0].infComap v (P a) :=
    Sub.ext fun x => by simpa [v, P, Fin.forall_fin_succ] using! and_assoc
  let heights : (Fin 4 → (Site →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ := ∑ i, .snd .. ∘ₗ .proj i
  have modular (a) : val (U[a 0].infComap v (P a)) = heights a - val (U[a 0].mapSup v (P a)) := by
    simpa [heights, P, hf.val_box, hf.val_lattice, Fin.sum_univ_succ] using!
      eq_sub_of_add_eq' (val_mapSup_add_val_infComap U[a 0] v (P a))
  have convex : ConvexOn ℝ .univ fun a => val (U[a 0].mapSup v (P a)) := by
    simpa only [Sub.box_unit] using! hf.convexOn_val_mapSup g v 0 .succ
  refine inf_le_inf_sup_inf_of_concaveOn (h := .snd ..) (hf.val_lattice <| frame g ·) ?_ b mem
  simp only [meet, modular]
  exact (heights.concaveOn convex_univ).sub convex

end Frame

theorem smul_mem_hom {a e} (order : HasOrderGE f a e) :
    a • 1 ∈ (hf.place.ball 0 Unit).hom (hf.place.ball e Unit) := by
  refine (Sub.mapSup_le_iff.1 (eq_of_le_of_val_le (Sub.right_le_mapSup ..) ?_).ge).1
  simpa [hf.one, ← hf.val_bordered, ← hf.lattice_zero_neg, hf.val_lattice] using! order.le

end Gaussian.IsConvexDegree
