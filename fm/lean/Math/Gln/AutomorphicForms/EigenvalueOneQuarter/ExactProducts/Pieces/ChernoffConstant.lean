import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.PairDegree
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.FormulaLattices

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight}

theorem tail_le_of_mul_le {x y D : ℝ} (h : ∀ n : ℕ, n * x ≤ n * y + D) : x ≤ y := by
  by_contra! lt
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (x - y))
  rw [div_lt_iff₀ (sub_pos.2 lt)] at hn
  linarith [h n]

variable (O κ) in
def onesRow : Matrix Unit κ O := of 1

theorem onesRow_surjective [Nonempty κ] : (onesRow O κ).mulVec.Surjective := fun y => by
  classical
  exact ⟨Pi.single (Classical.arbitrary κ) (y ()), funext fun _ => by simp [onesRow]⟩

def rowSup (hf : IsConvexDegree f) (p : κ → ProfileWithHeight) : hf.place.Sub Unit :=
  img (onesRow O κ) (Sub.box (hf.lattice ∘ p))

theorem rowSup_le_iff [Nonempty κ] (hf : IsConvexDegree f) {p : κ → ProfileWithHeight} {Z} :
    rowSup hf p ≤ Z ↔ ∀ i, hf.lattice (p i) ≤ Z := by
  have one (i) : replicateCol Unit (onesRow O κ · i) = 1 := Matrix.ext (by simp [onesRow])
  simp only [rowSup, img_le_iff onesRow_surjective, Sub.mem_box_hom, one, Sub.one_mem_hom_iff_le,
    Function.comp]

theorem val_rowSup [Nonempty κ] (hf : IsConvexDegree f) (p : κ → ProfileWithHeight) :
    val (rowSup hf p) = f (onesRow O κ) p := val_img_box hf onesRow_surjective p

theorem val_rowSup_sup [Nonempty κ] (hf : IsConvexDegree f) (p : κ ⊕ κ → ProfileWithHeight) :
    val (rowSup hf (fun i => p (.inl i)) ⊔ rowSup hf fun i => p (.inr i)) =
      f (onesRow O (κ ⊕ κ)) p := by
  rw [← val_rowSup hf]
  refine congrArg val (eq_of_forall_ge_iff fun Z => ?_)
  simp only [sup_le_iff, rowSup_le_iff, Sum.forall]

theorem tail_le_of_relVal {L : Type*} [Lattice L] [ValuedLattice L] {Y U : ℕ → L} {Z : L} {x δ : ℝ}
    (step : ∀ n, relVal (Y (n + 1)) (Y n) = δ) (le : ∀ n, U n ≤ Y n)
    (far : ∀ n, relVal (U n) Z = n * x) : x ≤ δ := by
  have chain (n : ℕ) : relVal (Y n) (Y 0) ≤ n * δ := by
    induction n with
    | zero => simpa using relVal_nonpos_iff.2 le_rfl
    | succ n ih =>
      have := relVal_triangle (Y (n + 1)) (Y n) (Y 0)
      rw [step] at this
      push_cast
      linarith
  refine tail_le_of_mul_le (D := relVal (Y 0) Z) fun n => ?_
  linarith [relVal_mono (le n) (le_refl Z), relVal_triangle (Y n) (Y 0) Z, chain n, far n]

theorem add_pairDegree_le_onesRow [Nonempty κ] (hf : IsConvexDegree f) (g : LocalPerm)
    (a : κ → (Site →₀ ℝ) × ℝ) (b : (Site →₀ ℝ) × ℝ) :
    f (onesRow O κ) (fun i => frame g (a i)) + pairDegree f (frame g b) 0 ≤
      f (onesRow O (κ ⊕ κ)) fun i => frame g (Sum.elim (a · + b) a i) := by
  obtain ⟨i⟩ := id ‹Nonempty κ›
  refine le_sub_iff_add_le'.1 (tail_le_of_relVal
    (Y := fun n => rowSup hf fun i => frame g (a i + n • b))
    (U := fun n => hf.lattice (frame g (a i + n • b))) (Z := hf.lattice (frame g (a i)))
    (fun n => ?_) (fun n => (rowSup_le_iff hf (p := fun i => frame g (a i + n • b))).1 le_rfl i)
    fun n => ?_)
  · have sup := (val_rowSup_sup hf fun i => frame g (Sum.elim (a · + b) a i + n • b)).trans
      (apply_frame_add hf onesRow_surjective g _ _)
    have one := (val_rowSup hf fun i => frame g (a i + n • b)).trans
      (apply_frame_add hf onesRow_surjective g _ _)
    simp only [Sum.elim_inl, Sum.elim_inr, add_assoc, ← succ_nsmul'] at sup
    exact (relVal_eq_val_sup_sub ..).trans ((congrArg₂ _ sup one).trans (add_sub_add_right_eq_sub ..))
  · refine (relVal_eq_val_sup_sub ..).trans
      ((congrArg₂ _ (hf.val_lattice_sup_lattice ..) (hf.val_lattice _)).trans ?_)
    rw [pairDegree_frame hf, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ≥0, frame_smul,
      pairDegree_smul hf]
    exact add_sub_cancel_right ..

theorem pairDegree_smul_zero (hf : IsConvexDegree f) (g : Symmetry) (p : ProfileWithHeight) :
    pairDegree f (g • p.1, p.2) 0 = pairDegree f p 0 := by
  rw [← hf.val_lattice_sup_lattice, ← hf.val_lattice_sup_lattice p,
    ← hf.action.val_app g (hf.lattice p ⊔ _), Hom.app_sup, hf.action_lattice g p, lattice_zero,
    hf.action.app_ball]

theorem exists_onesRow_family (hf : IsConvexDegree f) (b : (Site →₀ ℝ) × ℝ) (k : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (a : κ → (Site →₀ ℝ) × ℝ),
      k * pairDegree f (frame 1 b) 0 ≤ f (onesRow O κ) (fun i => frame 1 (a i)) ∧
        ∑ i, laplace (a i) = (1 + laplace b) ^ k := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => (0, 0), ?_, by simp⟩
    rw [apply_const hf onesRow_surjective]
    simp
  | succ k ih =>
    obtain ⟨κ, _, _, a, le, sum⟩ := ih
    let a' (i) : (Site →₀ ℝ) × ℝ := (joinCoeffs ((a i).1, 0), (a i).2)
    let b' : (Site →₀ ℝ) × ℝ := (joinCoeffs (0, b.1), b.2)
    have zero : siteVariance 0 = 0 := by simp [siteVariance]
    have left : f (onesRow O κ) (fun i => frame 1 (a' i)) =
        f (onesRow O κ) fun i => frame 1 (a i) := by
      rw [← hf.invariant (.copy 0) onesRow_surjective fun i => frame 1 (a i)]
      refine congrArg _ (funext fun i => Prod.ext ?_ rfl)
      change (1 : LocalPerm) • ofCoeffs _ = Symmetry.copy 0 • (1 : LocalPerm) • ofCoeffs _
      rw [one_smul, one_smul, copy_zero_smul, ← join_ofCoeffs, ofCoeffs_zero]
    have right : pairDegree f (frame 1 b') 0 = pairDegree f (frame 1 b) 0 := by
      rw [← pairDegree_smul_zero hf (.copy 1) (frame 1 b)]
      refine congrArg (pairDegree f · 0) (Prod.ext ?_ rfl)
      change (1 : LocalPerm) • ofCoeffs _ = Symmetry.copy 1 • (1 : LocalPerm) • ofCoeffs _
      rw [one_smul, one_smul, copy_one_smul, ← join_ofCoeffs, ofCoeffs_zero]
    have same (i) : laplace (a' i) = laplace (a i) := by
      simp only [laplace, a', siteVariance_joinCoeffs, zero, add_zero]
    have prod (i) : laplace (a' i + b') = laplace (a i) * laplace b := by
      simp only [laplace, a', b', Prod.mk_add_mk, ← map_add, siteVariance_joinCoeffs, add_zero,
        zero_add, ← Real.exp_add]
      congr 1
      ring
    refine ⟨κ ⊕ κ, inferInstance, inferInstance, Sum.elim (a' · + b') a', ?_, ?_⟩
    · have := add_pairDegree_le_onesRow hf 1 a' b'
      rw [left, right] at this
      push_cast
      linarith
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, same, prod, ← Finset.sum_mul, sum]
      ring

theorem tail_one_of_tail {C : ℝ} (hf : IsConvexDegree f) (tail : Tail C f) : Tail 1 f := by
  intro g b
  have move : pairDegree f (frame g b) 0 = pairDegree f (frame 1 b) 0 := by
    rw [← pairDegree_smul_zero hf (.ofLocalPerm g) (frame 1 b)]
    refine congrArg (pairDegree f · 0) (Prod.ext ?_ rfl)
    change g • ofCoeffs _ = g • (1 : LocalPerm) • ofCoeffs _
    rw [one_smul]
  have nonneg : 0 ≤ C := by
    simpa using (snd_le_pairDegree hf _ _).trans (tail 1 (0, 0))
  rw [move, one_mul]
  refine tail_le_of_mul_le (D := C) fun k => ?_
  obtain ⟨κ, _, _, a, le, sum⟩ := exists_onesRow_family hf b k
  set c := k * laplace b with hc
  have shift := apply_frame_add hf onesRow_surjective 1 a (0, -c)
  have low (i) : laplace (a i + (0, -c)) = laplace (a i) * Real.exp (-c) := by
    simp only [laplace, Prod.fst_add, Prod.snd_add, add_zero, ← Real.exp_add]
    congr 1
    ring
  have bound := (le_sum_pairDegree hf onesRow_surjective fun i => frame 1 (a i + (0, -c))).trans
    (Finset.sum_le_sum fun i _ => tail 1 _)
  simp only [low, ← Finset.mul_sum, ← Finset.sum_mul, sum] at bound
  have small : (1 + laplace b) ^ k * Real.exp (-c) ≤ 1 := by
    have pos : 0 < laplace b := Real.exp_pos _
    rw [Real.exp_neg, hc, Real.exp_nat_mul]
    refine mul_inv_le_one_of_le₀ ?_ (by positivity)
    gcongr
    linarith [Real.add_one_le_exp (laplace b)]
  have := mul_le_of_le_one_right nonneg small
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at shift
  linarith

end ExactProducts
