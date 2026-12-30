import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.LatticeImages

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {P : PlaceModule O}

@[simp] theorem mem_colPi {M : ValuedModule O} {E : κ → M.Sub ι} {x} :
    x ∈ colPi E ↔ ∀ j, (x ⟨·, j⟩) ∈ E j := Sub.mem_pi

theorem colPi_const {M : ValuedModule O} (Z : M.Sub ι) : (colPi fun _ : κ => Z) = cols κ Z := rfl

omit [Fintype ρ] in
theorem onRows_apply {W : Type 1} [AddCommGroup W] [Module O W] (v : Matrix ρ κ O) (x : ι × κ → W)
    (i r) : (onRows ι v).onTuples W x (i, r) = v.onTuples W (x ⟨i, ·⟩) r := by
  rw [onTuples_apply, onTuples_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ =>
    (Finset.sum_eq_single i (fun k _ ne => ?_) (by simp)).trans ?_
  · simp [onRows, ne.symm]
  · simp [onRows]

theorem onRows_surjective {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) :
    (onRows ι v).mulVec.Surjective := fun y => by
  choose x hx using fun i => hv (y ⟨i, ·⟩)
  refine ⟨fun k => x k.1 k.2, funext fun ⟨i, r⟩ => (Eq.trans ?_ (congrFun (hx i) r))⟩
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ =>
    (Finset.sum_eq_single i (fun k _ ne => ?_) (by simp)).trans ?_
  · simp [onRows, ne.symm]
  · simp [onRows]

omit [Fintype κ] [Fintype μ] in
theorem onRows_mul (u : Matrix μ ρ O) (v : Matrix ρ κ O) :
    onRows ι (u * v) = onRows ι u * onRows ι v := by
  classical
  rw [onRows, onRows, onRows, ← mul_kronecker_mul, Matrix.mul_one]

theorem onRows_mem_hom_colPi {M : ValuedModule O} {θ : Matrix ρ κ O} {E : κ → M.Sub ι}
    {E' : ρ → M.Sub ι} (h : ∀ r j, θ r j ≠ 0 → E j ≤ E' r) :
    onRows ι θ ∈ (colPi E).hom (colPi E') := fun x hx => mem_colPi.2 fun r => by
  have eq : ((onRows ι θ).onTuples _ x ⟨·, r⟩) = ∑ j, θ r j • (x ⟨·, j⟩) := by
    funext i
    rw [onRows_apply]
    simp [onTuples_apply]
  rw [eq]
  refine sum_mem fun j _ => ?_
  by_cases zero : θ r j = 0
  · rw [zero, zero_smul]
    exact zero_mem _
  · exact (points (E' r)).smul_mem _ (h r j zero (mem_colPi.1 hx j))

theorem onRows_mem_hom_rows {M : ValuedModule O} {θ : Matrix ρ κ O} {X : M.Sub κ} {Y : M.Sub ρ}
    (h : θ ∈ X.hom Y) : onRows ι θ ∈ (rows ι X).hom (rows ι Y) := fun x hx =>
  mem_rows.2 fun i => by
    rw [funext (onRows_apply θ x i)]
    exact h _ (mem_rows.1 hx i)

theorem colPi_pow {M : ValuedModule O} (L : κ → M.Sub Unit) :
    (colPi fun j => (L j).pow ι) = Sub.box fun k : ι × κ => L k.2 := by
  ext x
  rw [mem_colPi, Sub.mem_box]
  exact ⟨fun h k => Sub.mem_pow.1 (h k.2) k.1, fun h j => Sub.mem_pow.2 fun i => h (i, j)⟩

theorem rows_box {M : ValuedModule O} (L : κ → M.Sub Unit) :
    rows ι (Sub.box L) = Sub.box fun k : ι × κ => L k.2 := by
  ext x
  rw [mem_rows, Sub.mem_box]
  exact ⟨fun h k => Sub.mem_box.1 (h k.1) k.2, fun h i => Sub.mem_box.2 fun j => h (i, j)⟩

theorem colPi_op {M : ValuedModule O} (s : Bool) (Z : M.Sub ι) (L : κ → M.Sub Unit) :
    (colPi fun j => op s Z ((L j).pow ι)) = op s (cols κ Z) (rows ι (Sub.box L)) := by
  rw [rows_box, ← colPi_pow]
  cases s
  · exact Sub.pi_inf_pi.symm
  · exact Sub.pi_sup_pi.symm

theorem cols_ball (φ : ℝ) : cols κ (P.ball φ ι) = P.ball φ (ι × κ) := by
  rw [ball_eq_box (ι := ι), ball_eq_box (ι := ι × κ)]
  exact colPi_pow fun _ => P.ball φ Unit

theorem rows_ball (φ : ℝ) : rows ι (P.ball φ κ) = P.ball φ (ι × κ) := by
  rw [ball_eq_box (ι := κ), ball_eq_box (ι := ι × κ)]
  exact rows_box fun _ => P.ball φ Unit

theorem img_onRows_one [DecidableEq κ] (X : P.Sub (ι × κ)) :
    img (onRows ι (1 : Matrix κ κ O)) X = X := by
  classical
  have eq : onRows ι (1 : Matrix κ κ O) = 1 := by
    rw [onRows]
    convert one_kronecker_one
  rw [eq, img_one]

theorem img_cols {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (Z : P.Sub ι) :
    img (onRows ι v) (cols κ Z) = cols ρ Z := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  refine le_antisymm ((img_le_iff (onRows_surjective hv)).2
    (onRows_mem_hom_colPi fun _ _ _ => le_rfl)) fun y hy => (mem_img (onRows_surjective hv)).2
      ⟨_, onRows_mem_hom_colPi (θ := u) (fun _ _ _ => le_rfl) y hy, ?_⟩
  rw [← onTuples_mul, ← onRows_mul, hu]
  funext ⟨i, r⟩
  rw [onRows_apply, onTuples_one]

theorem img_rows {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (X : P.Sub κ) :
    img (onRows ι v) (rows ι X) = rows ι (img v X) := by
  refine le_antisymm ((img_le_iff (onRows_surjective hv)).2
    (onRows_mem_hom_rows ((img_le_iff hv).1 le_rfl))) fun y hy => ?_
  choose x hx eq using fun i => (mem_img hv).1 (mem_rows.1 hy i)
  refine (mem_img (onRows_surjective hv)).2 ⟨fun k => x k.1 k.2, mem_rows.2 hx, ?_⟩
  funext ⟨i, r⟩
  rw [onRows_apply]
  exact congrFun (eq i) r

theorem img_cols_sup_rows {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (Z : P.Sub ι)
    (X : P.Sub κ) :
    img (onRows ι v) (cols κ Z ⊔ rows ι X) = cols ρ Z ⊔ rows ι (img v X) := by
  classical
  rw [← img_cols hv, ← img_rows hv]
  refine eq_of_forall_ge_iff fun B => ?_
  rw [sup_le_iff, img_le_iff (onRows_surjective hv), img_le_iff (onRows_surjective hv),
    img_le_iff (onRows_surjective hv), ← Sub.mapSup_one, Sub.mem_mapSup_hom, Matrix.mul_one]

theorem img_cols_sup_rows' {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (Z : P.Sub ι)
    (X : P.Sub κ) :
    img (onRows ι v) (cols κ Z ⊔ rows ι X) = (rows ι X).mapSup (onRows ι v) (cols ρ Z) := by
  rw [img_cols_sup_rows hv, ← img_rows hv, sup_comm, img_sup (onRows_surjective hv)]

theorem img_op_le {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (s : Bool) (Z : P.Sub ι)
    (X : P.Sub κ) :
    img (onRows ι v) (op s (cols κ Z) (rows ι X)) ≤ op s (cols ρ Z) (rows ι (img v X)) := by
  cases s
  · rw [← img_cols hv, ← img_rows hv]
    exact le_inf (img_mono _ inf_le_left) (img_mono _ inf_le_right)
  · exact (img_cols_sup_rows hv Z X).le

theorem op_mono {L : Type*} [Lattice L] (s : Bool) {Z Z' Y Y' : L} (hZ : Z ≤ Z') (hY : Y ≤ Y') :
    op s Z Y ≤ op s Z' Y' := by
  cases s
  · exact inf_le_inf hZ hY
  · exact sup_le_sup hZ hY

theorem dist_op_le (s : Bool) (Z Y Y' : P.Sub ι) : dist (op s Z Y) (op s Z Y') ≤ dist Y Y' := by
  have pair (Y Y' : P.Sub ι) : relVal (op s Z Y) (op s Z Y') ≤ relVal Y Y' := by
    have sum := relVal_inf_add_relVal_sup_le Z Z Y Y'
    rw [relVal_eq_zero_iff.2 (le_refl Z), zero_add] at sum
    cases s
    · exact (le_add_of_nonneg_right (relVal_nonneg ..)).trans sum
    · exact (le_add_of_nonneg_left (relVal_nonneg ..)).trans sum
  rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal]
  exact add_le_add (pair ..) (pair ..)

theorem dist_colPi_le (E E' : κ → P.Sub ι) :
    dist (colPi E) (colPi E') ≤ ∑ j, dist (E j) (E' j) := by
  simp only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib]
  exact add_le_add (relVal_pi_le ..) (relVal_pi_le ..)

theorem dist_rows_le (Y Y' : P.Sub κ) : dist (rows ι Y) (rows ι Y') ≤ card ι * dist Y Y' := by
  rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, mul_add]
  exact add_le_add ((relVal_pi_le ..).trans_eq (by simp)) ((relVal_pi_le ..).trans_eq (by simp))

theorem dist_pow_le (U U' : P.Sub Unit) : dist (U.pow ι) (U'.pow ι) ≤ card ι * dist U U' := by
  rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, mul_add]
  exact add_le_add ((relVal_pi_le ..).trans_eq (by simp)) ((relVal_pi_le ..).trans_eq (by simp))

theorem relVal_pow (U U' : P.Sub Unit) : relVal (U.pow ι) (U'.pow ι) = card ι * relVal U U' := by
  have meet : U.pow ι ⊓ U'.pow ι = (U ⊓ U').pow ι := Sub.box_inf_box ..
  rw [relVal, relVal, meet, val_pow, val_pow, mul_sub]

theorem abs_val_sub_val_le (X Y : P.Sub ι) : |val X - val Y| ≤ dist X Y := 
  MetricLattice.abs_val_sub_val_le X Y

end ExactProducts
