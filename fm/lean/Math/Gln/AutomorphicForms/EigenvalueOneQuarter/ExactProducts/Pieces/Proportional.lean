import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Limit

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)

theorem onRows_mem_hom_op_cross {P : PlaceModule O} (s : Bool) (Z : P.Sub ι) {θ : Matrix ρ κ O}
    {Y : P.Sub κ} {Y' : P.Sub ρ} (h : θ ∈ Y.hom Y') :
    onRows ι θ ∈ (op s (cols κ Z) (rows ι Y)).hom (op s (cols ρ Z) (rows ι Y')) := by
  have left : onRows ι θ ∈ (cols κ Z).hom (cols ρ Z) := by
    rw [← colPi_const, ← colPi_const]
    exact onRows_mem_hom_colPi fun _ _ _ => le_rfl
  have right : onRows ι θ ∈ (rows ι Y).hom (rows ι Y') := onRows_mem_hom_rows h
  cases s
  · intro x hx
    obtain ⟨hx, hx'⟩ := Sub.mem_inf.1 hx
    exact Sub.mem_inf.2 ⟨left x hx, right x hx'⟩
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_sup.1 hx
    exact Sub.mem_sup.2 ⟨_, left y hy, _, right z hz, (map_add ..).symm⟩

theorem val_op_add_val_img_le [DecidableEq κ] {P : PlaceModule O} (s : Bool) (Z : P.Sub ι)
    {k : Matrix ρ μ O} {u : Matrix κ μ O} (hk : k.mulVec.Surjective) {X : P.Sub μ} {Y : P.Sub κ}
    {C : P.Sub (ρ ⊕ κ)} (hY : fromRows (0 : Matrix ρ κ O) (1 : Matrix κ κ O) ∈ Y.hom C)
    (hX : fromRows k u ∈ X.hom C) :
    val (op s (cols κ Z) (rows ι Y)) + val (img (onRows ι k) (op s (cols μ Z) (rows ι X))) ≤
      val (op s (cols (ρ ⊕ κ) Z) (rows ι C)) := by
  refine val_add_val_le ((Equiv.sumComm _ _).trans (Equiv.prodSumDistrib ι ρ κ).symm)
    (fun x hx => ?_) fun y hy => ?_
  · convert onRows_mem_hom_op_cross s Z hY x hx using 1
    funext ⟨i, r⟩
    rw [onRows_apply, onTuples_fromRows]
    cases r <;> simp
  · obtain ⟨x, hx, rfl⟩ := (mem_img (onRows_surjective hk)).1 hy
    refine ⟨_, onRows_mem_hom_op_cross s Z hX x hx, ?_⟩
    funext ⟨i, r⟩
    change (onRows ι (fromRows k u)).onTuples _ x (i, .inl r) = _
    rw [onRows_apply, onRows_apply, onTuples_fromRows]
    rfl

def crossVol (s : Bool) (Z : hf.place.Sub ι) (Y : hf.place.Sub κ) : ℝ :=
  val (op s (cols κ Z) (rows ι (cp hf 1 Y))) - card κ * val (side hf s Z 0)

theorem crossVol_false (Z : hf.place.Sub ι) (Y : hf.place.Sub κ) :
    crossVol hf false Z Y = card ι * val Y - crossVol hf true Z Y := by
  have modular := val_sup_add_val_inf (cols κ Z) (rows ι (cp hf 1 Y))
  have sides : val (side hf true Z 0) + val (side hf false Z 0) = val Z := by
    simpa using val_side_add hf Z 0
  rw [val_cols, val_rows, val_copy₂, ← sides] at modular
  simp only [crossVol, op, Bool.cond_true, Bool.cond_false]
  linarith

theorem lipschitzWith_crossVol (s : Bool) (Z : hf.place.Sub ι) :
    LipschitzWith (card ι) (crossVol hf (κ := κ) s Z) := by
  refine .of_dist_le_mul fun Y Y' => ?_
  have moved : dist (cp hf 1 Y) (cp hf 1 Y') = dist Y Y' :=
    (hf.action.hom (.copy 1)).isometry_app.dist_eq Y Y'
  rw [Real.dist_eq, crossVol, crossVol, sub_sub_sub_cancel_right, ← moved]
  exact (abs_val_sub_val_le ..).trans ((dist_op_le ..).trans (dist_rows_le ..))

theorem crossVol_true_img (Z : hf.place.Sub ι) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → ProfileWithHeight) :
    crossVol hf true Z (img v (Sub.box (hf.lattice ∘ p))) = sideVol hf true Z v p := by
  have moved : cp hf 1 (img v (Sub.box (hf.lattice ∘ p))) =
      img v (cp hf 1 (Sub.box (hf.lattice ∘ p))) := app_img ..
  rw [crossVol, moved]
  change _ = val (img (onRows ι v) (colPi fun i => side hf true Z (p i))) - _
  rw [colPi_side]
  exact congrArg (val · - _) (img_cols_sup_rows hv ..).symm

theorem crossVol_lat_le (s : Bool) (Z : hf.place.Sub ι) (w : PositivePrimitiveFormula O ProfileWithHeight κ) :
    crossVol hf s Z (lat hf w) ≤ crossVol hf s Z (img w.rows (Sub.box (hf.lattice ∘ w.label))) -
      sideVol hf s Z w.eqn w.label := by
  classical
  have lax := (hf.action.hom (.copy 1)).isLax
  have hY : fromRows (0 : Matrix w.Eqn κ O) (1 : Matrix κ κ O) ∈
      (lat hf w).hom (img w.rows (Sub.box (hf.lattice ∘ w.label))) := by
    rw [lat_eq_infComap]
    exact Sub.mem_hom_infComap _ _ _
  have hX : fromRows w.eqn w.out ∈
      (Sub.box (hf.lattice ∘ w.label)).hom (img w.rows (Sub.box (hf.lattice ∘ w.label))) :=
    (img_le_iff PositivePrimitiveFormula.surjective_rows).1 le_rfl
  have key := val_op_add_val_img_le s Z PositivePrimitiveFormula.surjective_eqn
    (Y := cp hf 1 (lat hf w)) (X := cp hf 1 (Sub.box (hf.lattice ∘ w.label)))
    (C := cp hf 1 (img w.rows (Sub.box (hf.lattice ∘ w.label)))) (lax.mem_hom _ hY)
    (lax.mem_hom _ hX)
  rw [← colPi_side] at key
  simp only [crossVol, sideVol, Fintype.card_sum, Nat.cast_add]
  linarith

theorem tendsto_val_cross (eq : ∀ (s : Bool) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p, piece hf S s v p = mass S s * f v p)
    (Y : hf.place.Sub κ) :
    Tendsto (fun m => val (cols κ (evenSiteLattice hf S m) ⊓ rows ι (cp hf 1 Y)) -
      card κ * val (side hf false (evenSiteLattice hf S m) 0)) (hyperfilter ℕ) (𝓝 (dim S * val Y)) := by
  change Tendsto (fun m => crossVol hf false (evenSiteLattice hf S m) Y) _ _
  have closed : IsClosed {Y : hf.place.Sub κ | Tendsto (fun m => crossVol hf false (evenSiteLattice hf S m) Y)
      (hyperfilter ℕ) (𝓝 (dim S * val Y))} :=
    (LipschitzWith.uniformEquicontinuous (fun m => crossVol hf false (evenSiteLattice hf S m)) _
      fun _ => lipschitzWith_crossVol hf _ _).equicontinuous.isClosed_setOfPred_tendsto
        (continuous_const.mul continuous_val)
  refine (denseRange_lat hf).induction_on Y closed fun w => ?_
  let C := img w.rows (Sub.box (hf.lattice ∘ w.label))
  have eqn (s) := tendsto_piece hf S s (PositivePrimitiveFormula.surjective_eqn (w := w)) w.label
  have plus := tendsto_piece hf S true (PositivePrimitiveFormula.surjective_rows (w := w)) w.label
  simp only [eq _ PositivePrimitiveFormula.surjective_eqn] at eqn
  rw [eq _ PositivePrimitiveFormula.surjective_rows] at plus
  simp only [← crossVol_true_img hf _ PositivePrimitiveFormula.surjective_rows] at plus
  have minus := plus.const_sub (card ι * val C)
  simp only [C, ← crossVol_false] at minus
  have upper := minus.sub (eqn false)
  have lower := (plus.sub (eqn true)).const_sub (card ι * val (lat hf w))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (lower.mono_right (congrArg 𝓝 ?_).le)
    (upper.mono_right (congrArg 𝓝 ?_).le) (fun m => ?_) fun m => crossVol_lat_le ..
  · simp only [val_lat, mass, Bool.cond_true]
    ring
  · simp only [val_lat, val_img_box hf PositivePrimitiveFormula.surjective_rows, mass,
      Bool.cond_true, Bool.cond_false]
    ring
  · beta_reduce
    rw [crossVol_false]
    exact sub_le_sub_left (crossVol_lat_le ..) _

end ExactProducts
