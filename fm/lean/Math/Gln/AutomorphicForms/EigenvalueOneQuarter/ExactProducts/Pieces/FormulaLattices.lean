import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.LatticeImages

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f)

open Label in
theorem denseRange_lat : DenseRange (lat hf (ι := ι)) := hf.premodule.denseRange_toSub ι

open Label in
theorem val_lat (w : PositivePrimitiveFormula O ProfileWithHeight ι) :
    val (lat hf w) = f w.rows w.label - f w.eqn w.label :=
  Premodule.val_toSub (C := hf.premodule) w

open Label in
theorem lat_box [DecidableEq ι] (p : ι → ProfileWithHeight) :
    lat hf (.box p) = Sub.box (hf.lattice ∘ p) := hf.toIsLogVolume.toSub_box p

open Label in
theorem lat_mapSup (w : PositivePrimitiveFormula O ProfileWithHeight ι) (t : Matrix κ ι O) (w' : PositivePrimitiveFormula O ProfileWithHeight κ) :
    lat hf (w.mapSup t w') = (lat hf w).mapSup t (lat hf w') :=
  Premodule.toSub_mapSup (C := hf.premodule) ..

open Label in
theorem lat_infComap (w : PositivePrimitiveFormula O ProfileWithHeight ι) (t : Matrix κ ι O) (w' : PositivePrimitiveFormula O ProfileWithHeight κ) :
    lat hf (w.infComap t w') = (lat hf w).infComap t (lat hf w') :=
  Premodule.toSub_infComap (C := hf.premodule) ..

open Label in
theorem mem_lat_hom {w : PositivePrimitiveFormula O ProfileWithHeight ι} {w' : PositivePrimitiveFormula O ProfileWithHeight κ} {t : Matrix κ ι O}
    (h : t ∈ w.hom w') : t ∈ (lat hf w).hom (lat hf w') :=
  Premodule.mem_toSub_hom (C := hf.premodule) h

omit [Fintype ι] in
theorem surjective_out (w : PositivePrimitiveFormula O ProfileWithHeight ι) : w.out.mulVec.Surjective :=
  fun y => (w.onto 0 y).imp fun _ => And.right

abbrev spanFormula {ρ : Type} {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) :
    PositivePrimitiveFormula O ProfileWithHeight ρ where
  Eqn := Empty
  label := p
  eqn := 0
  out := v
  onto _ y := (hv y).imp fun _ eq => ⟨Subsingleton.elim .., eq⟩

open Label in
theorem lat_le_img (w : PositivePrimitiveFormula O ProfileWithHeight ι) :
    lat hf w ≤ img w.out (Sub.box (hf.lattice ∘ w.label)) := by
  classical
  have le (B : hf.place.Sub ι) : lat hf w ≤ (Sub.box (hf.lattice ∘ w.label)).mapSup w.out B := by
    refine (denseRange_lat hf).induction_on B (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    rw [← lat_box, ← lat_mapSup, ← Sub.one_mem_hom_iff_le]
    refine mem_lat_hom hf ⟨fromRows 1 0, ?_, fun x _ => ?_⟩
    · simp +contextual [RespectsLabels, Matrix.one_apply]
    · simp [fromBlocks_mulVec, -mulVec_mulVec]
  simpa only [← img_sup (surjective_out w), sup_idem] using
    le (img w.out (Sub.box (hf.lattice ∘ w.label)))

open Label in
theorem lat_of_isEmpty (w : PositivePrimitiveFormula O ProfileWithHeight ι) [IsEmpty w.Eqn] :
    lat hf w = img w.out (Sub.box (hf.lattice ∘ w.label)) := by
  classical
  refine (lat_le_img hf w).antisymm ((img_le_iff (surjective_out w)).2 ?_)
  rw [← lat_box]
  exact mem_lat_hom hf ⟨1, .one, fun x _ => ⟨Subsingleton.elim .., rfl⟩⟩

theorem lat_spanFormula {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) :
    lat hf (spanFormula hv p) = img v (Sub.box (hf.lattice ∘ p)) :=
  lat_of_isEmpty hf (spanFormula hv p)

open Label in
theorem val_img_box {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight) :
    val (img v (Sub.box (hf.lattice ∘ p))) = f v p := by
  rw [← lat_spanFormula hf hv, val_lat]
  exact hf.degree_of_isEmpty (spanFormula hv p)

open Label in
theorem lat_eq_infComap [DecidableEq ι] (w : PositivePrimitiveFormula O ProfileWithHeight ι) :
    lat hf w = (img w.out (Sub.box (hf.lattice ∘ w.label))).infComap (fromRows 0 1)
      (img w.rows (Sub.box (hf.lattice ∘ w.label))) := by
  classical
  refine le_antisymm (Sub.le_infComap_iff.2 ⟨lat_le_img hf w, ?_⟩) ?_
  · rw [← lat_spanFormula hf PositivePrimitiveFormula.surjective_rows]
    refine mem_lat_hom hf ⟨1, .one, fun x hx => ⟨Subsingleton.elim .., ?_⟩⟩
    simp [hx, -mulVec_mulVec]
  · rw [← lat_spanFormula hf PositivePrimitiveFormula.surjective_rows, ← lat_spanFormula hf (surjective_out w),
      ← lat_infComap, ← Sub.one_mem_hom_iff_le]
    refine mem_lat_hom hf ⟨fromCols 0 (-1), ?_, fun x hx => ?_⟩
    · simp +contextual [RespectsLabels, Matrix.one_apply]
    · have key (z : w.Var ⊕ w.Var → O)
          (sum : fromCols (fromRows (0 : Matrix w.Eqn ι O) (1 : Matrix ι ι O) * w.out) w.rows *ᵥ z
            = 0) : w.eqn *ᵥ fromCols 0 (-1) *ᵥ z = 0 ∧
              w.out *ᵥ fromCols 0 (-1) *ᵥ z = (1 : Matrix ι ι O) *ᵥ fromCols w.out 0 *ᵥ z := by
        rw [fromRows_mul, Matrix.zero_mul, Matrix.one_mul, fromCols_mulVec, fromRows_mulVec,
          fromRows_mulVec, zero_mulVec] at sum
        have first : w.eqn *ᵥ (z ∘ Sum.inr) = 0 := funext fun i => by
          simpa using congrFun sum (.inl i)
        have second : w.out *ᵥ (z ∘ Sum.inl) + w.out *ᵥ (z ∘ Sum.inr) = 0 := funext fun i => by
          simpa using congrFun sum (.inr i)
        simp only [fromCols_mulVec, zero_mulVec, neg_mulVec, one_mulVec, zero_add, add_zero,
          mulVec_neg, first, neg_zero, true_and]
        exact neg_eq_of_add_eq_zero_left second
      exact key x (funext fun i => congrFun hx (.inr i))

theorem mem_lat {w : PositivePrimitiveFormula O ProfileWithHeight ι} {y} : y ∈ lat hf w ↔
    ∃ x ∈ Sub.box (hf.lattice ∘ w.label), w.eqn.onTuples _ x = 0 ∧ w.out.onTuples _ x = y := by
  classical
  rw [lat_eq_infComap, Sub.mem_infComap, mem_img (surjective_out w),
    mem_img PositivePrimitiveFormula.surjective_rows]
  simp only [onTuples_fromRows, onTuples_zero, onTuples_one, Sum.elim_eq_iff]
  exact and_iff_right_of_imp fun ⟨x, hx, _, eq⟩ => ⟨x, hx, eq⟩

theorem action_box (g : Symmetry) (p : ι → ProfileWithHeight) :
    (hf.action.hom g).app (Sub.box (hf.lattice ∘ p)) =
      Sub.box (hf.lattice ∘ Prod.map (g • ·) id ∘ p) :=
  ((hf.action.hom g).app_box _).trans (congrArg _ (funext fun i => hf.action_lattice g (p i)))

theorem action_lat (g : Symmetry) (w : PositivePrimitiveFormula O ProfileWithHeight ι) :
    (hf.action.hom g).app (lat hf w) = lat hf (w.relabel (Prod.map (g • ·) id)) := by
  classical
  rw [lat_eq_infComap, lat_eq_infComap, Hom.app_infComap, app_img, app_img, action_box]

theorem copy_lat_eq_lat_relabel (a : Fin 2) (w : PositivePrimitiveFormula O ProfileWithHeight ι) :
    cp hf a (lat hf w) = lat hf (w.relabel (Prod.map (Symmetry.copy a • ·) id)) :=
  action_lat hf _ w

theorem copy_lattice (a : Fin 2) (p : ProfileWithHeight) :
    cp hf a (hf.lattice p) = hf.lattice (Symmetry.copy a • p.1, p.2) := hf.action_lattice _ p

@[fun_prop] theorem continuous_copy₂ (a : Fin 2) : Continuous (cp hf (ι := ι) a) :=
  (hf.action.hom (.copy a)).continuous_app

theorem val_copy₂ (a : Fin 2) (X : hf.place.Sub ι) : val (cp hf a X) = val X := hf.action.val_app _ X

theorem copy_ball (a : Fin 2) (φ : ℝ) : cp hf a (hf.place.ball φ ι) = hf.place.ball φ ι :=
  hf.action.app_ball _ φ

theorem lattice_zero : hf.lattice 0 = hf.place.ball 0 Unit := by
  rw [← hf.lattice_zero_neg, neg_zero]
  rfl

theorem copy_lattice_zero_pow_eq_ball (a : Fin 2) (φ : ℝ) :
    (cp hf a (hf.lattice (0, -φ))).pow ι = hf.place.ball φ ι := by
  rw [hf.lattice_zero_neg, copy_ball, ball_eq_box (ι := ι)]
  rfl

end ExactProducts
