import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.PairDegree
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.FormulaLattices
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Rotation.Main

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f)

open Label in
theorem exists_val_mapSup_copy_lattice (w : PositivePrimitiveFormula O ProfileWithHeight ρ) (t : Matrix ρ μ O) :
    ∃ (v : Matrix ((Empty ⊕ w.Eqn) ⊕ ρ) (μ ⊕ w.Var) O) (c : ℝ), v.mulVec.Surjective ∧
      ∀ p : μ → ProfileWithHeight, val ((Sub.box fun k => cp hf 1 (hf.lattice (p k))).mapSup t
        (cp hf 0 (lat hf w))) = f v (Sum.elim (fun k => (Symmetry.copy 1 • (p k).1, (p k).2))
          (Prod.map (Symmetry.copy 0 • ·) id ∘ w.label)) - c := by
  classical
  refine ⟨((PositivePrimitiveFormula.box (0 : μ → ProfileWithHeight)).mapSup t w).rows,
    f w.eqn (Prod.map (Symmetry.copy 0 • ·) id ∘ w.label), PositivePrimitiveFormula.surjective_rows, fun p => ?_⟩
  have key := val_lat hf ((PositivePrimitiveFormula.box fun k => (Symmetry.copy 1 • (p k).1, (p k).2)).mapSup t
    (w.relabel (Prod.map (Symmetry.copy 0 • ·) id)))
  rw [lat_mapSup, lat_box, ← copy_lat_eq_lat_relabel] at key
  have eqn := hf.fromBlocks_eq (v := (0 : Matrix Empty μ O)) (v' := w.eqn)
    (fun k => (Symmetry.copy 1 • (p k).1, (p k).2)) (Prod.map (Symmetry.copy 0 • ·) id ∘ w.label)
    (Function.surjective_to_subsingleton _) PositivePrimitiveFormula.surjective_eqn
  rw [hf.of_isEmpty (0 : Matrix Empty μ O), zero_add] at eqn
  simp only [copy_lattice]
  rw [← eqn]
  exact key

theorem continuous_val_mapSup_copy (X : hf.place.Sub μ) (t : Matrix ρ μ O) :
    Continuous fun A : hf.place.Sub ρ => val (X.mapSup t (cp hf 0 A)) :=
  continuous_val.comp ((continuous_mapSup t).comp (continuous_const.prodMk (continuous_copy₂ hf 0)))

include hf in
theorem convexOn_elim_copy {v : Matrix ρ (μ ⊕ ι) O} (hv : v.mulVec.Surjective) (e : μ → κ)
    (g : κ → LocalPerm) (q : ι → ProfileWithHeight) : ConvexOn ℝ .univ fun a : κ → (Site →₀ ℝ) × ℝ =>
      f v (Sum.elim (fun k => (Symmetry.copy 1 • (frames g a (e k)).1, (frames g a (e k)).2)) q) := by
  obtain ⟨g', b, rfl⟩ := exists_frames q
  choose k hk using fun i => exists_map_rotate_frame (g i)
  let R := (rotateCoeffs (Pi.single 1 1)).prodMap (LinearMap.id (R := ℝ) (M := ℝ))
  let point (a : κ → (Site →₀ ℝ) × ℝ) := Sum.elim (fun i => R (a (e i))) b
  have labels (a) : Sum.elim
      (fun i => (Symmetry.copy 1 • (frames g a (e i)).1, (frames g a (e i)).2)) (frames g' b) =
      frames (Sum.elim (k ∘ e) g') (point a) :=
    funext (Sum.rec (fun i => hk (e i) (Pi.single 1 1) (a (e i))) fun _ => rfl)
  simp only [labels]
  refine ⟨convex_univ, fun x _ y _ s t hs ht sum => ?_⟩
  have mean : point (s • x + t • y) = s • point x + t • point y := by
    refine funext (Sum.rec (fun i => ?_) fun i => ?_)
    · simp only [point, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    · simp only [point, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, ← add_smul, sum, one_smul]
  beta_reduce
  rw [mean]
  exact (hf.convexOn hv _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht sum

theorem side_true_eq_mapSup [DecidableEq ι] (Z : hf.place.Sub ι) (p : ProfileWithHeight) :
    side hf true Z p = (Sub.box fun _ : ι => cp hf 1 (hf.lattice p)).mapSup 1 Z := by
  rw [Sub.mapSup_one, sup_comm]
  rfl

theorem convexOn_val_mapSup_copy (A : hf.place.Sub ρ) (t : Matrix ρ μ O) (e : μ → κ)
    (g : κ → LocalPerm) : ConvexOn ℝ .univ fun a : κ → (Site →₀ ℝ) × ℝ =>
      val ((Sub.box fun k => cp hf 1 (hf.lattice (frames g a (e k)))).mapSup t (cp hf 0 A)) := by
  refine ⟨convex_univ, fun x _ y _ s r hs hr sum => ?_⟩
  refine (denseRange_lat hf).induction_on A (isClosed_le (continuous_val_mapSup_copy hf _ t)
    (((continuous_val_mapSup_copy hf _ t).const_smul s).add
      ((continuous_val_mapSup_copy hf _ t).const_smul r))) fun w => ?_
  obtain ⟨v, c, hv, eq⟩ := exists_val_mapSup_copy_lattice hf w t
  have key := (convexOn_elim_copy hf hv e g (Prod.map (Symmetry.copy 0 • ·) id ∘ w.label)).2
    (Set.mem_univ x) (Set.mem_univ y) hs hr sum
  simp only [eq fun k => frames g _ (e k), smul_eq_mul] at key ⊢
  have : s * c + r * c = c := by rw [← add_mul, sum, one_mul]
  linarith

theorem val_mapSup_copy_smul (tail : Tail 1 f) (A : hf.place.Sub ρ) (t : Matrix ρ μ O)
    (g : Symmetry) (p : μ → ProfileWithHeight) :
    val ((Sub.box fun k => cp hf 1 (hf.lattice (g • (p k).1, (p k).2))).mapSup t (cp hf 0 A)) =
      val ((Sub.box fun k => cp hf 1 (hf.lattice (p k))).mapSup t (cp hf 0 A)) := by
  refine (denseRange_lat hf).induction_on A (isClosed_eq (continuous_val_mapSup_copy hf _ t)
    (continuous_val_mapSup_copy hf _ t)) fun w => ?_
  obtain ⟨v, c, hv, eq⟩ := exists_val_mapSup_copy_lattice hf w t
  have fixed : g • (0 : PartitionProfile) = 0 := by
    simpa using smul_comm g (0 : NNReal) (0 : PartitionProfile)
  have key := join_smul_of_tail hf (fun k a => (tail k a).trans_eq (one_mul _)) hv 1 g
    (Sum.elim 0 fun j => (w.label j).1) (Sum.elim (fun k => (p k).1) 0)
    (Sum.elim (fun k => (p k).2) fun j => (w.label j).2)
  rw [eq fun k => (g • (p k).1, (p k).2), eq p, sub_left_inj]
  convert key using 1 <;> refine congrArg _ (funext (Sum.rec (fun k => ?_) fun j => ?_)) <;>
    simp [copy_one_smul, copy_zero_smul, fixed, Prod.map]

theorem convexOn_val_side (A : hf.place.Sub ι) (g : LocalPerm) :
    ConvexOn ℝ .univ fun a : (Site →₀ ℝ) × ℝ => val (side hf true (cp hf 0 A) (frame g a)) := by
  classical
  simp only [side_true_eq_mapSup]
  exact (convexOn_val_mapSup_copy hf A (1 : Matrix ι ι O) (fun _ => ()) fun _ => g).comp_linearMap
    (LinearMap.pi fun _ => LinearMap.id)

theorem val_side_smul (tail : Tail 1 f) (A : hf.place.Sub ι) (g : Symmetry) (p : ProfileWithHeight) :
    val (side hf true (cp hf 0 A) (g • p.1, p.2)) = val (side hf true (cp hf 0 A) p) := by
  classical
  simp only [side_true_eq_mapSup]
  exact val_mapSup_copy_smul hf tail A (1 : Matrix ι ι O) g fun _ => p

end ExactProducts
