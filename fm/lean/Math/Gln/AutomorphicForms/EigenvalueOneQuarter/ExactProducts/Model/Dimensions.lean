import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.Defs

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped NNReal

noncomputable section

namespace ExactProducts

variable {K : Type} [Field K] [NumberField K]

theorem dimensionsMultiply_of_hom (G : GaussianModel K) [G.IsGenerated] {N : RankModule K}
    (c : N.Action Symmetry) (φ : G.M.Hom N) (V : PartitionProfile × ℝ → N.Sub Unit)
    (image : ∀ p, φ.app (G.step p) = V p)
    (moves : ∀ (g : Symmetry) (p : PartitionProfile × ℝ), V (g • p.1, p.2) = (c g).app (V p))
    (law : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (w : PositivePrimitiveFormula (𝓞 K) (PartitionProfile × ℝ) ι)
      (T : N.Sub κ), dim (meet c (w.eval (algebraMap _ K) V) T) =
        dim (w.eval (algebraMap _ K) V) * dim T) :
    DimensionsMultiply G.action := by
  have dense (ι : Type) [Fintype ι] : DenseRange
      fun w : PositivePrimitiveFormula (𝓞 K) (PartitionProfile × ℝ) ι => w.eval (algebraMap _ K) G.step :=
    (GaussianModel.IsGenerated.dense (G := G) ι).mono fun _ =>
      PositivePrimitiveFormula.exists_eval_eq G.bot_mem_range_step
  have step (g : Symmetry) (p) : φ.app ((G.action g).app (G.step p)) = (c g).app (V p) :=
    (congrArg φ.app (G.step_smul g p).symm).trans ((image _).trans (moves g p))
  have equivariant (g : Symmetry) {ι : Type} [Fintype ι] (A : G.M.Sub ι) :
      φ.app ((G.action g).app A) = (c g).app (φ.app A) := by
    refine (dense ι).induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
    simp only [Hom.app_eval, step, image]
  intro ι κ _ _ S T
  refine (dense ι).induction_on S (isClosed_eq ?_ ?_) fun w => ?_
  · simp only [← val_eq_dim]
    fun_prop
  · simp only [← val_eq_dim]
    fun_prop
  · have product := law w (φ.app T)
    have eval : φ.app (w.eval (algebraMap _ K) G.step) = w.eval (algebraMap _ K) V := by
      simp only [Hom.app_eval, image]
    rw [← eval, meet, ← equivariant, ← equivariant, ← app_cross, φ.dim_app, φ.dim_app,
      φ.dim_app] at product
    exact product

theorem dim_meet_unit {R : Type} [CommRing R] {N : RankModule R} (c : N.Action Symmetry)
    (S T : N.Sub Unit) :
    dim (meet c S T) = dim ((c (.copy 0)).app S ⊓ (c (.copy 1)).app T) := by
  have box : meet c S T =
      Sub.box fun _ : Unit × Unit => (c (.copy 0)).app S ⊓ (c (.copy 1)).app T := by
    ext x
    simp only [meet, cross, Sub.mem_inf, mem_cols, mem_rows, Sub.mem_box, Sub.mem_toSubmodule]
    exact ⟨fun h _ => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => (h ((), ())).1, fun _ => (h ((), ())).2⟩⟩
  rw [box, dim_box]
  simp

end ExactProducts
