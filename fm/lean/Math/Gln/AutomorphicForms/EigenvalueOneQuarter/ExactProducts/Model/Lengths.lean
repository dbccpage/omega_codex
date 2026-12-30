import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.Defs

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped NNReal

noncomputable section

namespace ExactProducts

theorem reduction_app_eval {O K S T ι : Type} [CommRing O] [Field K] [Algebra O K] [CommRing S]
    [Fintype ι] {σ : O →+* S} {M : RankModule K} {N : RankModule S} (r : M.Reduction σ N)
    {U : T → M.Sub Unit} {V : T → N.Sub Unit} (image : ∀ a, r.app (U a) = V a)
    (same : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix κ ι O) (a : ι → T),
      dim (Sub.span (v.map σ) fun i => V (a i)) =
        dim (Sub.span (v.mapAlgebraMap K) fun i => U (a i)))
    (w : PositivePrimitiveFormula O T ι) : r.app (w.eval (algebraMap O K) U) = w.eval σ V := by
  let A := Sub.box fun j => U (w.label j)
  let B := Sub.box fun j => V (w.label j)
  have box : r.app A = B := (r.app_box _).trans (congrArg _ (funext fun j => image _))
  have dimB : dim B = dim A := by rw [← box, r.dim_app]
  have eqn : dim (B.map (w.eqn.map σ)) = dim (A.map (w.eqn.map (algebraMap O K))) :=
    same w.eqn w.label
  have kernel : r.app (A.infKer (w.eqn.map (algebraMap O K))) = B.infKer (w.eqn.map σ) := by
    apply eq_of_le_of_dim_le
    · have le := r.isLax.le_infComap A w.eqn ⊥
      rw [Reduction.app_bot, box] at le
      exact le
    · rw [r.dim_app]
      linarith [dim_map_add_dim_infKer (w.eqn.map σ) B,
        dim_map_add_dim_infKer (w.eqn.map (algebraMap O K)) A]
  have dim_eq : dim (w.eval σ V) = dim (w.eval (algebraMap O K) U) := by
    simp only [PositivePrimitiveFormula.eval, dim_map_infKer, ← Matrix.fromRows_map]
    exact congrArg₂ (· - ·) (same w.rows w.label) (same w.eqn w.label)
  symm
  apply eq_of_le_of_dim_le
  · have le := r.map_app_le w.out (A.infKer (w.eqn.map (algebraMap O K)))
    rw [kernel] at le
    exact le
  · rw [r.dim_app, dim_eq]

theorem continuous_lattice {O K R ι : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R]
    [Algebra O R] [Fintype ι] {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)
    (n : ℕ) : Continuous fun S : M.Sub ι => L.lattice S n :=
  (lipschitzWith_of_val_sub_le (f := fun S : M.Sub ι => L.lattice S n)
    (L.isLax_lattice n).monotone (C := n) fun a b _ => by
      rw [L.val_lattice, L.val_lattice, val_eq_dim, val_eq_dim]
      linarith).continuous

theorem continuous_val_meet {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]
    {M : ValuedModule O} (c : M.Action Symmetry) (Y : M.Sub κ) :
    Continuous fun X : M.Sub ι => val (meet c X Y) := by
  have pair : Continuous fun X : M.Sub ι => (X, Y) := Continuous.prodMk_left Y
  have inner := (continuous_meet (ι := ι) (κ := κ) c).comp' pair
  exact continuous_val.comp' inner

variable {K : Type} [Field K] [NumberField K]

theorem lengthsMultiply_of_eval (G : GaussianModel K) [G.IsGenerated]
    {𝔭 : HeightOneSpectrum (𝓞 K)} (L : LocalLattices G.action 𝔭)
    (law : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (w : PositivePrimitiveFormula (𝓞 K) (PartitionProfile × ℝ) ι)
      (n : ℕ), ∀ Y ∈ Set.Icc (L.ball n κ) (L.ball 0 κ),
        val (meet L.placeAction.hom (L.lattice (w.eval (algebraMap _ K) G.step) n) Y) +
            n * (card ι * card κ) =
          dim (w.eval (algebraMap _ K) G.step) * (val Y + n * card κ)) :
    LengthsMultiply L := by
  intro ι κ _ _ S n Y mem
  have dense : DenseRange fun w : PositivePrimitiveFormula (𝓞 K) (PartitionProfile × ℝ) ι =>
      w.eval (algebraMap _ K) G.step :=
    (GaussianModel.IsGenerated.dense ι).mono fun _ => PositivePrimitiveFormula.exists_eval_eq G.bot_mem_range_step
  have left := (continuous_val_meet (ι := ι) L.placeAction.hom Y).comp'
    (continuous_lattice (ι := ι) L.toIntegralStructure n)
  have right : Continuous fun S : G.M.Sub ι => dim S := continuous_val
  have closed := isClosed_eq (left.fun_add (continuous_const (y := (n * (card ι * card κ) : ℝ))))
    (right.fun_mul (continuous_const (y := val Y + n * card κ)))
  exact dense.induction_on (p := fun S => val (meet L.placeAction.hom (L.lattice S n) Y) +
    n * (card ι * card κ) = dim S * (val Y + n * card κ)) S closed fun w => law w n Y mem

end ExactProducts
