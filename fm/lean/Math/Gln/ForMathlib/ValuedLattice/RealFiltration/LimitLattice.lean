import Gln.ForMathlib.ValuedLattice.RealFiltration.LimitMap
import Gln.ForMathlib.ValuedLattice.RealFiltration.Inner
import Gln.ForMathlib.ValuedLattice.RealFiltration.Basic

open Filter Topology CatZeroCone MetricLattice RealFiltration IsSortingLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

theorem RealFiltration.smul_truncate {L : Type*} [CompleteMetricLattice L] (x : RealFiltration L)
    (t R : ℝ≥0) : t • x.truncate R = (t • x).truncate (t * R) := by
  ext a
  obtain rfl | pos := eq_zero_or_pos t
  · simp +contextual [RealFiltration.zero_smul, step_truncate, step_zero]
  · simp [step_smul pos.ne', step_truncate, div_le_iff₀' (NNReal.coe_pos.2 pos)]

namespace EuclideanCone.Ultralimit

variable {I : Type*} {𝒰 : Ultrafilter I}

section Lattice

variable {X : I → Type*} [∀ i, CatZeroCone (X i)] [∀ i, Lattice (X i)] {x y : ∀ i, X i}
  {ξ η : Ultralimit 𝒰 X}

instance : Max (Ultralimit 𝒰 X) := ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ⊔ η.out i⟩

instance : Min (Ultralimit 𝒰 X) := ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ⊓ η.out i⟩

variable [∀ i, IsSortingLattice (X i)]

theorem Represents.sup (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ⊔ y i) (ξ ⊔ η) :=
  hx.map₂ hy dist_sup_le fun _ => sup_idem 0

theorem Represents.inf (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ⊓ y i) (ξ ⊓ η) :=
  hx.map₂ hy dist_inf_le fun _ => inf_idem 0

instance : Lattice (Ultralimit 𝒰 X) :=
  have out (ξ : Ultralimit 𝒰 X) := ξ.represents_out
  .mk'
    (sup_comm := fun ξ η => ((out ξ).sup (out η)).unique ((out η).sup (out ξ)) fun _ => sup_comm ..)
    (inf_comm := fun ξ η => ((out ξ).inf (out η)).unique ((out η).inf (out ξ)) fun _ => inf_comm ..)
    (sup_assoc := fun ξ η ζ => (((out ξ).sup (out η)).sup (out ζ)).unique
      ((out ξ).sup ((out η).sup (out ζ))) fun _ => sup_assoc ..)
    (inf_assoc := fun ξ η ζ => (((out ξ).inf (out η)).inf (out ζ)).unique
      ((out ξ).inf ((out η).inf (out ζ))) fun _ => inf_assoc ..)
    (sup_inf_self := fun ξ η =>
      ((out ξ).sup ((out ξ).inf (out η))).unique (out ξ) fun _ => sup_inf_self)
    (inf_sup_self := fun ξ η =>
      ((out ξ).inf ((out ξ).sup (out η))).unique (out ξ) fun _ => inf_sup_self)

theorem Represents.le (hx : Represents x ξ) (hy : Represents y η) (le : ∀ᶠ i in 𝒰, x i ≤ y i) :
    ξ ≤ η := by
  rw [← sup_eq_right, ← (hx.sup hy).ofFamily_eq, ← hy.ofFamily_eq]
  exact ofFamily_congr (le.mono fun _ => sup_eq_right.2)

theorem exists_represents_le (le : ξ ≤ η) :
    ∃ x y, Represents x ξ ∧ Represents y η ∧ ∀ i, x i ≤ y i :=
  ⟨_, _, inf_of_le_left le ▸ ξ.represents_out.inf η.represents_out, η.represents_out,
    fun _ => inf_le_right⟩

instance : IsSortingLattice (Ultralimit 𝒰 X) where
  sort ξ ξ' η η' :=
    have ⟨⟨hx, hx'⟩, hy, hy'⟩ := And.intro (And.intro ξ.represents_out ξ'.represents_out)
      (And.intro η.represents_out η'.represents_out)
    le_of_tendsto_of_tendsto' ((((hx.inf hy).tendsto_dist (hx'.inf hy')).pow 2).add
      (((hx.sup hy).tendsto_dist (hx'.sup hy')).pow 2))
      (((hx.tendsto_dist hx').pow 2).add ((hy.tendsto_dist hy').pow 2))
      fun _ => sort ..

end Lattice

theorem monotone_coneAdd {L : I → Type*} [∀ i, CompleteMetricLattice (L i)]
    (ζ : Ultralimit 𝒰 fun i => RealFiltration (L i)) : Monotone (· ∔ ζ) :=
  fun _ _ le =>
    have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
    (hx.coneAdd ζ.represents_out).le (hy.coneAdd ζ.represents_out)
      (.of_forall fun i => coneAdd_mono (le i) le_rfl)

variable {L : Type*} [CompleteMetricLattice L]
  {x y : I → RealFiltration L} {ξ η : Ultralimit 𝒰 fun _ => RealFiltration L}

variable (ξ) in
def translate (c : ℝ) : Ultralimit 𝒰 fun _ => RealFiltration L := ξ ∔ ofConst 𝒰 (const c)

variable (ξ) in
def truncate (R : ℝ≥0) : Ultralimit 𝒰 fun _ => RealFiltration L :=
  ξ ⊓ ofConst 𝒰 (const R) ⊔ ofConst 𝒰 (const (-R))

variable (ξ) in
def mean : ℝ := ⟪ξ, ofConst 𝒰 (const (L := L) 1)⟫

variable (ξ η) in
def relMean : ℝ := ξ.mean - (ξ ⊓ η).mean

namespace Represents

variable (hx : Represents x ξ)
include hx

theorem translate (c : ℝ) : Represents (fun i => (x i).translate c) (ξ.translate c) := by
  simpa only [coneAdd_const] using! hx.coneAdd (.const (RealFiltration.const c))

theorem truncate (R : ℝ≥0) : Represents (fun i => (x i).truncate R) (ξ.truncate R) :=
  (hx.inf (.const _)).sup (.const _)

theorem tendsto_mean : Tendsto (fun i => (x i).mean) 𝒰 (𝓝 ξ.mean) := by
  simpa only [inner_const_right, one_mul] using! hx.tendsto_inner (.const (RealFiltration.const 1))

end Represents

variable (ξ η)

theorem inner_translate (c : ℝ) : ⟪ξ, η.translate c⟫ = ⟪ξ, η⟫ + c * ξ.mean :=
  have ⟨hx, hy⟩ := And.intro ξ.represents_out η.represents_out
  tendsto_nhds_unique (hx.tendsto_inner (hy.translate c)) <| by
    simpa only [RealFiltration.inner_translate] using
      (hx.tendsto_inner hy).add (hx.tendsto_mean.const_mul c)

theorem mean_sup_add_mean_inf : (ξ ⊔ η).mean + (ξ ⊓ η).mean = ξ.mean + η.mean :=
  have ⟨hx, hy⟩ := And.intro ξ.represents_out η.represents_out
  tendsto_nhds_unique ((hx.sup hy).tendsto_mean.add (hx.inf hy).tendsto_mean) <| by
    simpa only [RealFiltration.mean_sup_add_mean_inf] using hx.tendsto_mean.add hy.tendsto_mean

theorem relMean_nonneg : 0 ≤ ξ.relMean η :=
  have ⟨hx, hy⟩ := And.intro ξ.represents_out η.represents_out
  ge_of_tendsto' (hx.tendsto_mean.sub (hx.inf hy).tendsto_mean) fun i =>
    MetricLattice.relVal_nonneg (ξ.out i) (η.out i)

theorem dist_truncate_le (R : ℝ≥0) : dist (ξ.truncate R) (η.truncate R) ≤ dist ξ η := by
  grw [truncate, truncate, dist_sup_le, dist_inf_le]
  simp

end EuclideanCone.Ultralimit
