import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main

noncomputable section

section Lattices

open Gaussian Discrete Discrete.PartitionProfile Gaussian.Label Matrix ValuedModule MetricLattice
  PlaceModule
open Fintype (card)
open scoped Kronecker

namespace Products

variable {O ι ι' κ κ' : Type} [CommRing O] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

section Powers

variable {M : ValuedModule O}

def cols (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  Sub.pi ((Equiv.sigmaEquivProd κ ι).trans (.prodComm κ ι)) fun _ => S

def rows (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  Sub.pi (.sigmaEquivProd ι κ) fun _ => T

def cross (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) := cols κ S ⊓ rows ι T

@[simp] theorem mem_cols {S : M.Sub ι} {x} : x ∈ cols κ S ↔ ∀ j, (x ⟨·, j⟩) ∈ S := Sub.mem_pi

@[simp] theorem mem_rows {T : M.Sub κ} {x} : x ∈ rows ι T ↔ ∀ i, (x ⟨i, ·⟩) ∈ T := Sub.mem_pi

theorem continuous_power (e : (Σ _ : ι, κ) ≃ κ') :
    Continuous fun T : M.Sub κ => Sub.pi e fun _ => T := by
  refine (LipschitzWith.of_dist_le_mul (K := card ι) fun S T => ?_).continuous
  grw [dist_eq_relVal_add_relVal, relVal_pi_le, relVal_pi_le]
  simp [dist_eq_relVal_add_relVal, mul_add]

@[fun_prop] theorem continuous_cols : Continuous (cols (M := M) (ι := ι) κ) := continuous_power _

@[fun_prop] theorem continuous_rows : Continuous (rows (M := M) (κ := κ) ι) := continuous_power _

@[fun_prop] theorem continuous_cross : Continuous fun p : M.Sub ι × M.Sub κ => cross p.1 p.2 := by
  unfold cross
  fun_prop

theorem app_cross {N : ValuedModule O} (c : M.Hom N) (S : M.Sub ι) (T : M.Sub κ) :
    c.app (cross S T) = cross (c.app S) (c.app T) := by
  simp only [cross, cols, rows, c.app_inf, c.isLax.map_pi]

end Powers

end Products

end Lattices

section Lengths

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule Set
  RankModule
open Fintype (card)
open scoped Kronecker

namespace Products

variable {O ι κ κ' : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype κ']

def meet {M : ValuedModule O} (c : M.Action Symmetry) (X : M.Sub ι) (Y : M.Sub κ) : M.Sub (ι × κ) :=
  cross ((c (.copy 0)).app X) ((c (.copy 1)).app Y)

@[fun_prop] theorem continuous_meet {M : ValuedModule O} (c : M.Action Symmetry) :
    Continuous fun p : M.Sub ι × M.Sub κ => meet c p.1 p.2 := by
  unfold meet
  fun_prop

end Products

end Lengths

section Main

later_mathlib

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField
open Fintype (card)

namespace Products

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

def DimensionsMultiply {M : RankModule K} (c : M.Action Symmetry) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), dim (meet c S T) = dim S * dim T

variable [NumberField K]

variable
  (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

variable {𝔭} in
def LengthsMultiply {M : RankModule K} {c : M.Action Symmetry} (L : LocalLattices c 𝔭) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (n : ℕ), ∀ Y ∈ Set.Icc (L.ball n κ) (L.ball 0 κ),
    val (meet L.placeAction.hom (L.lattice S n) Y) + n * (card ι * card κ) =
      dim S * (val Y + n * card κ)

end Products

end Main
