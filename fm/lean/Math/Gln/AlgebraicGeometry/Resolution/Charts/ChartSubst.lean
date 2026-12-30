import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace Hironaka

theorem coordSubspaceIdeal_empty (k : Type u) [Field k] (m : ℕ) :
    coordSubspaceIdeal k m (∅ : Finset (Fin m)) = ⊥ := by
  rw [coordSubspaceIdeal_eq]
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  ext U
  simp [Ideal.map_bot]

theorem coordSubspaceIdeal_singleton (k : Type u) [Field k] (m : ℕ) (j : Fin m) :
    coordSubspaceIdeal k m {j} =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)}) := by
  have h : ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
      (({j} : Finset (Fin m)) : Set (Fin m))) =
      {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)} := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [coordSubspaceIdeal_eq, h]

def substMap (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    affineSpaceOver k m ⟶ affineSpaceOver k m :=
  AffineSpace.homOfVector (affineSpaceStruct k m)
    (fun i : ULift.{u} (Fin m) =>
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem substMap_comp_struct (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    substMap k m S s ≫ affineSpaceStruct k m = affineSpaceStruct k m := by
  apply AffineSpace.homOfVector_over

@[simp]
theorem substMap_appTop_coord (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (i : ULift.{u} (Fin m)) :
    (substMap k m S s).appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  exact AffineSpace.homOfVector_appTop_coord ..

theorem substMap_appTop_coord_of_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (substMap k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) *
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : (ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s := ⟨hj, hjs⟩
  rw [substMap_appTop_coord k m S s (ULift.up j : ULift.{u} (Fin m)), if_pos hc]

theorem substMap_appTop_coord_self (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) :
    (substMap k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : ¬ ((ULift.up s : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up s : ULift.{u} (Fin m)).down ≠ s) := by
    rintro ⟨-, h⟩
    exact h rfl
  rw [substMap_appTop_coord k m S s (ULift.up s : ULift.{u} (Fin m)), if_neg hc]

theorem substMap_appTop_coord_of_not_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (substMap k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) := by
  have hc : ¬ ((ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s) := fun h => hj h.1
  rw [substMap_appTop_coord k m S s (ULift.up j : ULift.{u} (Fin m)), if_neg hc]

theorem comap_substMap_coordSubspaceIdeal_singleton_of_mem (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (coordSubspaceIdeal k m {j}).comap (substMap k m S s) =
      coordSubspaceIdeal k m {j} * coordSubspaceIdeal k m {s} := by
  rw [coordSubspaceIdeal_singleton, coordSubspaceIdeal_singleton,
    Scheme.IdealSheafData.comap_ofIdealTop_res,
    ← Scheme.IdealSheafData.ofIdealTop_mul, Ideal.map_span, Set.image_singleton,
    substMap_appTop_coord_of_mem k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]

theorem comap_substMap_coordSubspaceIdeal_singleton_self (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    (coordSubspaceIdeal k m {s}).comap (substMap k m S s) = coordSubspaceIdeal k m {s} := by
  rw [coordSubspaceIdeal_singleton, Scheme.IdealSheafData.comap_ofIdealTop_res,
    Ideal.map_span, Set.image_singleton, substMap_appTop_coord_self k m S s]

theorem comap_substMap_coordSubspaceIdeal_singleton_of_not_mem (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (coordSubspaceIdeal k m {j}).comap (substMap k m S s) = coordSubspaceIdeal k m {j} := by
  rw [coordSubspaceIdeal_singleton, Scheme.IdealSheafData.comap_ofIdealTop_res,
    Ideal.map_span, Set.image_singleton, substMap_appTop_coord_of_not_mem k m S s j hj]

theorem comap_substMap_coordSubspaceIdeal_self (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    (coordSubspaceIdeal k m S).comap (substMap k m S s) = coordSubspaceIdeal k m {s} := by
  have key : Ideal.map ((substMap k m S s).appTop.hom)
      (Ideal.span
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m)))) =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      show (substMap k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ∈
          Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)}
      by_cases h : i = s
      · have h2 : (substMap k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
          rw [h]
          exact substMap_appTop_coord_self k m S s
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      · rw [substMap_appTop_coord_of_mem k m S s i hiS h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : (substMap k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) ∈
          ((substMap k m S s).appTop.hom ''
            ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
              (S : Set (Fin m)))) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hs))
      rw [substMap_appTop_coord_self k m S s] at hmem
      exact Ideal.subset_span hmem
  rw [coordSubspaceIdeal_eq, Scheme.IdealSheafData.comap_ofIdealTop_res, key,
    coordSubspaceIdeal_singleton]

theorem comap_coordIdeal_of_substMap {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleChart p U m) (c₁ : EtaleChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ substMap k m S s = g ≫ c.map) (T : Finset (Fin m)) :
    (c.coordIdeal T).comap g =
      ((coordSubspaceIdeal k m T).comap (substMap k m S s)).comap c₁.map := by
  rw [EtaleChart.coordIdeal_eq, ← Scheme.IdealSheafData.comap_comp, ← hg,
    Scheme.IdealSheafData.comap_comp]

theorem comap_coordIdeal_singleton_of_mem {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleChart p U m) (c₁ : EtaleChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ substMap k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (c.coordIdeal {j}).comap g = c₁.coordIdeal {j} * c₁.coordIdeal {s} := by
  rw [comap_coordIdeal_of_substMap c c₁ g hg {j},
    comap_substMap_coordSubspaceIdeal_singleton_of_mem k m S s j hj hjs,
    Scheme.IdealSheafData.comap_mul_res]
  rfl

theorem comap_coordIdeal_singleton_self {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleChart p U m) (c₁ : EtaleChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ substMap k m S s = g ≫ c.map) :
    (c.coordIdeal {s}).comap g = c₁.coordIdeal {s} := by
  rw [comap_coordIdeal_of_substMap c c₁ g hg {s},
    comap_substMap_coordSubspaceIdeal_singleton_self k m S s]
  rfl

theorem comap_coordIdeal_singleton_of_not_mem {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleChart p U m) (c₁ : EtaleChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ substMap k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∉ S) :
    (c.coordIdeal {j}).comap g = c₁.coordIdeal {j} := by
  rw [comap_coordIdeal_of_substMap c c₁ g hg {j},
    comap_substMap_coordSubspaceIdeal_singleton_of_not_mem k m S s j hj]
  rfl

theorem comap_coordIdeal_center {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleChart p U m) (c₁ : EtaleChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ substMap k m S s = g ≫ c.map) (hs : s ∈ S) :
    (c.coordIdeal S).comap g = c₁.coordIdeal {s} := by
  rw [comap_coordIdeal_of_substMap c c₁ g hg S,
    comap_substMap_coordSubspaceIdeal_self k m S s hs]
  rfl

end Hironaka

end
