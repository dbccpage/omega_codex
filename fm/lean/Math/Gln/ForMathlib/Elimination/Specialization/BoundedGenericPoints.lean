import Gln.ForMathlib.Elimination.Root.Family
import Gln.ForMathlib.Elimination.Specialization.TranscendenceBasis
import Gln.ForMathlib.Field.Embedding
import Gln.ForMathlib.Field.Transcendence.Basis
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.Place.SpecializationExtension

open MvPolynomial Set Size

namespace FunctionField.Specialization

variable {K F ι : Type*} [Field K] [Field F]
  {z : Specialization K F} {σ : GrowthScale} {s g g' : ℕ} {B Y : Set K} {a : K}

theorem image_smallPolyValues (hY : Y ⊆ z.domain) :
    z '' smallPolyValues g Y = smallPolyValues g (z '' Y) := by
  lift Y to Set z.domain using hY
  rw [← Subring.coe_subtype, ← Size.image_smallPolyValues, image_image, image_image]
  exact Size.image_smallPolyValues z.toRingHom

theorem map_mem_smallPolyValues (hY : Y ⊆ z.domain) (ha : a ∈ smallPolyValues g Y) :
    z a ∈ smallPolyValues g (z '' Y) :=
  (image_smallPolyValues hY).le (mem_image_of_mem _ ha)

structure IsGenericUpTo (z : Specialization K F) (g : ℕ) (B : Set K) : Prop where
  subset : B ⊆ z.domain
  smallRoots_subset : smallRoots g B ⊆ z.domain
  eq_zero_of_map_eq_zero ⦃a : K⦄ (ha : a ∈ smallPolyValues g B) (zero : z a = 0) : a = 0

theorem isGenericUpTo_of_smallRoots_subset {t : ℕ} (h : smallRoots (σ t) B ⊆ z.domain)
    (hs : s < t := by omega) :
    z.IsGenericUpTo (σ s) B := by
  have subset : B ⊆ z.domain := fun b hb ↦ h (mem_smallRoots_of_mem hb)
  refine ⟨subset, fun a ha ↦ h (mem_smallRoots_of_le ha hs.le),
    fun a ha ↦ not_imp_not.1 fun ne ↦ ?_⟩
  have inverse : a⁻¹ ∈ smallRoots (σ (s + 1)) B := mem_smallRoots_of_mem_boundedFractions
    ⟨1, one_mem_smallPolyValues, a, ha, ne, mul_inv_cancel₀ ne⟩
  exact z.map_ne_zero (smallPolyValues_subset_subring subset ha)
    (h (mem_smallRoots_of_le inverse hs)) ne

namespace IsGenericUpTo

theorem mono (h : z.IsGenericUpTo g' B) (hg : g ≤ g') (hY : Y ⊆ B) : z.IsGenericUpTo g Y :=
  ⟨hY.trans h.subset, (smallRoots_mono hg hY).trans h.smallRoots_subset,
    fun _ ha ↦ h.eq_zero_of_map_eq_zero (smallPolyValues_mono hg hY ha)⟩

theorem sameRelations (h : z.IsGenericUpTo g B) : SameRelations g (graphOn z B) := by
  lift B to Set z.domain using h.subset
  rw [graphOn, image_image]
  refine (sameRelations_image_iff_map_eq_zero z.domain.subtype z.toRingHom).2 fun a ha ↦ ?_
  exact ⟨fun zero ↦ by simp_all,
    h.eq_zero_of_map_eq_zero (Size.map_mem_smallPolyValues z.domain.subtype (mapsTo_image ..) ha)⟩

theorem hasSmallRelation (h : z.IsGenericUpTo g B) {u : ι → K} (hu : ∀ i, u i ∈ z.domain)
    {P : MvPolynomial ι K} (hP : P ∈ smallPolysOver g B ι) (ne : P ≠ 0) (zero : z (eval u P) = 0) :
    HasSmallRelation g (z '' B) (z ∘ u) := by
  lift B to Set z.domain using h.subset
  lift u to ι → z.domain using hu
  obtain ⟨Q, hQ, rfl⟩ := (image_map_smallPolysOver z.domain.subtype).ge hP
  have root : eval₂ z.toRingHom (z.toRingHom ∘ u) Q = 0 := by
    rwa [← eval₂_comp, IsRingHomOn.toRingHom_apply, ← Subring.subtype_apply, map_eval]
  have generic : ∀ a ∈ smallPolyValues g B, z.toRingHom a = 0 → a = 0 := fun a ha zero ↦
    Subtype.ext <| h.eq_zero_of_map_eq_zero
      (Size.map_mem_smallPolyValues z.domain.subtype (mapsTo_image ..) ha) zero
  rw [image_image]
  exact (hasSmallRelation_image_iff generic).2 ⟨Q, hQ, ne_zero_of_map ne, root⟩

theorem val_mem_smallRoots (h : z.IsGenericUpTo g B) (ha : a ∈ smallRoots g B) :
    z a ∈ smallRoots g (z '' B) := by
  obtain ⟨P, hP, ne, root⟩ := mem_smallRoots_iff_hasSmallRelation.1 ha
  exact mem_smallRoots_iff_hasSmallRelation.2
    (h.hasSmallRelation (fun _ ↦ h.smallRoots_subset ha) hP ne (by simp [root]))

theorem injOn (h : z.IsGenericUpTo (σ s) B) : InjOn z B := fun a ha b hb eq ↦
  h.sameRelations.swap.right_unique ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, Prod.ext eq.symm rfl⟩

theorem mem_smallRoots_of_map_mem_smallRoots (h : z.IsGenericUpTo g B) (sub : insert a Y ⊆ B)
    (ha : z a ∈ smallRoots g (z '' Y)) : a ∈ smallRoots g Y := by
  have alike := (h.sameRelations.mono le_rfl (image_mono sub)).swap
  rw [image_insert_eq, image_insert_eq] at alike
  simpa [image_image] using alike.mem_smallRoots (by simpa [image_image])

theorem union (h : z.IsGenericUpTo (σ (s + 11)) B) (finite : Y.Finite) (card : Y.ncard ≤ σ.dim s)
    (small : Y ⊆ smallRoots (σ s) B) : z.IsGenericUpTo (σ s) (B ∪ Y) :=
  isGenericUpTo_of_smallRoots_subset (t := s + 1) fun _ ha ↦
    h.smallRoots_subset (mem_smallRoots_trans finite (by small) ha (by small))

theorem exists_apply_eq [IsAlgClosed K] (tame : z.IsGenericUpTo g B)
    {x : F} (hx : x ∈ smallRoots g (z '' B)) : ∃ a ∈ smallRoots g B, z a = x := by
  lift B to Set z.domain using tame.subset
  rw [image_image] at hx
  obtain ⟨_, hQ, map_ne, root⟩ := hx
  obtain ⟨P, hP, rfl⟩ := (image_polynomialMap_smallPolyValues z.toRingHom).ge hQ
  have ne : P ≠ 0 := fun zero ↦ map_ne (by simp [zero])
  have small {a : K} (ha : Polynomial.aeval a P = 0) : a ∈ smallRoots g (z.domain.subtype '' B) :=
    ⟨P.map z.domain.subtype, (image_polynomialMap_smallPolyValues _).le (mem_image_of_mem _ hP),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).2 ne,
      by rwa [Polynomial.IsRoot, Polynomial.eval_map]⟩
  have splits : P.Splits := .of_splits_algebraMap (A := K) (IsAlgClosed.splits _) fun a ha ↦
    ⟨⟨a, tame.smallRoots_subset (small (Polynomial.aeval_eq_zero_of_mem_rootSet ha))⟩, rfl⟩
  have mem : x ∈ P.roots.map z.toRingHom := by
    rwa [← splits.roots_map_of_ne_zero map_ne, Polynomial.mem_roots map_ne]
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 mem
  exact ⟨a, (map_mem_smallRoots_iff z.domain.subtype_injective).2
    ⟨P, hP, ne, Polynomial.isRoot_of_mem_roots ha⟩, rfl⟩

theorem exists_point_comp_eq [IsAlgClosed K] {t : ℕ} {u : ι → K}
    (tame : z.IsGenericUpTo (σ t) (B ∪ range u)) {κ : Type*} {T : ι → κ} {x : κ → F}
    (value : z ∘ u = x ∘ T) (root : ∀ i, x i ∈ smallRoots (σ s) (z '' B ∪ range (x ∘ T)))
    (le : s ≤ t := by omega) :
    ∃ w, w ∘ T = u ∧ z ∘ w = x ∧ ∀ i, w i ∈ smallRoots (σ s) (B ∪ range u) := by
  have values : z '' (B ∪ range u) = z '' B ∪ range (x ∘ T) := by
    rw [image_union, ← range_comp, value]
  replace value (j) : z (u j) = x (T j) := congrFun value j
  have lifts (i) : ∃ a, (∀ j, T j = i → a = u j) ∧ z a = x i ∧
      a ∈ smallRoots (σ s) (B ∪ range u) := by
    obtain ⟨j, rfl⟩ | other := em (i ∈ range T)
    ·
      have same (l) (eq : T l = T j) : u j = u l :=
        tame.injOn (by simp) (by simp) (by rw [value, value, eq])
      exact ⟨u j, same, value j, mem_smallRoots_of_mem (by simp)⟩
    ·
      obtain ⟨a, small, eq⟩ := (tame.mono (σ.mono le) le_rfl).exists_apply_eq (values ▸ root i)
      exact ⟨a, fun j eq ↦ absurd ⟨j, eq⟩ other, eq, small⟩
  choose w parameters eq small using lifts
  exact ⟨w, funext fun j ↦ parameters _ j rfl, funext eq, small⟩

end IsGenericUpTo

end FunctionField.Specialization

namespace FunctionField.PlaceOver

variable {k K F : Type*} [CommRing k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  (π : PlaceOver k K F) {g : ℕ} {B : Set K}

theorem isGenericUpTo (hB : B ⊆ π.toSpecialization.domain)
    (eq_zero : ∀ a ∈ smallPolyValues g B, π.toSpecialization a = 0 → a = 0) :
    π.toSpecialization.IsGenericUpTo g B := by
  refine ⟨hB, fun a ⟨P, hP, ne, root⟩ ↦ ?_, eq_zero⟩
  have small (i) : P.coeff i ∈ smallPolyValues g B := polynomial_coeff_mem_smallPolyValues hP i
  have coeff_mem (i) : P.coeff i ∈ π.ring := smallPolyValues_subset_subring hB (small i)
  have leading : π.toSpecialization P.leadingCoeff ≠ 0 := mt (eq_zero _ (small _)) (by simpa)
  exact π.ring.mem_of_root_of_valuation_leadingCoeff_eq_one (φ := .id K) coeff_mem
    ((π.valuation_eq_one_iff_toSpecialization_ne_zero (coeff_mem _)).2 leading) root

theorem isGenericUpTo_union_range {ι : Type*} {u : ι → K} (h : π.toSpecialization.IsGenericUpTo g B)
    (hu : ∀ i, u i ∈ π.toSpecialization.domain)
    (free : ¬ HasSmallRelation g (π.toSpecialization '' B) (π.toSpecialization ∘ u)) :
    π.toSpecialization.IsGenericUpTo g (B ∪ range u) := by
  refine π.isGenericUpTo (union_subset h.subset (range_subset_iff.2 hu)) fun a ha zero ↦ ?_
  obtain ⟨P, hP, rfl⟩ := mem_smallPolyValues_union_range.1 ha
  obtain rfl : P = 0 := by_contra fun ne ↦ free (h.hasSmallRelation hu hP ne zero)
  exact map_zero _

end FunctionField.PlaceOver

namespace Size

open FunctionField IntermediateField Cardinal

variable {k K F κ ι : Type*} [Field k] [Field K] [Field F] [Algebra k K]
  [Algebra k F] {σ : GrowthScale} {s g : ℕ} {S : Set k}
  {T : κ → ι} {W : ι → K} {x : ι → F}

theorem isTranscendenceBasis_of_mem_smallRoots {u : κ → K} (free : AlgebraicIndependent k u)
    (top : adjoin k (range W) = ⊤)
    (root : ∀ i, W i ∈ smallRoots g (algebraMap k K '' S ∪ range u)) :
    IsTranscendenceBasis k u :=
  free.isTranscendenceBasis_iff_isAlgebraic.2 <| Subalgebra.isAlgebraic_of_adjoin_eq_top _ top <|
    forall_mem_range.2 fun i ↦
      isAlgebraic_adjoin_of_mem_smallRoots_union (image_subset_range ..) (root i)

theorem _root_.SpecializesOver.exists_isGenericUpTo {E : Type*} [Field E]
    [IsAlgClosed E] [Algebra k E]
    (h : SpecializesOver k W x) (φ : F →ₐ[k] E)
    (free : ¬ HasSmallRelation g (algebraMap k F '' S) (x ∘ T)) :
    ∃ π : PlaceOver k K E, π.toSpecialization ∘ W = φ ∘ x ∧
      π.toSpecialization.IsGenericUpTo g (algebraMap k K '' S ∪ range (W ∘ T)) := by
  obtain ⟨π, hπ⟩ := (h.trans (.algHom_comp x φ)).exists_placeOver
  have constants : π.toSpecialization.IsGenericUpTo g (algebraMap k K '' S) :=
    π.isGenericUpTo (image_subset_iff.2 fun c _ ↦ π.algebraMap_mem c)
      (by simp [← Size.image_smallPolyValues])
  refine ⟨π, funext fun i ↦ (hπ i).2, π.isGenericUpTo_union_range constants (fun _ ↦ (hπ _).1) ?_⟩
  simpa [image_image, Function.comp_def, hπ] using
    mt (hasSmallRelation_map_iff φ.toRingHom.injective).1 free

variable (k K) in
theorem exists_placeOver_isGenericUpTo [IsAlgClosed K] [IsAlgClosed F]
    (large : ℵ₀ ≤ Algebra.trdeg k K)
    [Fintype ι] (card : Fintype.card ι ≤ σ.dim s) (x : ι → F) (c : ℕ) :
    ∃ t ∈ Icc s (s + (c + 21) * Fintype.card ι), ∃ (π : PlaceOver k K F) (W : ι → K),
      π.toSpecialization ∘ W = x ∧ π.toSpecialization.IsGenericUpTo (σ (t + c)) (range W) ∧
        ∃ (d : ℕ) (T : Fin d → ι), AlgebraicIndependent k (W ∘ T) ∧
          ∀ i, W i ∈ smallRoots (σ t) (range (W ∘ T)) := by
  obtain ⟨t, level : t ∈ Icc s (s + (c + 21) * Fintype.card ι), d, T, -,
      root : ∀ i, x i ∈ smallRoots (σ t) (∅ ∪ range (x ∘ T)),
      free : ¬ HasSmallRelation (σ (t + c + 11)) ∅ (x ∘ T)⟩ :=
    exists_comp_not_hasSmallRelation (σ := σ) (s := s) (fun _ ↦ ∅) x (c + 11)
  obtain ⟨u, hu : AlgebraicIndependent k u⟩ :=
    Algebra.exists_algebraicIndependent_of_le_trdeg (n := d) (natCast_le_aleph0.trans large)
  obtain ⟨π, value, on_u⟩ : ∃ π : PlaceOver k K F, π.toSpecialization ∘ u = x ∘ T ∧
      π.toSpecialization.IsGenericUpTo (σ (t + c + 11)) (range u) := by
    simpa using (hu.specializesOver (x ∘ T)).exists_isGenericUpTo (S := ∅) (T := id) (.id k F)
      (by simpa using free)
  obtain ⟨W, rfl, point, lifted⟩ : ∃ W : ι → K, W ∘ T = u ∧ π.toSpecialization ∘ W = x ∧
      ∀ i, W i ∈ smallRoots (σ t) (range u) := by
    rw [← empty_union (range u)] at on_u ⊢
    exact on_u.exists_point_comp_eq (s := t) value (by simpa using root)
  have few : (range W).ncard ≤ σ.dim (t + c) := calc
    _ ≤ Fintype.card ι := ncard_range_le_card W
    _ ≤ σ.dim s := card
    _ ≤ σ.dim (t + c) := σ.dim_mono (le_add_right level.1)
  have roots : range W ⊆ smallRoots (σ (t + c)) (range (W ∘ T)) := by small
  have on_W : π.toSpecialization.IsGenericUpTo (σ (t + c)) (range W) :=
    (on_u.union (finite_range W) few roots).mono le_rfl subset_union_right
  exact ⟨t, level, π, W, point, on_W, d, T, hu, lifted⟩

end Size
