import Gln.ForMathlib.CommutativeAlgebra.Generators
import Gln.ForMathlib.CommutativeAlgebra.Submodule.Powers
import Gln.ForMathlib.Elimination.Variety.Noether
import Gln.ForMathlib.WittJet.Weight
import Gln.ForMathlib.Elimination.Variety.Perron
import Gln.ForMathlib.LinearAlgebra.BaseChange.Basic

open MvPolynomial Set

namespace Size

variable {R R' ι κ : Type*} [CommRing R] [CommRing R']

def SameRelations (g : ℕ) (S : Set (R × R')) : Prop :=
  ∀ a ∈ smallPolyValues g S, a.1 = 0 ↔ a.2 = 0

def pairs (x : ι → R) (x' : ι → R') : Set (R × R') := range fun i => (x i, x' i)

variable {σ : GrowthScale} {s g g' : ℕ} {S T : Set (R × R')}

section

omit [CommRing R] [CommRing R']

@[simp] theorem fst_image_pairs (x : ι → R) (x' : ι → R') : Prod.fst '' pairs x x' = range x := by
  simp [pairs, ← range_comp, Function.comp_def]

@[simp] theorem snd_image_pairs (x : ι → R) (x' : ι → R') : Prod.snd '' pairs x x' = range x' := by
  simp [pairs, ← range_comp, Function.comp_def]

end

theorem SameRelations.mono (h : SameRelations g' T) (hg : g ≤ g') (hS : S ⊆ T) :
    SameRelations g S :=
  fun a ha => h a (smallPolyValues_mono hg hS ha)

theorem SameRelations.swap (h : SameRelations g S) : SameRelations g (Prod.swap '' S) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ :=
    (image_smallPolyValues (RingEquiv.prodComm (R := R) (S := R')).toRingHom).ge ha
  exact (h b hb).symm

theorem forall_mem_smallPolyValues_pairs {x : ι → R} {x' : ι → R'} {p : R × R' → Prop} :
    (∀ a ∈ smallPolyValues g (pairs x x'), p a) ↔
    ∀ P : MvPolynomial ι ℤ, PolySizeLE g P → p (aeval x P, aeval x' P) := by
  simp only [pairs, mem_smallPolyValues_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun P _ => iff_of_eq (congrArg p (Prod.ext ?_ ?_))
  · exact comp_aeval_apply _ (RingHom.fst R R').toIntAlgHom P
  · exact comp_aeval_apply _ (RingHom.snd R R').toIntAlgHom P

theorem sameRelations_pairs_iff_aeval_eq_zero {x : ι → R} {x' : ι → R'} :
    SameRelations g (pairs x x') ↔
    ∀ P : MvPolynomial ι ℤ, PolySizeLE g P → (aeval x P = 0 ↔ aeval x' P = 0) :=
  forall_mem_smallPolyValues_pairs

theorem sameRelations_image_iff_map_eq_zero {A : Type*} [CommRing A] (φ : A →+* R) (ψ : A →+* R')
    {U : Set A} :
    SameRelations g
    ((fun a => (φ a, ψ a)) '' U) ↔ ∀ a ∈ smallPolyValues g U, φ a = 0 ↔ ψ a = 0 := by
  change (∀ a ∈ smallPolyValues g (φ.prod ψ '' U), _) ↔ _
  simp [← image_smallPolyValues]

theorem sameRelations_graph_of_injective {φ : R →+* R'} (hφ : Function.Injective φ) (U : Set R) :
    SameRelations g (graphOn φ U) :=
  (sameRelations_image_iff_map_eq_zero (RingHom.id R) φ).2 fun _ _ => (map_eq_zero_iff φ hφ).symm

theorem sameRelations_graph_union_pairs_iff (φ : R →+* R') {U : Set R} {y : κ → R} {y' : κ → R'} :
    SameRelations g (graphOn φ U ∪ pairs y y') ↔
      ∀ P ∈ smallPolysOver g U κ, eval y P = 0 ↔ eval₂Hom φ y' P = 0 := by
  rw [smallPolysOver, ← sameRelations_image_iff_map_eq_zero (eval y) (eval₂Hom φ y')]
  simp [graphOn, pairs, image_union, image_image, ← range_comp, Function.comp_def]

theorem sameRelations_graph_id_union_pairs_iff {U : Set R} {y y' : κ → R} :
    SameRelations g
    (graphOn id U ∪ pairs y y') ↔ ∀ P ∈ smallPolysOver g U κ, eval y P = 0 ↔ eval y' P = 0 :=
  sameRelations_graph_union_pairs_iff (RingHom.id R)

theorem SameRelations.eq_zero_iff (h : SameRelations (σ s) S) {a : R} {a' : R'} (ha : (a, a') ∈ S) :
    a = 0 ↔ a' = 0 :=
  h _ (mem_smallPolyValues_of_mem ha)

theorem SameRelations.eq_one_iff (h : SameRelations (σ s) S) {a : R} {a' : R'} (ha : (a, a') ∈ S) :
    a = 1 ↔ a' = 1 := by
  simpa [sub_eq_zero] using
    h _ (neg_mem_smallPolyValues
      (smallPolyValues_mono (σ.one_le s) subset_rfl (one_sub_mem_smallPolyValues_one ha)))

theorem SameRelations.right_unique (h : SameRelations (σ s) S) {a : R} {b b' : R'} (hb : (a, b) ∈ S)
    (hb' : (a, b') ∈ S) : b = b' := by
  simpa [sub_eq_zero] using h _
    (smallPolyValues_mono (σ.one_le s) subset_rfl (sub_mem_smallPolyValues_one hb hb'))

theorem SameRelations.smallPolyValues (h : SameRelations (σ (s + 2)) S) :
    SameRelations (σ s) (smallPolyValues (σ s) S) :=
  fun a ha => h a (mem_smallPolyValues_trans ha Subset.rfl)

theorem SameRelations.prodMap {A A' : Type*} [CommRing A] [CommRing A'] (h : SameRelations g S)
    {φ : R →+* A} {ψ : R' →+* A'} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    SameRelations g (Prod.map φ ψ '' S) :=
  (sameRelations_image_iff_map_eq_zero (φ.comp (RingHom.fst R R'))
    (ψ.comp (RingHom.snd R R'))).2 fun a ha => by
    simpa [map_eq_zero_iff φ hφ, map_eq_zero_iff ψ hψ] using h a ha

theorem SameRelations.of_prodMap {A A' : Type*} [CommRing A] [CommRing A'] {φ : R →+* A}
    {ψ : R' →+* A'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (h : SameRelations g (Prod.map φ ψ '' S)) :
    SameRelations g S := fun a ha => by
  simpa [map_eq_zero_iff φ hφ, map_eq_zero_iff ψ hψ] using
    (sameRelations_image_iff_map_eq_zero (φ.comp (RingHom.fst R R'))
      (ψ.comp (RingHom.snd R R'))).1 h a ha

theorem SameRelations.map_eq_zero_iff (h : SameRelations g S) {P : MvPolynomial κ (R × R')}
    (hP : P ∈ smallPolysOver g S κ) :
    map (RingHom.fst R R') P = 0 ↔ map (RingHom.snd R R') P = 0 := by
  simp only [MvPolynomial.ext_iff, coeff_map, AddMonoidAlgebra.coeff_zero]
  exact forall_congr' fun m => h _ (coeff_mem_smallPolyValues hP m)

@[simp] theorem eval_pair (y : κ → R) (y' : κ → R') (P : MvPolynomial κ (R × R')) :
    eval (fun i ↦ (y i, y' i)) P = (eval₂ (.fst R R') y P, eval₂ (.snd R R') y' P) :=
  Prod.ext ((map_eval (.fst R R') ..).trans (eval_map ..))
    ((map_eval (.snd R R') ..).trans (eval_map ..))

theorem sameRelations_union_pairs_iff_eval_eq_zero {y : κ → R} {y' : κ → R'} :
    SameRelations g (S ∪ pairs y y') ↔
    ∀ P ∈ smallPolysOver g S κ,
      eval y (map (RingHom.fst R R') P) = 0 ↔ eval y' (map (RingHom.snd R R') P) = 0 := by
  simp [SameRelations, pairs, mem_smallPolyValues_union_range]

theorem SameRelations.hasSmallRelation {y : κ → R} {y' : κ → R'}
    (h : SameRelations g (S ∪ pairs y y'))
    (hy : HasSmallRelation g (Prod.fst '' S) y) : HasSmallRelation g (Prod.snd '' S) y' := by
  obtain ⟨_, small, ne, root⟩ := hy
  obtain ⟨P, hP, rfl⟩ := (image_map_smallPolysOver (RingHom.fst R R')).ge small
  exact ⟨_, (image_map_smallPolysOver (RingHom.snd R R')).le ⟨P, hP, rfl⟩,
    ((h.mono le_rfl subset_union_left).map_eq_zero_iff hP).not.1 ne,
    (sameRelations_union_pairs_iff_eval_eq_zero.1 h P hP).1 root⟩

theorem SameRelations.mem_smallRoots {a : R} {a' : R'} (h : SameRelations g (insert (a, a') S))
    (ha : a ∈ smallRoots g (Prod.fst '' S)) : a' ∈ smallRoots g (Prod.snd '' S) := by
  rw [mem_smallRoots_iff_hasSmallRelation] at ha ⊢
  exact SameRelations.hasSmallRelation (by simpa [pairs] using h) ha

theorem SameRelations.union_pairs {y : κ → R} {y' : κ → R'} (h : SameRelations g S)
    (hy : ¬ HasSmallRelation g (Prod.fst '' S) y) (hy' : ¬ HasSmallRelation g (Prod.snd '' S) y') :
    SameRelations g (S ∪ pairs y y') := by
  refine sameRelations_union_pairs_iff_eval_eq_zero.2 fun P hP => ?_
  have zero_iff := h.map_eq_zero_iff hP
  by_cases zero : map (RingHom.fst R R') P = 0
  · simp [zero, zero_iff.1 zero]
  have first := (image_map_smallPolysOver (RingHom.fst R R')).le (mem_image_of_mem _ hP)
  have second := (image_map_smallPolysOver (RingHom.snd R R')).le (mem_image_of_mem _ hP)
  exact iff_of_false (hy ⟨_, first, zero, ·⟩) (hy' ⟨_, second, zero_iff.not.1 zero, ·⟩)

theorem SameRelations.insert_of_notMem {a : R} {a' : R'} (h : SameRelations g S)
    (ha : a ∉ smallRoots g (Prod.fst '' S)) (ha' : a' ∉ smallRoots g (Prod.snd '' S)) :
    SameRelations g (insert (a, a') S) := by
  rw [mem_smallRoots_iff_hasSmallRelation] at ha ha'
  simpa [pairs] using h.union_pairs ha ha'

theorem swap_image_pairs {R R' : Type*} (x : ι → R) (x' : ι → R') :
    Prod.swap '' pairs x x' = pairs x' x :=
  (range_comp _ _).symm

end Size
