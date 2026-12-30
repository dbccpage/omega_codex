import Gln.ForMathlib.Elimination.Specialization.Bounds
import Gln.ForMathlib.Field.Transcendence.Basis
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.Place.SpecializationExtension
later_mathlib

open Set FunctionField

namespace Size

variable {σ : GrowthScale} {s t g : ℕ} {K K' ι : Type*} [Field K] [Field K']
  {O : ValuationSubring K} {O' : ValuationSubring K'} {G : Set (K × K')}

theorem forall_mem_boundedFractions_image {F : Type*} [Field F] (φ : F →+* K) (ψ : F →+* K')
    {S : Set F} {p : K × K' → Prop} : (∀ e ∈ boundedFractions g (φ.prod ψ '' S), p e) ↔
      ∀ e ∈ boundedFractions g S, p (φ e, ψ e) := by
  have alike : SameRelations g (φ.prod ψ '' S) :=
    (sameRelations_image_iff_map_eq_zero φ ψ).2 (by simp)
  simp only [alike.smallFractions_eq_image2_div, ← image_smallPolyValues, boundedFractions_eq_div,
    forall_mem_image2, forall_mem_image, map_div₀, RingHom.prod_apply, Prod.mk_div_mk]

theorem pair_mem_boundedFractions {z : ι → K} {z' : ι → K'} (i : ι) :
    (z i, z' i) ∈ boundedFractions (σ s) (G ∪ pairs z z') :=
  mem_boundedFractions_of_mem_smallPolyValues (mem_smallPolyValues_of_mem (.inr ⟨i, rfl⟩))

local notation "v" => O.valuation
local notation "v'" => O'.valuation

variable (O O' G g) in
@[mk_iff]
structure PreservesIntegrality : Prop where
  sameRelations : SameRelations g G
  mem : ∀ x ∈ boundedFractions g G, x.1 ∈ O → x.2 ∈ O'

theorem PreservesIntegrality.valuation_le (h : PreservesIntegrality g O O' G) {p q : K × K'}
    (hp : p ∈ smallPolyValues g G) (hq : q ∈ smallPolyValues g G) (le : v p.1 ≤ v q.1) :
    v' p.2 ≤ v' q.2 := by
  obtain zero | ne := eq_or_ne q.2 0
  · simpa [zero, (h.sameRelations q hq).2 zero, h.sameRelations p hp] using le
  · have fraction : p.1 / q.1 ∈ O → p.2 / q.2 ∈ O' :=
      h.mem _ (h.sameRelations.smallFractions_eq_image2_div.ge ⟨p, hp, q, hq, rfl⟩)
    simpa [← ValuationSubring.valuation_le_one_iff, div_le_one_of_le₀ le,
      div_le_one₀ (O'.valuation.pos_iff.2 ne)]
      using fraction

open MvPolynomial in
theorem preservesIntegrality_pairs {x : ι → K} {x' : ι → K'} :
    PreservesIntegrality g O O' (pairs x x') ↔ SameRelations g (pairs x x') ∧
    ∀ P : MvPolynomial ι ℤ, PolySizeLE g P → ∀ Q : MvPolynomial ι ℤ, PolySizeLE g Q →
      aeval x P / aeval x Q ∈ O → aeval x' P / aeval x' Q ∈ O' := by
  refine (preservesIntegrality_iff ..).trans (and_congr_right fun alike ↦ ?_)
  simp only [alike.smallFractions_eq_image2_div, forall_mem_image2,
    forall_mem_smallPolyValues_pairs,
    Prod.mk_div_mk]

variable [IsAlgClosed K] [Fintype ι] (hσ : σ.Absorbs id)
include hσ

section Extension

variable [IsAlgClosed K'] (finite : G.Finite) (card : Fintype.card ι ≤ σ t)
include finite card

theorem SameRelations.exists_union_pairs_valuation_le (alike : SameRelations (σ (t + 11)) G)
    {a : K} {b : K'} (ne : b ≠ 0) (obeys : ∀ x ∈ Size.boundedFractions (σ (t + 11)) G,
      ∀ k ≤ σ (t + 11), v x.1 ≤ v a ^ k → v' x.2 ≤ v' b ^ k)
    (le : t + 10 ≤ s) (few : G.ncard + Fintype.card ι ≤ σ s) (z : ι → K) :
    ∃ z', range z' ⊆ smallRoots (σ (s + 21)) (insert b (Prod.snd '' G)) ∧
      PreservesIntegrality (σ t) O O' (G ∪ pairs z z') ∧ ∀ i, z i = a → v' (z' i) ≤ v' b := by
  let ℬ : PartnerBounds K K' O.ValueGroup O'.ValueGroup (σ (s + 9)) :=
    { abs := v, abs' := v', bounds := {(a, b)}, tolerance := 1, finite := (by simp)
      ne_zero := (by simpa), one_le := le_rfl
      exists_le := ⟨1, mem_insert .., by
        simpa [boundedElements] using ⟨smallPolyValues_subset_subring (B := O) le_rfl,
          smallPolyValues_subset_subring (B := O') le_rfl⟩⟩ }
  have start : ℬ.RespectsBounds (σ (t + 11)) G := ⟨alike, by simpa [ℬ] using obeys⟩
  obtain ⟨z', extended, roots⟩ := start.exists_union_pairs hσ finite card le few z
  have small : range z' ⊆ smallRoots (σ (s + 21)) (insert b (Prod.snd '' G)) := by
    simpa [ℬ, image_insert_eq] using roots
  have keeps : ∀ x ∈ Size.boundedFractions (σ t) (G ∪ pairs z z'),
      ∀ k ≤ σ t, v x.1 ≤ v a ^ k → v' x.2 ≤ v' b ^ k := by
    simpa [ℬ] using extended.le
  have integral : PreservesIntegrality (σ t) O O' (G ∪ pairs z z') :=
    ⟨extended.sameRelations, fun x hx ↦ by simpa using keeps x hx 0⟩
  have bound (i) (eq : z i = a) : v' (z' i) ≤ v' b := by
    simpa [eq] using keeps _ (pair_mem_boundedFractions i) 1 (σ.one_le t)
  exact ⟨z', small, integral, bound⟩

theorem PreservesIntegrality.exists_union_pairs (h : PreservesIntegrality (σ (t + 11)) O O' G)
    (z : ι → K) : ∃ z', PreservesIntegrality (σ t) O O' (G ∪ pairs z z') := by
  let s := t + 10 + (G.ncard + Fintype.card ι)
  obtain ⟨z', -, keeps, -⟩ := h.sameRelations.exists_union_pairs_valuation_le hσ finite card
    (a := 1) one_ne_zero (fun x hx _ _ ↦ by simpa using h.mem x hx) (s := s) le_self_add
    (le_add_self.trans σ.strictMono.le_apply) z
  exact ⟨z', keeps⟩

end Extension

section Constants

variable [IsAlgClosed K'] {F : Type*} [Field F]

theorem exists_preservesIntegrality_valuation_le {S : Set F} (hS : S.Finite)
    (card : S.ncard + Fintype.card ι ≤ σ s) (φ : F →+* K) (ψ : F →+* K') {a : K} {b : K'}
    (ne : b ≠ 0) (fits : ∀ e ∈ boundedFractions (σ (s + 11)) S, ∀ k ≤ σ (s + 11),
      v (φ e) ≤ v a ^ k → v' (ψ e) ≤ v' b ^ k) (z : ι → K) :
    ∃ z', range z' ⊆ smallRoots (σ (s + 31)) (insert b (ψ '' S)) ∧
      PreservesIntegrality (σ s) O O' (φ.prod ψ '' S ∪ pairs z z') ∧
        ∀ i, z i = a → v' (z' i) ≤ v' b := by
  have alike : SameRelations (σ (s + 11)) (φ.prod ψ '' S) :=
    (sameRelations_image_iff_map_eq_zero φ ψ).2 (by simp)
  simpa [image_image] using alike.exists_union_pairs_valuation_le hσ (hS.image _) (by omega) ne
    ((forall_mem_boundedFractions_image φ ψ).2 fits) le_rfl
    (by grw [ncard_image_le hS]; small) z

variable (O) in
theorem exists_preservesIntegrality_comap {S : Set K'} (hS : S.Finite)
    (card : S.ncard + Fintype.card ι ≤ σ s) (φ : K' →+* K) (z : ι → K) :
    ∃ z', range z' ⊆ smallRoots (σ (s + 42)) S ∧
      PreservesIntegrality (σ s) O (O.comap φ) (φ.prod (.id K') '' S ∪ pairs z z') := by
  obtain ⟨z', small, keeps, -⟩ := exists_preservesIntegrality_valuation_le (O := O)
    (O' := O.comap φ) hσ hS card φ (.id K') (a := 1) one_ne_zero (by simp) z
  have constants : insert 1 S ⊆ smallPolyValues (σ (s + 31)) S := by small
  exact ⟨z', fun y hy ↦ by
    small [mem_smallRoots_of_subset_smallPolyValues (by simpa using small hy) constants], keeps⟩

end Constants

omit [IsAlgClosed K] in
theorem exists_small_point_valuation_coord_le {F : Type} [Field F] [IsAlgClosed F]
    {U : ValuationSubring F} {S : Set F} (hS : S.Finite) (card : S.ncard + Fintype.card ι ≤ σ s)
    {z : ι → F} {i : ι}
    (large : ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (V : ValuationSubring Ω), V.IsOver F →
      ∀ z', PreservesIntegrality (σ s) U V (graphOn (algebraMap F Ω) S ∪ pairs z z') →
        1 ≤ V.valuation (z' i)) :
    ∃ z', range z' ⊆ smallRoots (σ (s + 50)) S ∧ U.valuation (z' i) ≤ U.valuation (z i) ∧
      PreservesIntegrality (σ s) U U (graphOn (RingHom.id F) S ∪ pairs z z') := by
  let w := U.valuation
  obtain ⟨b, ⟨small, b_le⟩, largest⟩ :=
    exists_max_image {y ∈ smallRoots (σ (s + 31)) S | w y ≤ w (z i)} w
      ((finite_smallRoots hS).sep _) ⟨0, zero_mem_smallRoots, by simp⟩
  have fits (e) (he : e ∈ boundedFractions (σ (s + 11)) S) (k) (hk : k ≤ σ (s + 11))
      (le : w e ≤ w (z i) ^ k) : w e ≤ w b ^ k := by
    obtain rfl | pos := k.eq_zero_or_pos
    · simpa using le
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e pos
    have root : y ∈ smallRoots (σ (s + 31)) S := by
      small [mem_smallRoots_of_pow_mem_smallRoots
        (mem_smallRoots_of_mem_boundedFractions he) pos (by small)]
    simp only [map_pow, pow_le_pow_iff_left₀ zero_le zero_le pos.ne'] at le ⊢
    exact largest y ⟨root, le⟩
  have ne : b ≠ 0 := by
    rintro rfl
    obtain ⟨Ω, _, _, _, ε, free⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra F Ω) (_ : IsAlgClosed Ω)
        (ε : Unit → Ω), AlgebraicIndependent F ε :=
      ⟨_, _, _, inferInstance, _, MvPolynomial.algebraicIndependent_X_algebraicClosure ..⟩
    obtain ⟨π, hπ⟩ := (free.specializesOver (0 : Unit → F)).exists_placeOver
    have ε_lt : π.ring.valuation (ε ()) < 1 :=
      (π.toSpecialization_eq_zero_iff (hπ ()).1).1 (hπ ()).2
    have zero (e : F) (k) (le : w e ≤ w 0 ^ k) :
        π.ring.valuation (algebraMap F Ω e) ≤ π.ring.valuation (ε ()) ^ k := by
      cases k <;> simp_all [π.algebraMap_mem e]
    obtain ⟨z', -, keeps, le⟩ := exists_preservesIntegrality_valuation_le hσ hS card (.id F)
      (algebraMap F Ω) (free.ne_zero ()) (fun e he k hk le ↦ zero e k (fits e he k hk le)) z
    exact ((le i rfl).trans_lt ε_lt).not_ge (large Ω π.ring π.algebraMap_mem z' keeps)
  obtain ⟨z', z'_small, keeps, le⟩ :=
    exists_preservesIntegrality_valuation_le hσ hS card (.id F) (.id F) ne fits z
  have over_b : range z' ⊆ smallRoots (σ (s + 31)) (insert b S) := by simpa using z'_small
  exact ⟨z', fun y hy ↦ by small [mem_smallRoots_insert_trans (over_b hy) small],
    (le i rfl).trans b_le, keeps⟩

end Size
