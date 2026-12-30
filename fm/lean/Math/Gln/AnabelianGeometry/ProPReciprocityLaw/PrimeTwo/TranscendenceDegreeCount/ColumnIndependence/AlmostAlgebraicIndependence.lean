import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.Isotropy
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.RemezInequality

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Columns ProP.Count ProP.Count.Relations

theorem columnsAreIndependent : ColumnsAreIndependent := by
  intro l _ κ g r n d Ω M S τ f V _ R i centre P Q hr hc hR hf symplectic hP hM dense
  by_contra! h
  obtain ⟨t, ht⟩ : ∃ t, Nat.card {v // centre v ≠ v} * (r ^ 2 - 1) = t + d + 1 := by
    obtain ⟨T, -, -, hT⟩ := h 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hT
    exact ⟨T.card + k, by omega⟩
  obtain ⟨K, free, parameters⟩ := Columns.exists_parameters (R := fun v : Edges.Edge centre => R v)
    (fun v => isIsotropic_of_isDenseOn hr symplectic dense v) hP hf fun v => i (centre v)
  obtain ⟨Θ, lower⟩ := pow_le_of_hasRank (by omega) hc hR dense ht free
  obtain ⟨C, upper⟩ := hasRank_columnProduct (t := t + K.card) hM κ (fun v => R v) (fun c => by
    obtain ⟨T, le, h, card⟩ := h c
    choose z hz below using h
    obtain ⟨T', card', above⟩ := parameters c z
    refine ⟨T ∪ T', (T.card_union_le T').trans (by omega), fun v => ⟨z v, hz v, fun x y => mem_hull.1 ?_⟩⟩
    rw [Matrix.map_mul, Finset.coe_union]
    obtain x | x := x
    · exact hull_mono (Set.union_subset_union_left _ le) (above v x y)
    · exact hull_mono Set.subset_union_left (mem_hull.2 (below v x y))) Θ
  rw [show t + d + 1 + K.card = t + K.card + d + 1 by omega] at lower
  generalize t + K.card + d = k at lower upper
  obtain ⟨N, hN⟩ := exists_gt (C * (k + 1) ^ k)
  obtain ⟨e, he⟩ := lower N
  refine (he _ (upper _ e (Nat.mul_pos (by omega) (by omega)))).not_gt ?_
  calc C * ((k + 1) * N + 1) ^ k ≤ C * ((k + 1) * (N + 1)) ^ k := by
        gcongr
        nlinarith
    _ = C * (k + 1) ^ k * (N + 1) ^ k := by rw [mul_pow, mul_assoc]
    _ < (N + 1) * (N + 1) ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := (pow_succ' _ _).symm

end MainClauses.AnabelianReciprocity.ProP.Two.Count
