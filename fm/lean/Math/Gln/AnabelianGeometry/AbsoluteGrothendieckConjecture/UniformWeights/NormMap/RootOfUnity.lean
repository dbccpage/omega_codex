import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nr_idx_open {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F}
    (hV : IsOpen (V : Set F)) (h : OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p V W) : IsOpen (W : Set F) := by
  obtain ⟨hle, ch, hlc, -, hiff⟩ := h
  have h1 : IsOpen ((Subtype.val : V → F) '' (ch ⁻¹' {1})) :=
    hV.isOpenMap_subtype_val _ (hlc.isOpen_fiber 1)
  convert h1 using 1
  ext y
  constructor
  · intro hy
    exact ⟨⟨y, hle hy⟩, (hiff ⟨y, hle hy⟩).mp hy, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (hiff v).mpr hv

theorem nr_compact {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    {W : Subgroup F} (hW : IsOpen (W : Set F)) : CompactSpace W :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen W hW).isCompact

theorem nr_cont_of_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] {q : X → Y} (hq : Continuous q) (hs : Function.Surjective q)
    {f : Y → Z} (hf : Continuous (f ∘ q)) : Continuous f :=
  ((hq.isClosedMap).isQuotientMap hq hs).continuous_iff.mpr hf

theorem nr_pow_form (t : ℤ_[p]) : ∀ j : ℕ, ∃ r : ℤ_[p],
    (1 + (p : ℤ_[p]) * t) ^ j = 1 + (j : ℤ_[p]) * p * t + (p : ℤ_[p]) ^ 2 * r
  | 0 => ⟨0, by simp⟩
  | j + 1 => by
    obtain ⟨r, hr⟩ := nr_pow_form t j
    refine ⟨(j : ℤ_[p]) * t ^ 2 + r + p * t * r, ?_⟩
    rw [pow_succ, hr]
    push_cast
    ring

theorem nr_root (hp : p ≠ 2) {y : ℤ_[p]} (hy : y ^ p = 1) : y = 1 := by
  have h1 : PadicInt.toZMod (y - 1) = 0 := by
    have := congrArg PadicInt.toZMod hy
    rw [map_pow, ZMod.pow_card, map_one] at this
    rw [map_sub, this, map_one, sub_self]
  have h2 : (p : ℤ_[p]) ∣ y - 1 := by
    have : y - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact h1
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    exact this
  obtain ⟨t, ht⟩ := h2
  have hy' : y = 1 + (p : ℤ_[p]) * t := by rw [← ht]; ring
  choose r hr using nr_pow_form p t
  obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | ⟨q, hq⟩
    · exact absurd h hp
    · exact ⟨q, hq⟩
  have hsum : (∑ j ∈ Finset.range p, (j : ℤ_[p])) = (p : ℤ_[p]) * q := by
    have := Finset.sum_range_id_mul_two p
    have h3 : (∑ j ∈ Finset.range p, j) = p * q := by
      have : p * (p - 1) = p * q * 2 := by rw [hq]; simp; ring
      omega
    rw [← Nat.cast_sum, h3]; push_cast; ring
  have hS : (∑ j ∈ Finset.range p, y ^ j) =
      (p : ℤ_[p]) * (1 + p * (t * q + ∑ j ∈ Finset.range p, r j)) := by
    rw [hy']
    simp_rw [hr]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hsum, ← Finset.mul_sum]
    simp
    ring
  have hne : (∑ j ∈ Finset.range p, y ^ j) ≠ 0 := by
    rw [hS]
    refine mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero) ?_
    intro h0
    have := congrArg PadicInt.toZMod h0
    simp at this
  have := geom_sum_mul y p
  rw [hy, sub_self] at this
  have := (mul_eq_zero.mp this).resolve_left hne
  exact sub_eq_zero.mp this

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
