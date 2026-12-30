import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Integral

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Function Set

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

section Group

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H']
  (j : H' →ₜ* H) {t : ι → H}

omit [IsTopologicalGroup H'] [CompactSpace H'] in
theorem exists_right_transversal (ho : IsOpen (range j)) :
    ∃ (n : ℕ) (t : Fin n → H), ∀ x, ∃! i, ∃ y, j y * t i = x := by
  have := j.toMonoidHom.range.quotient_finite_of_isOpen ho
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (H ⧸ j.toMonoidHom.range)
  refine ⟨n, fun i => (e.symm i).out⁻¹, fun x => ?_⟩
  refine (existsUnique_congr fun i => ?_).1 (e.symm.bijective.existsUnique (x⁻¹ : H))
  conv_lhs => rw [eq_comm, ← QuotientGroup.out_eq' (e.symm i), QuotientGroup.eq]
  simp [mul_inv_eq_iff_eq_mul]

theorem exists_sum_of_mul_map_mul_of {s : ι → H} (ht : ∀ x, ∃ i y, s i * j y * t i = x)
    (a : Iwasawa p H) : ∃ c : ι → Iwasawa p H', ∑ i, of p (s i) * map p j (c i) * of p (t i) = a := by
  classical
  induction a using induction_on with
  | closed => exact (isCompact_range (continuous_finsetSum _ fun i _ =>
      (((continuous_map j).comp' (continuous_apply i)).const_mul _).mul_const _)).isClosed
  | of x =>
    obtain ⟨i, y, rfl⟩ := ht x
    exact ⟨Pi.single i (of p y), (Fintype.sum_eq_single i fun _ h => by simp [h]).trans (by simp)⟩
  | add a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨c + d, by simp [mul_add, add_mul, Finset.sum_add_distrib]⟩

theorem exists_sum_map_mul_of (ht : ∀ x, ∃ i y, j y * t i = x) (a : Iwasawa p H) :
    ∃ c : ι → Iwasawa p H', ∑ i, map p j (c i) * of p (t i) = a := by
  simpa using exists_sum_of_mul_map_mul_of j (s := 1) (t := t) (by simpa using ht) a

variable [TotallyDisconnectedSpace H]

theorem map_eq_zero_of_sum_of_mul_map_mul_of {s : ι → H}
    (ht : ∀ i i' y y', s i * j y * t i = s i' * j y' * t i' → i = i') {c : ι → Iwasawa p H'}
    (hc : ∑ i, of p (s i) * map p j (c i) * of p (t i) = 0) (i : ι) : map p j (c i) = 0 := by
  classical
  have hclosed (k) : IsClosed (range fun y => s k * j y * t k) := (isCompact_range (by fun_prop)).isClosed
  obtain ⟨C, hC, hin, hout⟩ := exists_clopen_of_closed_subset_open (hclosed i)
    (isOpen_iInter_of_finite fun k : {k // k ≠ i} => (hclosed k).isOpen_compl)
    (range_subset_iff.2 fun _ => mem_iInter.2 fun k ⟨_, h⟩ => k.2 (ht _ _ _ _ h))
  have hmem (k y) : s k * j y * t k ∈ C ↔ k = i :=
    ⟨fun h => by_contra fun hk => mem_iInter.1 (hout h) ⟨k, hk⟩ ⟨y, rfl⟩, fun h => h ▸ hin ⟨y, rfl⟩⟩
  obtain ⟨P, hP⟩ := exists_integral p ⟨C.indicator (of p), hC.continuous_indicator continuous_of⟩
  have key (k) (b : Iwasawa p H') : P (of p (s k) * map p j b * of p (t k)) =
      (if k = i then 1 else 0) * (of p (s k) * map p j b * of p (t k)) := by
    induction b using induction_on with
    | closed =>
      have := ((continuous_map j).const_mul (of p (s k))).mul_const (of p (t k))
      exact isClosed_eq (P.continuous.comp' this) (this.const_mul _)
    | of y =>
      rw [map_of, ← map_mul, ← map_mul, hP]
      simp [indicator_apply, hmem]
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  rw [← (isUnit_of (p := p) (s i)).mul_right_eq_zero, ← (isUnit_of (p := p) (t i)).mul_left_eq_zero]
  simpa [key] using congr(P $hc)

theorem map_eq_zero_of_sum_map_mul_of (ht : ∀ i i' y, j y * t i = t i' → i = i')
    {c : ι → Iwasawa p H'} (hc : ∑ i, map p j (c i) * of p (t i) = 0) (i : ι) :
    map p j (c i) = 0 :=
  map_eq_zero_of_sum_of_mul_map_mul_of j (s := 1) (t := t)
    (fun i i' y y' h => ht i i' (y'⁻¹ * y) (by simpa [mul_assoc, inv_mul_eq_iff_eq_mul] using h))
    (by simpa using hc) i

end Group

section CommGroup

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  {T' : Type} [CommGroup T'] [TopologicalSpace T'] [IsTopologicalGroup T'] [CompactSpace T'] (j : T' →ₜ* T)

theorem finite_map (ho : IsOpen (range j)) : (map p j).toRingHom.Finite := by
  let := (map p j).toRingHom.toAlgebra
  obtain ⟨n, t, ht⟩ := exists_right_transversal j ho
  exact Module.Finite.of_surjective (Fintype.linearCombination (Iwasawa p T') fun i => of p (t i))
    (exists_sum_map_mul_of j fun x => (ht x).exists)

end CommGroup

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
