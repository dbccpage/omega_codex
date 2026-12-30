import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate
open IsLocalRing MulAction Finset

section DiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem exists_irreducible_pow_sub [Fintype (ResidueField R)] (a : ResidueField R) :
    ∃ x : R, residue R x = a ∧ Irreducible (x ^ Fintype.card (ResidueField R) - x) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hres (y : R) : residue R y = 0 ↔ π ∣ y := by
    rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  have h0 := (hres π).2 dvd_rfl
  obtain ⟨x, rfl⟩ := residue_surjective a
  set q := Fintype.card (ResidueField R)
  obtain ⟨b, hb⟩ := (hres (x ^ q - x)).1 (by simp [q, FiniteField.pow_card])
  by_cases h : residue R b = 0
  · refine ⟨x + π, by rw [map_add, h0, add_zero], ?_⟩
    have : (x + π) ^ q - (x + π) = π * (b + ∑ i ∈ range q, (x + π) ^ i * x ^ (q - 1 - i) - 1) := by
      linear_combination hb - geom_sum₂_mul (x + π) x q
    rwa [this, irreducible_mul_isUnit]
    rw [← residue_ne_zero_iff_isUnit]
    simp [h, h0, geom_sum₂_self, q]
  · exact ⟨x, rfl, by rwa [hb, irreducible_mul_isUnit ((residue_ne_zero_iff_isUnit b).1 h)]⟩

variable (R) in
theorem exists_dense_subring [Finite (ResidueField R)] :
    ∃ x π : R, Irreducible π ∧ ∀ (n : ℕ) (y : R), ∃ z ∈ Subring.closure {x}, π ^ n ∣ y - z := by
  have := Fintype.ofFinite (ResidueField R)
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := (ResidueField R)ˣ)
  obtain ⟨x, hxa, hπ⟩ := exists_irreducible_pow_sub a.val
  have hx : x ∈ Subring.closure {x} := Subring.subset_closure rfl
  have hmem := sub_mem (pow_mem hx (Fintype.card (ResidueField R))) hx
  generalize x ^ Fintype.card (ResidueField R) - x = π at hπ hmem
  have step (y : R) : ∃ z ∈ Subring.closure {x}, π ∣ y - z := by
    simp_rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub,
      sub_eq_zero]
    by_cases h : residue R y = 0
    · exact ⟨0, zero_mem _, by rw [h, map_zero]⟩
    obtain ⟨k, hk⟩ := ha (Units.mk0 _ h)
    exact ⟨x ^ k, pow_mem hx k, by simpa [hxa] using congrArg Units.val hk.symm⟩
  refine ⟨x, π, hπ, fun n y => ?_⟩
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, b, hb⟩ := ih
    obtain ⟨w, hw, c, hc⟩ := step b
    exact ⟨z + π ^ n * w, add_mem hz (mul_mem (pow_mem hmem n) hw), c, by
      linear_combination hb + π ^ n * hc⟩

end DiscreteValuationRing

open scoped NormedField Valued in
theorem exists_topological_generator (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] :
    ∃ x : K, ‖x‖ ≤ 1 ∧ ∀ A : Subring K, IsClosed (A : Set K) → x ∈ A → ∀ y, ‖y‖ ≤ 1 → y ∈ A := by
  have : CompactSpace 𝒪[K] := isCompact_iff_compactSpace.1 <| by
    convert isCompact_closedBall (0 : K) 1
    exact Set.ext fun y => Valued.integer.mem_iff.trans mem_closedBall_zero_iff.symm
  let _ : (Valued.v (R := K)).RankOne := inferInstanceAs (NormedField.valuation (K := K)).RankOne
  have := Valued.integer.isDiscreteValuationRing_of_compactSpace (K := K)
  have := (Valued.integer.totallyBounded_iff_finite_residueField (K := K)).1
    isCompact_univ.totallyBounded
  obtain ⟨x, π, hπ, hx⟩ := exists_dense_subring 𝒪[K]
  refine ⟨x, Valued.integer.norm_le_one x, fun A hA hxA y hy => ?_⟩
  refine hA.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Valued.integer.norm_irreducible_lt_one hπ)
  obtain ⟨z, hz, b, hb⟩ := hx n ⟨y, Valued.integer.mem_iff.2 hy⟩
  refine ⟨z, (Subring.closure_le (t := A.comap (Subring.subtype _))).2 (by simpa) hz, ?_⟩
  rw [dist_eq_norm, show y - z = (π : K) ^ n * b from congrArg Subtype.val hb, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (Valued.integer.norm_le_one b)).trans_lt hn

variable {p : ℕ} [Fact p.Prime]

theorem isClosed_adjoin {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) :
    IsClosed (Algebra.adjoin ℤ_[p] {x} : Set (PadicAlgCl p)) := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  obtain ⟨P, hP, -, hP1⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((minpoly ℚ_[p] x).lifts_iff_coeff_lifts.2 fun n =>
      ⟨⟨_, (spectralValue_le_one_iff hm).1 hx n⟩, rfl⟩) hm
  have hint : IsIntegral ℤ_[p] x := ⟨P, hP1, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], hP, minpoly.aeval]⟩
  have := continuousSMul_of_algebraMap ℤ_[p] (PadicAlgCl p)
    ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)
  exact (Submodule.isCompact_of_fg hint.fg_adjoin_singleton).isClosed

theorem exists_fixedField (G : OpenSubgroup (LocalGroup p)) :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
      (∀ x, x ∈ L ↔ ∀ g ∈ G, g x = x) ∧ ∀ g : LocalGroup p, (∀ x ∈ L, g x = x) → g ∈ G := by
  have h : (IntermediateField.fixedField G.1).fixingSubgroup = G.1 :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨G.1, G.isClosed⟩ : ClosedSubgroup (LocalGroup p))
  exact ⟨.fixedField G.1, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [h]; exact G.isOpen),
    IntermediateField.mem_fixedField_iff _, fun g hg => h.le fun x => hg x x.2⟩

theorem exists_generator (G : OpenSubgroup (LocalGroup p)) :
    ∃ x : PadicAlgCl p, ‖x‖ ≤ 1 ∧ (∀ g : LocalGroup p, g x = x ↔ g ∈ G) ∧
      ∀ y, ‖y‖ ≤ 1 → (∀ g ∈ G, g y = y) → y ∈ Algebra.adjoin ℤ_[p] {x} := by
  obtain ⟨L, _, hL, hG⟩ := exists_fixedField G
  have := FiniteDimensional.proper ℚ_[p] L
  obtain ⟨x, hx, hgen⟩ := exists_topological_generator L
  have key (y) (hy : ‖y‖ ≤ 1) (hyL : y ∈ L) : y ∈ Algebra.adjoin ℤ_[p] {x.1} :=
    hgen ((Algebra.adjoin ℤ_[p] {x.1}).toSubring.comap L.val.toRingHom)
      ((isClosed_adjoin (x := x.1) hx).preimage continuous_subtype_val)
      (Algebra.self_mem_adjoin_singleton ℤ_[p] x.1) ⟨y, hyL⟩ hy
  refine ⟨x, hx, fun g => ⟨fun hg => hG g fun y hy => ?_, (hL x).1 x.2 g⟩,
    fun y hy h => key y hy ((hL y).2 h)⟩
  have fix (y) (hy : y ∈ Algebra.adjoin ℤ_[p] {x.1}) : g y = y :=
    AlgHom.adjoin_le_equalizer (g.toAlgHom.restrictScalars ℤ_[p]) (.id _ _) (by simpa) hy
  rcases le_total ‖y‖ 1 with h | h
  · exact fix y (key y h hy)
  · simpa using fix _ (key y⁻¹ (by simpa using inv_le_one_of_one_le₀ h) (inv_mem hy))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate
