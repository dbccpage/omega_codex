import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.PartnerVarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.DecompositionGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.Openness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
open Filter Topology Polynomial ProP.Count ProP.Index Index.Specialise

variable {p n : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

theorem algebraicIndependent_affine {t b : Fin n → ℂ} {q : ℂ} (ht : AlgebraicIndependent ℚ t)
    (hb : ∀ i, IsAlgebraic ℚ (b i)) (hq : IsAlgebraic ℚ q) (q0 : q ≠ 0) :
    AlgebraicIndependent ℚ fun i => q * (t i - b i) := by
  let K := algebraicClosure ℚ ℂ
  let q' : K := ⟨q, mem_algebraicClosure_iff.2 hq⟩
  have ne : q' ≠ 0 := fun e => q0 (congrArg Subtype.val e)
  have := ht.algebraicClosure.polynomial_aeval_of_transcendental
    (f := fun i => C q' * (X - C ⟨b i, mem_algebraicClosure_iff.2 (hb i)⟩))
    fun i => Polynomial.transcendental _ (by simp [natDegree_C_mul ne]) (by simpa)
  simpa using this.restrictScalars (algebraMap ℚ K).injective

theorem exists_polydisc {s : Fin n → ℂ_[p]} {N : Set (Fin n → ℂ_[p])} (h : N ∈ 𝓝 s) :
    ∃ (b : Fin n → ℂ) (q : ℂ), (∀ i, IsAlgebraic ℚ (b i)) ∧ IsAlgebraic ℚ q ∧ q ≠ 0 ∧
      ∀ a : Fin n → ℚ, (∀ i, ‖(a i : ℂ_[p])‖ ≤ 1) → (fun i => ι (q * a i + b i)) ∈ N := by
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.1 h
  choose b hb near using fun i => (dense_isAlgebraic p).exists_dist_lt (s i) (half_pos hδ)
  obtain ⟨q, hq, q0, small⟩ := (dense_isAlgebraic p).exists_mem_open (isOpen_Ioo.preimage continuous_norm)
    (NormedField.exists_norm_lt ℂ_[p] (half_pos hδ))
  refine ⟨fun i => ι.symm (b i), ι.symm q, fun i => (hb i).out.algHom ι.symm.toRingHom.toRatAlgHom,
    hq.out.algHom ι.symm.toRingHom.toRatAlgHom, by simpa using q0, fun a ha => sub ((dist_pi_lt_iff hδ).2 fun i => ?_)⟩
  simp only [map_add, map_mul, map_ratCast, ι.apply_symm_apply]
  have := dist_triangle_right (q * a i + b i) (s i) (b i)
  rw [dist_add_self_left, norm_mul] at this
  nlinarith [ha i, near i]

theorem apply_eq_of_mem_adjoin {S : Set ℂ} {σ : ℂ ≃+* ℂ} (h : ∀ c ∈ S, σ c = c) {c : ℂ}
    (hc : c ∈ Algebra.adjoin ℚ S) : σ c = c :=
  AlgHom.adjoin_le_equalizer σ.toRingHom.toRatAlgHom (.id ℚ ℂ) h hc

theorem exists_coordinates {J : Type} [Finite J] {x y : J → ℂ}
    (h : ∀ P : MvPolynomial J (algebraicClosure ℚ ℂ), P.aeval x = 0 → P.aeval y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → ℂ), AlgebraicIndependent ℚ u ∧ hull (Set.range u) = hull (Set.range x) ∧
      (∀ σ : ℂ ≃+* ℂ, FixesAlgebraic σ → (∀ c ∈ Set.range x, σ c = c) → ∀ i, σ (u i) = u i) ∧
      ∀ a : Fin n → ℚ, (∀ i, ‖(a i : ℂ_[p])‖ ≤ 1) →
        ∃ ψ, IsSpecialisation (Set.range u) ψ ∧ (∀ i, ψ (u i) = a i) ∧ ∀ j, ‖ι (ψ (x j) - y j)‖ ≤ ε := by
  obtain ⟨φ, hφ, hy⟩ := exists_isSpecialisation h
  obtain ⟨n, t, ht, le, e⟩ := exists_algebraicIndependent (Set.finite_range x)
  obtain ⟨b, q, hb, hq, q0, H⟩ := exists_polydisc ι <| eventually_exists_near ι ht (isSpecialisation_of_le hφ e.le)
    (x := x) (fun j => e.ge (subset_hull ⟨j, rfl⟩)) hε
  let u (i) := q⁻¹ * (t i - b i)
  have tu (i) : t i = q * u i + b i := by simp [u, q0]
  have mem (i) : u i ∈ hull (Set.range t) :=
    mul_mem (mem_hull_of_isAlgebraic hq.inv) (sub_mem (subset_hull ⟨i, rfl⟩) (mem_hull_of_isAlgebraic (hb i)))
  have e' : hull (Set.range u) = hull (Set.range t) := (hull_le (Set.range_subset_iff.2 mem)).antisymm <|
    hull_le <| Set.range_subset_iff.2 fun i => tu i ▸
      add_mem (mul_mem (mem_hull_of_isAlgebraic hq) (subset_hull ⟨i, rfl⟩)) (mem_hull_of_isAlgebraic (hb i))
  refine ⟨n, u, algebraicIndependent_affine ht hb hq.inv (inv_ne_zero q0), e'.trans e, fun σ alg fix i => ?_,
    fun a ha => ?_⟩
  · simp [u, alg q hq, alg _ (hb i), apply_eq_of_mem_adjoin fix (le ⟨i, rfl⟩)]
  obtain ⟨ψ, hψ, above, near⟩ := H a ha
  refine ⟨ψ, isSpecialisation_of_le hψ e'.le, fun i => ?_, fun j => hy j ▸ near j⟩
  have := ι.injective (above i)
  rwa [tu, hψ.2 _ (mul_mem (mem_hull_of_isAlgebraic hq) (mem i)) _ (mem_hull_of_isAlgebraic (hb i)),
    hψ.3 _ (mem_hull_of_isAlgebraic hq) _ (mem i), hψ.1 q hq, hψ.1 _ (hb i), add_left_inj, mul_right_inj' q0] at this

theorem HilbertIrreducibility.approximates (H : HilbertIrreducibility) : HilbertApproximates ι := by
  intro J _ x y G G' hx hG hG' rel ε hε
  obtain ⟨n, u, hu, e, fixes, points⟩ := exists_coordinates ι rel hε
  obtain ⟨D, hD, D0, den⟩ := exists_denominator hG
  rw [← e] at den
  have mem := e.ge (mem_hull_of_mem_adjoin hD)
  obtain ⟨a, ha, full⟩ := H.decomposition ℂ_[p] (T := G ∪ G') hu
    (Finset.coe_union G G' ▸ (Set.union_subset hG hG').trans
      (algebraicOver_subset fun c k => mem_algebraicOver_of_mem_hull (e.ge (subset_hull k)))) mem D0
  obtain ⟨ψ, hψ, above, near⟩ := points a ha
  obtain ⟨ne, alg, lifts⟩ := full ψ hψ above
  obtain ⟨χ, hχ, value⟩ := exists_isSpecialisation_away hψ mem ne den
  refine ⟨χ, hχ, fun c hc => ?_, fun j => ?_, fun σ hσ fix => ?_⟩
  · obtain ⟨m, k⟩ := den c (subset_hull hc)
    rw [value c m k, div_eq_mul_inv]
    exact (alg _ k).mul ((alg D mem).pow m).inv
  · simpa [value (x j) 0 (by simpa using e.ge (subset_hull ⟨j, rfl⟩))] using near j
  obtain ⟨σ', τ, same, lift⟩ := lifts σ (fixes σ hσ fun c k => fix c (hx k))
  have fix' (c) (k : c ∈ G) : σ' c = c := (same c (Finset.mem_union_left _ k)).trans (fix c k)
  have fixD := apply_eq_of_mem_adjoin (fun c k => fix' c (hx k)) hD
  refine ⟨σ', ⟨τ, fix', fun c hc => ?_⟩, fun c k => same c (Finset.mem_union_right _ k)⟩
  obtain ⟨m, k⟩ := den c hc
  have := lift _ k
  rw [map_mul, map_pow, fixD] at this
  rw [value c m k, value _ m this.1, this.2, map_div₀, map_pow, ← (lift D mem).2, fixD]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
