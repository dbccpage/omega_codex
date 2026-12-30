import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement
import Gln.AnabelianGeometry.CoveringTowers.Forms.Eigenform
import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Frobenius

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Filter Topology NumberField Polynomial Tower.Forms AnabelianReciprocityLaw.Galois

variable {K : Type} [Field K] [NumberField K] {p g k : ℕ} [Fact p.Prime]
  {ρ : FullRepresentation p g (galoisGroup K)}

theorem exists_forall_pow_of_eventually {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E] {P : E → Prop} (h : ∀ᶠ x in 𝓝 1, P x) (x : E) :
    ∃ m, 0 < m ∧ ∀ j, m ∣ j → P (x ^ j) := by
  obtain ⟨s, hs, ho, h₁⟩ := eventually_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h₁
  refine ⟨N.toSubgroup.index, Nat.pos_of_ne_zero N.toSubgroup.index_ne_zero_of_finite, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [pow_mul]
  exact hs _ (hN (N.toSubgroup.pow_mem (N.toSubgroup.pow_index_mem x) j))

variable (K) in
theorem infinite_place : Infinite (AnabelianReciprocityLaw.Place K) := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun v : AnabelianReciprocityLaw.Place K => v.asIdeal.absNorm
  obtain ⟨q, hlt, hq⟩ := Nat.exists_infinite_primes (B + 1)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q, hQ, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (.span {(q : ℤ)})
  let v : AnabelianReciprocityLaw.Place K := ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ
    (RingOfIntegers.not_isField K)⟩
  have : (q : ℤ) ∣ Q.absNorm := Ideal.mem_span_singleton.1 <|
    (Ideal.mem_of_liesOver Q _ _).2 (by simpa using Q.absNorm_mem)
  have := (Nat.le_of_dvd (Layers.isPrimePow_absNorm v).pos (Int.ofNat_dvd.1 this)).trans (hB v)
  omega

theorem exists_one_notMem_roots (ι : PadicAlgCl p →+* ℂ) {n : ℕ} {r : AbelianCuspForms.Rep K p n}
    (hr : AbelianCuspForms.WeilOfWeightOne r) : ∃ σ, ∀ j, 0 < j → 1 ∉ ((r σ).val ^ j).charpoly.roots := by
  obtain ⟨M, _, _, ψ, P, hP⟩ := hr
  have := infinite_place K
  obtain ⟨v, hv, hw⟩ := hP.exists
  obtain ⟨σ, 𝔓, h₁, h₂, h⟩ := exists_isFrobenius v
  refine ⟨σ, fun j hj hone => ?_⟩
  rw [InductionTraces.roots_charpoly_pow] at hone
  obtain ⟨α, hα, hone⟩ := Multiset.mem_map.1 hone
  have hι : ι α ∈ ((r σ).val.charpoly.map ι).roots :=
    (mem_roots ((Matrix.charpoly_monic _).map ι).ne_zero).2 (isRoot_of_mem_roots hα).map
  rw [(hv 𝔓 h₁ h₂ σ).2 h, Polynomial.map_map] at hι
  have := (hw (ι.comp ψ) _ hι).symm.trans
    (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hone, map_one]) hj.ne')
  exact (Layers.isPrimePow_absNorm v).ne_one (Nat.cast_eq_one.1 (Real.sqrt_eq_one.1 this))

theorem hasNonzeroWeights_of_isWeilFamily (ι : PadicAlgCl p →+* ℂ) {X : Level p g k (galoisGroup K)}
    {V : Family p X.group} (hV : IsIntegralFamily ρ X V) (hw : IsWeilFamily V) :
    HasNonzeroWeights X V := by
  intro N _ hN
  obtain ⟨n, r, -, hr⟩ := hV.character N hN
  obtain ⟨t, ⟨L, _, _, -, f, n', s, -, hs, hts⟩, ht⟩ := hw N hN
  obtain ⟨σ, hσ⟩ := exists_one_notMem_roots ι hs
  obtain ⟨e, he⟩ := X.proj_surjective (f σ)
  obtain ⟨m, hm, h⟩ := exists_forall_pow_of_eventually (ht.prod_nhds hts) (e, σ)
  have key (j : ℕ) : (r e ^ (m * j)).trace = ((s σ).val ^ (m * j)).trace := by
    obtain ⟨h₁, h₂⟩ := h _ (dvd_mul_right m j)
    simp only [Prod.pow_mk, hr, map_pow, he, Units.val_pow_eq_pow_val] at h₁ h₂
    exact h₁.trans h₂
  obtain rfl : n = n' := by simpa using key 0
  refine ⟨n, r, hr, e ^ m, fun j hj hdet => hσ (m * j) (Nat.mul_pos hm hj) ?_⟩
  rw [← Charpoly.eq_of_trace_pow_eq (A := r (e ^ m) ^ j) fun i => by
      simpa only [map_pow, ← pow_mul, mul_assoc] using key (j * i),
    mem_roots (Matrix.charpoly_monic _).ne_zero, IsRoot, Matrix.eval_charpoly, map_one, ← neg_sub,
    Matrix.det_neg, hdet, mul_zero]

theorem exists_not_isOfFinOrder_multiplier (hR : ReciprocityStep K p) (hρ : ρ.IsCyclotomic) :
    ∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ) := by
  obtain ⟨σ, v, hv, hσ⟩ := (hR.dense _ hR.cyclotomic).nonempty
  refine ⟨σ, fun h => ?_⟩
  obtain ⟨n, hn, h⟩ := h.exists_pow_eq_one
  rw [hρ, hv σ hσ] at h
  exact (Nat.one_lt_pow hn.ne' (Layers.isPrimePow_absNorm v).one_lt).ne' (by exact_mod_cast h)

end MainClauses.AnabelianReciprocity.Tower.Exact
