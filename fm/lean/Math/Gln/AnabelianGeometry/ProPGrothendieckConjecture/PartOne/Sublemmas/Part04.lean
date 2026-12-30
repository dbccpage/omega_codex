import Mathlib

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open IntermediateField Polynomial Module
section V
variable {K L : Type} [Field K] [Field L]
theorem c1_v1 (V : ValuationSubring K) {x : K} : V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  constructor
  · intro h
    exact ⟨fun c => by simp [c] at h, (V.valuation_le_one_iff _).1 h.le, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  · rintro ⟨n, a, b⟩
    have b' := (V.valuation_le_one_iff _).2 b
    rw [map_inv₀] at b'
    have : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 n
    exact le_antisymm ((V.valuation_le_one_iff _).2 a) ((inv_le_one₀ (zero_lt_iff.2 this)).1 b')
theorem c1_lt (V : ValuationSubring K) {x : K} : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  rcases eq_or_ne x 0 with rfl | n
  · simp
  have : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 n
  rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 this), not_le]
  simp [n]
theorem valuation_comap_eq_one_iff₂ (V : ValuationSubring L) (φ : K →+* L) {x : K} : (V.comap φ).valuation x = 1 ↔ V.valuation (φ x) = 1 := by
  rw [c1_v1, c1_v1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀, _root_.map_ne_zero]
theorem valuation_comap_lt_one_iff₃ (V : ValuationSubring L) (φ : K →+* L) {x : K} : (V.comap φ).valuation x < 1 ↔ V.valuation (φ x) < 1 := by
  rw [c1_lt, c1_lt, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
theorem valuation_eq_one_of_pow_eq_one₄ (V : ValuationSubring K) {x : K} {n : ℕ} (n0 : n ≠ 0) (h : V.valuation x ^ n = 1) : V.valuation x = 1 := by
  rcases lt_trichotomy (V.valuation x) 1 with c | c | c
  · exact absurd h (pow_lt_one₀ zero_le' c n0).ne
  · exact c
  · exact absurd h (one_lt_pow₀ c n0).ne'
theorem c1_ext (V : ValuationSubring K) (φ : K →+* L) : ∃ V' : ValuationSubring L, V'.comap φ = V := by
  obtain ⟨B, le, lc⟩ := (V.toLocalSubring.map φ).exists_le_valuationSubring
  refine ⟨B, le_antisymm (fun x m => ?_) fun x m => le ⟨x, m, rfl⟩⟩
  by_contra c
  have x0 : x ≠ 0 := fun e => c (e ▸ V.zero_mem)
  have xi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left c
  have u : IsUnit (Subring.inclusion le ⟨φ x⁻¹, ⟨x⁻¹, xi, rfl⟩⟩) :=
    isUnit_iff_exists_inv.2 ⟨⟨φ x, m⟩, Subtype.ext (by show φ x⁻¹ * φ x = 1; rw [← map_mul, inv_mul_cancel₀ x0, map_one])⟩
  obtain ⟨⟨_, z, zm, rfl⟩, e⟩ := (lc.map_nonunit _ u).exists_right_inv
  have e' : φ x⁻¹ * φ z = 1 := congrArg Subtype.val e
  rw [← map_mul, ← map_one φ] at e'
  have := φ.injective e'
  rw [inv_mul_eq_one₀ x0] at this
  exact c (this ▸ zm)
end V
theorem c1_fd {K L k k' : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field k] [Field k'] [Algebra k k'] (V : ValuationSubring K) (V' : ValuationSubring L)
    (hV : ∀ x, x ∈ V → algebraMap K L x ∈ V') (R : V →+* k) (R' : V' →+* k') (sR' : Function.Surjective R')
    (cp : ∀ (x : V) h, R' ⟨algebraMap K L x, h⟩ = algebraMap k k' (R x)) : FiniteDimensional k k' := by
  have : Module.rank k k' ≤ (finrank K L : ℕ) := rank_le fun s li => by
    choose Z hZ using sR'
    have : LinearIndependent K fun z : s => ((Z z : V') : L) := by
      rw [Fintype.linearIndependent_iff]
      intro a e
      by_contra c
      push Not at c
      obtain ⟨z1, n1⟩ := c
      obtain ⟨z0, -, mx⟩ := Finset.exists_max_image Finset.univ (fun z => V.valuation (a z)) ⟨z1, Finset.mem_univ _⟩
      have n0 : a z0 ≠ 0 := fun c => n1 ((Valuation.zero_iff _).1 (le_antisymm ((mx z1 (Finset.mem_univ _)).trans (by rw [c, map_zero])) zero_le'))
      have bm : ∀ z, a z / a z0 ∈ V := fun z => (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (mx z (Finset.mem_univ _)) zero_le')
      have e1 : ∑ z : s, algebraMap K L (a z / a z0) * ((Z z : V') : L) = 0 := by
        have := congrArg (fun t => algebraMap K L (a z0)⁻¹ * t) e
        simp only [Finset.mul_sum, mul_zero, Algebra.smul_def] at this
        rw [← this]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [div_eq_mul_inv, map_mul]; ring
      have e2 : ∑ z : s, (⟨algebraMap K L (a z / a z0), hV _ (bm z)⟩ : V') * Z z = 0 := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]; exact e1)
      have e4 : ∀ z : s, R' (⟨algebraMap K L (a z / a z0), hV _ (bm z)⟩ * Z z) = R ⟨_, bm z⟩ • (z : k') := fun z => by
        rw [map_mul, hZ, Algebra.smul_def]; exact congrArg (· * _) (cp ⟨_, bm z⟩ _)
      have e3 := congrArg R' e2
      rw [map_sum, map_zero, Finset.sum_congr rfl fun z _ => e4 z] at e3
      have := Fintype.linearIndependent_iff.1 li (fun z => R ⟨_, bm z⟩) e3 z0
      rw [show (⟨a z0 / a z0, bm z0⟩ : V) = 1 from Subtype.ext (div_self n0), map_one] at this
      exact one_ne_zero this
    simpa using this.fintype_card_le_finrank
  exact Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0))
theorem c1_tw {k E E' : Type} [Field k] [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E'] [IsScalarTower k E E'] (x : E) :
    finrank k⟮algebraMap E E' x⟯ E' = finrank k⟮x⟯ E * finrank E E' := by
  have h : k⟮x⟯.map (IsScalarTower.toAlgHom k E E') = k⟮algebraMap E E' x⟯ := by rw [adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank k⟮x⟯ E E']
  exact (Algebra.finrank_eq_of_equiv_equiv ((equivMap k⟮x⟯ (IsScalarTower.toAlgHom k E E')).trans (equivOfEq h)).toRingEquiv (RingEquiv.refl E') (RingHom.ext fun z => rfl)).symm
open scoped algebraAdjoinAdjoin in
theorem c1_alg {k L : Type} [Field k] [Field L] [Algebra k L] {x0 x : L} (t0 : Transcendental k x0) (a0 : Algebra.IsAlgebraic k⟮x0⟯ L) (t : Transcendental k x) : Algebra.IsAlgebraic k⟮x⟯ L := by
  have a1 : Algebra.IsAlgebraic (Algebra.adjoin k {x0}) L := Algebra.IsAlgebraic.trans (Algebra.adjoin k {x0}) k⟮x0⟯ L
  have b0 : IsTranscendenceBasis k (fun _ : Unit => x0) :=
    (algebraicIndependent_unique_type_iff.2 t0 : AlgebraicIndependent k (fun _ : Unit => x0)).isTranscendenceBasis_iff_isAlgebraic.2 (by rwa [Set.range_const])
  have b : IsTranscendenceBasis k (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 t : AlgebraicIndependent k (fun _ : Unit => x)).isTranscendenceBasis_of_trdeg_le_of_finite b0.cardinalMk_eq_trdeg.ge
  have := b.isAlgebraic_field
  rwa [Set.range_const] at this
end ProPGrothendieck.PlaceModelReduction.L.K
