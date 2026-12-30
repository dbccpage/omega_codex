import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.Specialisation

open Polynomial
namespace MumfordTateTateForms.LG.LevelRing.I
variable {P R F : Type} [CommRing P] [CommRing R] [Algebra P R] [Field F]

theorem nakayama_exists_mul_mem [Module.Finite P R] (e : P →+* F) (N : Submodule P R) (h : ∀ f, ∃ g ∈ N, f - g ∈ RingHom.ker e • (⊤ : Submodule P R)) :
    ∃ d, e d = 1 ∧ ∀ f, algebraMap P R d * f ∈ N := by
  obtain ⟨d, h1, h2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker e) (N := N) (N' := ⊤) (P := ⊤)
    Module.Finite.fg_top le_rfl fun f _ => by
      obtain ⟨g, hg, k⟩ := h f
      simpa using Submodule.add_mem_sup hg k
  refine ⟨d, by simpa [sub_eq_zero] using h1, fun f => ?_⟩
  rw [← Algebra.smul_def]
  exact h2 (Submodule.smul_mem_pointwise_smul _ _ _ trivial)

theorem exists_mul_eq_algebraMap_nakayama [Module.Finite P R] (e : P →+* F) {ρ s : R} (h : 1 - ρ * s ∈ (RingHom.ker e).map (algebraMap P R)) :
    ∃ d s, e d = 1 ∧ ρ * s = algebraMap P R d := by
  obtain ⟨d, h1, h2⟩ := nakayama_exists_mul_mem e ((Ideal.span {ρ}).restrictScalars P) fun f => ⟨f * (ρ * s), Ideal.mem_span_singleton'.2 ⟨f * s, by ring⟩, by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← mul_one_sub]
    exact Ideal.mul_mem_left _ _ h⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (h2 1)
  exact ⟨d, s, h1, by rw [mul_comm, hs, mul_one]⟩

theorem scale (a : R) (d : P) (m : ℕ) (B : P[X]) (h : B.degree < (m + 1 : ℕ)) :
    ∃ B' : P[X], B'.degree < (m + 1 : ℕ) ∧ aeval (algebraMap P R d * a) B' = algebraMap P R d ^ m * aeval a B := by
  refine ⟨∑ k ∈ Finset.range (m + 1), monomial k (B.coeff k * d ^ (m - k)), ?_, ?_⟩
  · exact mem_degreeLT.1 (sum_mem fun k hk => mem_degreeLT.2 ((degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hk)))
  · rw [aeval_eq_sum_range' (p := B) (n := m + 1) ((natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ h)).trans_lt (Nat.lt_succ_self m)), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [aeval_monomial, Algebra.smul_def, Nat.add_sub_cancel_left, map_mul, map_pow]; ring

theorem etale (e : P →+* F) (c : F →+* P) (hc : ∀ x, e (c x) = x) {A : P[X]} (hA : A.Monic) (h : (A.map e).Separable) :
    ∃ d U W, e d = 1 ∧ W.degree < A.degree ∧ U * A + W * A.derivative = C d := by
  have : Nontrivial P := e.domain_nontrivial
  have := hA.finite_adjoinRoot
  obtain ⟨u, w, k⟩ := h
  have mm : ∀ q : F[X], (q.map c).map e = q := fun q => by ext; simp [hc]
  have k' : 1 - (u.map c * A + w.map c * A.derivative) ∈ (RingHom.ker e).map (C : P →+* P[X]) := by
    rw [← ker_mapRingHom, RingHom.mem_ker]
    simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, mm, ← derivative_map, k, Polynomial.map_one, sub_self]
  obtain ⟨d, s, h1, h2⟩ := exists_mul_eq_algebraMap_nakayama (R := AdjoinRoot A) e (ρ := AdjoinRoot.mk A A.derivative) (s := AdjoinRoot.mk A (w.map c)) (by
    have := Ideal.mem_map_of_mem (AdjoinRoot.mk A) k'
    rw [Ideal.map_map] at this
    simpa [mul_comm, AdjoinRoot.of] using this)
  obtain ⟨W, rfl⟩ := AdjoinRoot.mk_surjective s
  rw [← map_mul] at h2
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.1 (h2.trans (AdjoinRoot.mk_C d).symm)
  refine ⟨d, W /ₘ A * A.derivative - q, W %ₘ A, h1, degree_modByMonic_lt _ hA, ?_⟩
  have := modByMonic_add_div W A
  linear_combination hq + A.derivative * this

theorem core [Module.Finite P R] {ι : Type} [Fintype ι] [Nonempty ι] (e : P →+* F) (c : F →+* P) (hc : ∀ x, e (c x) = x) (ev : ι → R →+* F)
    (hev : ∀ μ p, ev μ (algebraMap P R p) = e p) (hk : ∀ f, (∀ μ, ev μ f = 0) → f ∈ (RingHom.ker e).map (algebraMap P R))
    (v : ι → F) (hv : Function.Injective v) (a₀ ρ : R) (ha : ∀ μ, ev μ a₀ = v μ) (hρ : ∀ μ, ev μ ρ = 1) :
    ∃ (a s : R) (d : P) (A U W : P[X]), e d = 1 ∧ (∀ μ, ev μ a = v μ) ∧ A.Monic ∧ A.map e = Lagrange.nodal Finset.univ v ∧ aeval a A = 0 ∧
      U * A + W * A.derivative = C d ∧ W.degree < Fintype.card ι ∧ ρ * s = algebraMap P R d ∧
      ∀ f, ∃ B : P[X], B.degree < Fintype.card ι ∧ aeval a B = s * f := by
  classical
  have : Nontrivial P := e.domain_nontrivial
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have hm' : (Finset.univ : Finset ι).card = m + 1 := hm
  have eva : ∀ μ (a : R) (B : P[X]), ev μ (aeval a B) = (B.map e).eval (ev μ a) := fun μ a B => by
    rw [aeval_def, hom_eval₂, eval_map]; congr 1; ext; exact hev _ _
  obtain ⟨d₁, h1, h2⟩ := nakayama_exists_mul_mem e ((degreeLT P (m + 1)).map (aeval a₀).toLinearMap) fun f => by
    let q := Lagrange.interpolate Finset.univ v fun μ => ev μ f
    refine ⟨aeval a₀ (q.map c), ⟨_, mem_degreeLT.2 (degree_map_le.trans_lt ?_), rfl⟩, ?_⟩
    · exact hm' ▸ Lagrange.degree_interpolate_lt _ hv.injOn
    · rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      refine hk _ fun μ => ?_
      have mm : (q.map c).map e = q := by ext; simp [hc]
      rw [map_sub, eva, mm, ha, Lagrange.eval_interpolate_at_node _ hv.injOn (Finset.mem_univ _), sub_self]
  have h3 : ∀ f, ∃ B : P[X], B.degree < (m + 1 : ℕ) ∧ aeval (algebraMap P R d₁ * a₀) B = algebraMap P R d₁ ^ (m + 1) * f := fun f => by
    obtain ⟨B, b1, b2⟩ := h2 f
    obtain ⟨B', c1, c2⟩ := scale a₀ d₁ m B (mem_degreeLT.1 b1)
    exact ⟨B', c1, by rw [c2, show aeval a₀ B = _ from b2]; ring⟩
  obtain ⟨B, b1, b2⟩ := h3 (a₀ ^ (m + 1))
  have mo : (X ^ (m + 1) - B).Monic := monic_X_pow_sub b1
  have dg : (X ^ (m + 1) - B).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have z : aeval (algebraMap P R d₁ * a₀) (X ^ (m + 1) - B) = 0 := by rw [map_sub, b2, map_pow, aeval_X, mul_pow, sub_self]
  have av : ∀ μ, ev μ (algebraMap P R d₁ * a₀) = v μ := fun μ => by rw [map_mul, hev, h1, one_mul, ha]
  have nd : (X ^ (m + 1) - B).map e = Lagrange.nodal Finset.univ v := by
    refine eq_of_degree_le_of_eval_index_eq Finset.univ hv.injOn ?_ ?_ ?_ fun μ hμ => ?_
    · rw [mo.degree_map, dg, hm']
    · rw [mo.degree_map, dg, Lagrange.degree_nodal, hm']
    · rw [(mo.map e).leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
    · rw [Lagrange.eval_nodal_at_node hμ, ← av, ← eva, z, map_zero]
  obtain ⟨d₂, U, W, k1, k2, k3⟩ := etale e c hc mo (nd ▸ separable_prod_X_sub_C_iff.2 hv)
  obtain ⟨d₃, s, l1, l2⟩ := exists_mul_eq_algebraMap_nakayama e (ρ := ρ) (s := 1) (hk _ fun μ => by simp [hρ])
  refine ⟨_, algebraMap P R (d₁ ^ (m + 1) * d₂) * s, d₁ ^ (m + 1) * d₃ * d₂, _, C (d₁ ^ (m + 1) * d₃) * U, C (d₁ ^ (m + 1) * d₃) * W,
    by simp [h1, k1, l1], av, mo, nd, z, by rw [mul_assoc, mul_assoc, ← mul_add, k3, ← map_mul], ?_, ?_, fun f => ?_⟩
  · rw [← smul_eq_C_mul, hm, ← dg]; exact (degree_smul_le _ _).trans_lt k2
  · simp only [map_mul, ← l2]; ring
  · obtain ⟨B, c1, c2⟩ := h3 (algebraMap P R d₂ * s * f)
    exact ⟨B, hm ▸ c1, by rw [c2, map_mul, map_pow]; ring⟩

end MumfordTateTateForms.LG.LevelRing.I
