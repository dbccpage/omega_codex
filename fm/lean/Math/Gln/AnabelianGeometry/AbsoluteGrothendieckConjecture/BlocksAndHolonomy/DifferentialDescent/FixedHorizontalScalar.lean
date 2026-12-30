import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Wronskian

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower Polynomial
noncomputable section
variable {k : Type} [Field k] {E : k → k} {R : ℕ}

theorem coeff_eq_zero_of_sum_pow_minpoly_eq_zero (Q : Matrix (Fin R) (Fin R) k) (a : ℕ → k)
    (h : ∑ i ∈ Finset.range ((minpoly k Q).natDegree + 1), a i • Q ^ i = 0)
    (hd : a (minpoly k Q).natDegree = 0) (i : ℕ) (hi : i ≤ (minpoly k Q).natDegree) : a i = 0 := by
  rcases hi.eq_or_lt with rfl | hi
  · exact hd
  · rw [Finset.sum_range_succ, hd, zero_smul, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun i => a i • Q ^ i)] at h
    exact Fintype.linearIndependent_iff.mp (linearIndependent_pow (K := k) Q) (fun i => a i) h ⟨i, hi⟩

theorem exists_eigenvector_of_isRoot_minpoly (hR : 0 < R) (Q : Matrix (Fin R) (Fin R) k) (x : k) (hx : (minpoly k Q).IsRoot x) :
    ∃ v : Fin R → k, v ≠ 0 ∧ Q.mulVec v = x • v := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hi : IsIntegral k Q := Algebra.IsIntegral.isIntegral Q
  have h1 := mul_divByMonic_eq_iff_isRoot.mpr hx
  set ν := minpoly k Q /ₘ (X - C x) with hν
  have hν0 : ν ≠ 0 := fun h => minpoly.ne_zero hi (by rw [← h1, h, mul_zero])
  have hdeg : ν.natDegree = (minpoly k Q).natDegree - 1 := by
    rw [hν, natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]
  have hpos := minpoly.natDegree_pos hi
  have hne : aeval Q ν ≠ 0 := fun h => by
    have h2 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k Q hν0 h)
    omega
  have h3 : (Q - x • (1 : Matrix (Fin R) (Fin R) k)) * aeval Q ν = 0 := by
    have h4 := minpoly.aeval k Q
    rw [← h1, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h4
    exact h4
  obtain ⟨w, hw⟩ : ∃ w, (aeval Q ν).mulVec w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext_iff_mulVec.mpr fun v => by rw [h v, Matrix.zero_mulVec])
  refine ⟨_, hw, ?_⟩
  have h5 := congrArg (fun M => Matrix.mulVec M w) h3
  simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.zero_mulVec] at h5
  exact sub_eq_zero.mp h5

variable {Γ : Type} [Group Γ] {τ : Γ → (k ≃+* k)} {C : Type} [Field C]

theorem exists_fixed_constant_root_minpoly (hE : Der E) (cst : C →+* k) (g : Γ → (C ≃+* C)) (hcs : ∀ a, E a = 0 ↔ ∃ c, a = cst c)
    (hcg : ∀ γ c, τ γ (cst c) = cst (g γ c))
    (hroot : ∀ P : Polynomial C, 0 < P.natDegree → (∀ γ n, g γ (P.coeff n) = P.coeff n) →
      ∃ c, P.IsRoot c ∧ ∀ γ, g γ c = c)
    (hR : 0 < R) {B Q : Matrix (Fin R) (Fin R) k} (hQ : isHorizontalMatrix E B Q) (hQf : ∀ γ i j, τ γ (Q i j) = Q i j) :
    ∃ x : k, (minpoly k Q).IsRoot x ∧ E x = 0 ∧ ∀ γ, τ γ x = x := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hi : IsIntegral k Q := Algebra.IsIntegral.isIntegral Q
  have hpos := minpoly.natDegree_pos hi
  have hmon : (minpoly k Q).coeff (minpoly k Q).natDegree = 1 := minpoly.monic hi
  have h0 := minpoly.aeval k Q
  rw [aeval_eq_sum_range] at h0
  have norms_le_uniformBound : ∀ n, ¬ n ≤ (minpoly k Q).natDegree → (minpoly k Q).coeff n = 0 := fun n hn =>
    coeff_eq_zero_of_natDegree_lt (not_le.mp hn)
  have hEc : ∀ n, E ((minpoly k Q).coeff n) = 0 := by
    intro n
    by_cases hn : n ≤ (minpoly k Q).natDegree
    · exact coeff_eq_zero_of_sum_pow_minpoly_eq_zero Q (fun n => E ((minpoly k Q).coeff n))
        (sum_deriv_smul_horizontal_eq_zero hE _ _ (horizontal_pow hQ) _ h0) (by simp only [hmon, der_apply_one hE]) n hn
    · rw [norms_le_uniformBound n hn, der_apply_zero hE]
  have hfix : ∀ γ n, τ γ ((minpoly k Q).coeff n) = (minpoly k Q).coeff n := by
    intro γ n
    by_cases hn : n ≤ (minpoly k Q).natDegree
    · have hp : ∀ (l : ℕ) i j, τ γ ((Q ^ l) i j) = (Q ^ l) i j := by
        intro l i j
        have h1 : (Q ^ l).map (τ γ) = Q ^ l := by
          have h2 := map_pow (τ γ).toRingHom.mapMatrix Q l
          have h3 : (τ γ).toRingHom.mapMatrix Q = Q := matrix_map_eq_of_entries_fixed (hQf γ)
          rw [h3] at h2
          exact h2
        exact congrFun (congrFun h1 i) j
      have h1 := sum_conj_smul_eq_zero_of_fixed_matrices (τ γ) _ _ hp _ h0
      refine sub_eq_zero.mp (coeff_eq_zero_of_sum_pow_minpoly_eq_zero Q (fun n => τ γ ((minpoly k Q).coeff n) - (minpoly k Q).coeff n)
        ?_ (by simp only [hmon, map_one, sub_self]) n hn)
      simp only [sub_smul, Finset.sum_sub_distrib, h1, h0, sub_self]
    · rw [norms_le_uniformBound n hn, map_zero]
  have hl : minpoly k Q ∈ Polynomial.lifts cst := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := (hcs _).mp (hEc n)
    exact ⟨c, hc.symm⟩
  obtain ⟨P, hP⟩ := (mem_lifts _).mp hl
  have hdeg : P.natDegree = (minpoly k Q).natDegree := by
    rw [← hP, natDegree_map_eq_of_injective cst.injective]
  obtain ⟨c, hc, hcf⟩ := hroot P (by omega) (fun γ n => cst.injective (by
    rw [← hcg, ← coeff_map, hP, hfix]))
  refine ⟨cst c, ?_, (hcs _).mpr ⟨c, rfl⟩, fun γ => by rw [hcg, hcf]⟩
  rw [← hP]
  exact hc.map

theorem fixed_horizontal_matrix_is_scalar (hE : Der E) (cst : C →+* k) (g : Γ → (C ≃+* C)) (hcs : ∀ a, E a = 0 ↔ ∃ c, a = cst c)
    (hcg : ∀ γ c, τ γ (cst c) = cst (g γ c))
    (hroot : ∀ P : Polynomial C, 0 < P.natDegree → (∀ γ n, g γ (P.coeff n) = P.coeff n) →
      ∃ c, P.IsRoot c ∧ ∀ γ, g γ c = c)
    (hR : 0 < R) {B : Matrix (Fin R) (Fin R) k}
    (hirr : ∀ W : Submodule k (Fin R → k), IsStableSubmodule₈ (nb E B) W → isGroupStableSubspace τ W → W = ⊥ ∨ W = ⊤)
    {Q : Matrix (Fin R) (Fin R) k} (hQ : isHorizontalMatrix E B Q) (hQf : ∀ γ i j, τ γ (Q i j) = Q i j) :
    ∃ x : k, ∀ v, Q.mulVec v = x • v := by
  obtain ⟨x, hx, hEx, hxf⟩ := exists_fixed_constant_root_minpoly hE cst g hcs hcg hroot hR hQ hQf
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_isRoot_minpoly hR Q x hx
  let K : Submodule k (Fin R → k) := LinearMap.ker (Matrix.toLin' Q - x • LinearMap.id)
  have hK : ∀ w, w ∈ K ↔ Q.mulVec w = x • w := fun w => by
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
  have h1 : IsStableSubmodule₈ (nb E B) K := fun w hw => by
    rw [hK] at hw ⊢
    rw [hQ, hw, connection_smul hE, hEx, zero_smul, zero_add]
  have h2 : isGroupStableSubspace τ K := fun γ w hw => by
    rw [hK] at hw ⊢
    have h3 := map_mulVec_vectorMap (τ γ) Q w
    rw [matrix_map_eq_of_entries_fixed (hQf γ)] at h3
    rw [h3, hw, vectorMap_smul, hxf]
  rcases hirr K h1 h2 with h | h
  · have h4 : v ∈ K := (hK v).mpr hv
    rw [h, Submodule.mem_bot] at h4
    exact absurd h4 hv0
  · exact ⟨x, fun w => (hK w).mp (h ▸ Submodule.mem_top)⟩

end
end AbsoluteGrothendieck.HolonomyTower.Desc
