import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalLattice.Reduction

namespace AbsoluteGrothendieck.HolonomyTower.LocalLattice
noncomputable section

theorem exists_dual_matrix_of_linearIndependent {k : Type} [Field k] {q R : ℕ} (v : Fin q → Fin R → k) (hv : LinearIndependent k v) :
    ∃ M : Matrix (Fin q) (Fin R) k, ∀ i j, ∑ r, M j r * v i r = if i = j then 1 else 0 := by
  classical
  let b := Module.Basis.span hv
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap)
  refine ⟨LinearMap.toMatrix' g, fun i j => ?_⟩
  have hb : ((Module.Basis.span hv i : _) : Fin R → k) = v i := by
    rw [Module.Basis.span_apply hv i]
  have h1 : g (v i) j = if i = j then 1 else 0 := by
    rw [← hb]
    have := LinearMap.congr_fun hg (b i)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at this
    rw [this, Module.Basis.equivFun_self]
  have h2 := congrFun (LinearMap.toMatrix'_mulVec g (v i)) j
  rw [h1] at h2
  simp only [Matrix.mulVec, dotProduct] at h2
  exact h2

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra k K] {O : Subring K} {s : K}

theorem exists_pow_mul_mem_of_valuation {O' : Subring K} (hsO : s ∈ O') (hs0 : s ≠ 0)
    (hval : ∀ x : K, x ≠ 0 → ∃ (e : ℤ) (y : K), y ∈ O' ∧ x = s ^ e * y) {q : ℕ} (c : Fin q → K) :
    ∃ E : ℕ, ∀ i, s ^ E * c i ∈ O' := by
  classical
  have hex : ∀ i, ∃ e : ℤ, ∃ y ∈ O', c i = s ^ e * y := by
    intro i
    by_cases h : c i = 0
    · exact ⟨0, 0, O'.zero_mem, by simp [h]⟩
    · obtain ⟨e, y, hy, h'⟩ := hval _ h
      exact ⟨e, y, hy, h'⟩
  choose e y hy hc using hex
  refine ⟨∑ i, (e i).natAbs, fun i => ?_⟩
  have hle : (e i).natAbs ≤ ∑ i, (e i).natAbs :=
    Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnn : 0 ≤ ((∑ i, (e i).natAbs : ℕ) : ℤ) + e i := by omega
  rw [hc i, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hs0, ← Int.toNat_of_nonneg hnn, zpow_natCast]
  exact O'.mul_mem (O'.pow_mem hsO _) (hy i)

theorem exists_reduced_relation_of_relation (D : constantTermDecomposition k O s) {red : K →ₗ[k] k}
    (hr : ∀ x ∈ O, ∃ y ∈ O, x = algebraMap k K (red x) + s * y) {O' : Subring K}
    (hOO : ∀ x ∈ O, x ∈ O') (hs0 : s ≠ 0)
    (hval : ∀ x : K, x ≠ 0 → ∃ (e : ℤ) (y : K), y ∈ O' ∧ x = s ^ e * y)
    (hzero : ∀ x : K, (∀ N : ℕ, ∃ y ∈ O', x = s ^ N * y) → x = 0) {q R : ℕ}
    (ψ : Fin q → Fin R → K) (hψ : ∀ i r, ψ i r ∈ O) (c : Fin q → K) (hc : c ≠ 0)
    (hrel : ∀ r, ∑ i, c i * ψ i r = 0) :
    ∃ a : Fin q → k, a ≠ 0 ∧ ∀ r, ∑ i, a i * red (ψ i r) = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hli : LinearIndependent k (fun i => fun r => red (ψ i r)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    obtain ⟨r, hr'⟩ := hne g (fun h => hgi (by rw [h]; rfl))
    apply hr'
    have := congrFun hg r
    simpa [Finset.sum_apply, smul_eq_mul] using this
  obtain ⟨M, hM⟩ := exists_dual_matrix_of_linearIndependent _ hli
  choose y hy hψy using fun i r => hr (ψ i r) (hψ i r)
  set Z : Fin q → Fin q → K := fun i j => ∑ r, y i r * algebraMap k K (M j r) with hZ
  have hZO : ∀ i j, Z i j ∈ O' := fun i j =>
    hOO _ (O.sum_mem fun r _ => O.mul_mem (hy i r) (D.alg _))
  have key : ∀ j, c j + s * ∑ i, c i * Z i j = 0 := by
    intro j
    have h1 : ∀ i, ∑ r, ψ i r * algebraMap k K (M j r) = (if i = j then 1 else 0) + s * Z i j := by
      intro i
      have : ∀ r, ψ i r * algebraMap k K (M j r) =
          algebraMap k K (M j r * red (ψ i r)) + s * (y i r * algebraMap k K (M j r)) := by
        intro r
        conv_lhs => rw [hψy i r]
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl (fun r _ => this r), Finset.sum_add_distrib, ← map_sum, hM i j,
        ← Finset.mul_sum]
      split_ifs <;> simp [hZ]
    have h2 : ∑ i, c i * ((if i = j then 1 else 0) + s * Z i j) = 0 := by
      calc ∑ i, c i * ((if i = j then 1 else 0) + s * Z i j)
          = ∑ i, c i * ∑ r, ψ i r * algebraMap k K (M j r) := by simp_rw [h1]
        _ = ∑ r, (∑ i, c i * ψ i r) * algebraMap k K (M j r) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]
        _ = 0 := by simp [hrel]
    rw [← h2]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨E, hE⟩ := exists_pow_mul_mem_of_valuation (hOO _ D.sm) hs0 hval c
  set c' : Fin q → K := fun i => s ^ E * c i with hc'
  have key' : ∀ j, c' j = -(s * ∑ i, c' i * Z i j) := by
    intro j
    have := key j
    simp only [hc']
    rw [eq_neg_iff_add_eq_zero, Finset.mul_sum]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have e : s ^ E * c j + s * (s ^ E * ∑ i, c i * Z i j) = s ^ E * (c j + s * ∑ i, c i * Z i j) := by ring
    rw [e, this, mul_zero]
  have hind : ∀ N : ℕ, ∃ d : Fin q → K, (∀ i, d i ∈ O') ∧ ∀ i, c' i = s ^ N * d i := by
    intro N
    induction N with
    | zero => exact ⟨c', hE, fun i => by simp⟩
    | succ N ih =>
      obtain ⟨d, hd, hcd⟩ := ih
      refine ⟨fun j => -∑ i, d i * Z i j, fun j => O'.neg_mem (O'.sum_mem fun i _ => O'.mul_mem (hd i) (hZO i j)),
        fun j => ?_⟩
      rw [key' j]
      simp_rw [hcd]
      rw [pow_succ]
      simp only [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
  apply hc
  funext i
  have h0 : c' i = 0 := hzero _ fun N => by
    obtain ⟨d, hd, hcd⟩ := hind N
    exact ⟨d i, hd i, hcd i⟩
  simp only [hc'] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hs0)

end
end AbsoluteGrothendieck.HolonomyTower.LocalLattice
