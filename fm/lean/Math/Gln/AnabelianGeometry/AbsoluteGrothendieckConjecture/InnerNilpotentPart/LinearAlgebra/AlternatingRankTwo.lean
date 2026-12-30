import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
open Matrix Module
noncomputable section

theorem exists_ne_zero_linearIndependent_add_smul {K Y ι : Type} [Field K] [Infinite K] [AddCommGroup Y] [Module K Y] [Fintype ι] [DecidableEq ι]
    (v z : ι → Y) (hv : LinearIndependent K v) : ∃ t : K, t ≠ 0 ∧ LinearIndependent K (fun j => v j + t • z j) := by
  classical
  have hφ : ∀ i : ι, ∃ φ : Y →ₗ[K] K, ∀ j, φ (v j) = if i = j then 1 else 0 := by
    intro i
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Basis.span hv).coord i)
    refine ⟨g, fun j => ?_⟩
    have h1 := LinearMap.congr_fun hg (Basis.span hv j)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.coord_apply, Basis.repr_self] at h1
    rw [Basis.span_apply] at h1
    rw [h1, Finsupp.single_apply]
    simp only [eq_comm]
  choose φ hφ using hφ
  let N : Matrix ι ι K := Matrix.of fun i j => φ i (z j)
  let q : Polynomial K := (1 + (Polynomial.X : Polynomial K) • N.map Polynomial.C).det
  have hq : ∀ t : K, q.eval t = (1 + t • N).det := by
    intro t
    have h1 := RingHom.map_det (Polynomial.evalRingHom t) (1 + (Polynomial.X : Polynomial K) • N.map Polynomial.C)
    rw [Polynomial.coe_evalRingHom] at h1
    rw [h1]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h] <;> exact mul_comm _ _
  have hq0 : q ≠ 0 := by
    intro h
    have h1 := hq 0
    rw [h] at h1
    simp at h1
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : K) q.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hq0] at ht
  refine ⟨t, ht.1, Fintype.linearIndependent_iff.2 fun c hc => ?_⟩
  have hd : (1 + t • N).det ≠ 0 := by rw [← hq]; exact ht.2
  have hz : (1 + t • N) *ᵥ c = 0 := by
    funext i
    have h1 := congrArg (φ i) hc
    simp only [map_sum, map_smul, map_add, hφ, map_zero, smul_eq_mul] at h1
    rw [Pi.zero_apply, ← h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, N,
      Matrix.of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hz) i

theorem alternatingRankLeTwo_holds₂ : AlternatingRankLeTwo := by
  intro K U Y _ _ _ _ _ _ _ μ halt hrk
  classical
  have hsk : ∀ x y, μ x y = - μ y x := by
    intro x y
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  obtain ⟨x0, hx0⟩ : ∃ x0 : U, ∀ x, finrank K (LinearMap.range (μ x)) ≤ finrank K (LinearMap.range (μ x0)) := by
    have hb : BddAbove (Set.range fun x => finrank K (LinearMap.range (μ x))) :=
      ⟨2, by rintro _ ⟨x, rfl⟩; exact hrk x⟩
    obtain ⟨x0, h0⟩ := Nat.sSup_mem (Set.range_nonempty fun x => finrank K (LinearMap.range (μ x))) hb
    exact ⟨x0, fun x => (le_csSup hb ⟨x, rfl⟩).trans h0.ge⟩
  let b := Module.finBasis K (LinearMap.range (μ x0))
  have ha : ∀ i, ∃ a : U, μ x0 a = b i := fun i => (b i).2
  choose a ha using ha
  have h1 : ∀ x k, μ x0 k = 0 → μ x k ∈ LinearMap.range (μ x0) := by
    intro x k hk
    by_contra hn
    have hb : LinearIndependent K (fun i => (b i : Y)) :=
      b.linearIndependent.map' (LinearMap.range (μ x0)).subtype (Submodule.ker_subtype _)
    have hn2 : μ x k ∉ Submodule.span K (Set.range fun i => (b i : Y)) := fun h =>
      hn ((Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i).2)) h)
    obtain ⟨t, ht, hi⟩ := exists_ne_zero_linearIndependent_add_smul _ (fun o : Option _ => o.casesOn' (0 : Y) fun i => μ x (a i)) (hb.option hn2)
    have h2 := finrank_span_eq_card hi
    have h3 : Fintype.card (Option (Fin (finrank K (LinearMap.range (μ x0))))) ≤
        finrank K (LinearMap.range (μ (x0 + t • x))) := by
      rw [← h2]
      refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact ⟨t⁻¹ • k, by simp [hk, ht]⟩
      | some i => exact ⟨a i, by simp [ha]⟩
    have h4 := hx0 (x0 + t • x)
    simp only [Fintype.card_option, Fintype.card_fin] at h3
    omega
  have h2 : ∀ x : U, ∃ (c : _ → K) (k : U), μ x0 k = 0 ∧ x = ∑ i, c i • a i + k := by
    intro x
    refine ⟨b.repr ⟨μ x0 x, x, rfl⟩, x - ∑ i, b.repr ⟨μ x0 x, x, rfl⟩ i • a i, ?_, by abel⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨μ x0 x, x, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simp only [map_sub, map_sum, map_smul, ha]
    rw [h, sub_self]
  obtain ⟨w, hw⟩ : ∃ w : Y, ∀ i j, μ (a i) (a j) ∈ Submodule.span K {w} := by
    by_cases h : ∃ i j, μ (a i) (a j) ≠ 0
    · obtain ⟨i0, j0, h0⟩ := h
      have hne : i0 ≠ j0 := by rintro rfl; exact h0 (halt _)
      refine ⟨μ (a i0) (a j0), fun i j => ?_⟩
      have hr := hrk x0
      have : i = j ∨ (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) := by
        simp only [ne_eq, Fin.ext_iff] at hne ⊢
        have := i.2; have := j.2; have := i0.2; have := j0.2
        omega
      rcases this with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [halt]; exact Submodule.zero_mem _
      · exact Submodule.mem_span_singleton_self _
      · exact (hsk (a i) (a j)).symm ▸ Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    · push Not at h
      exact ⟨0, fun i j => by rw [h]; exact Submodule.zero_mem _⟩
  have hle : Submodule.span K {y | ∃ x x', y = μ x x'} ≤ LinearMap.range (μ x0) ⊔ Submodule.span K {w} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, x', rfl⟩
    obtain ⟨c, k, hk, hx⟩ := h2 x
    obtain ⟨c', k', hk', hx'⟩ := h2 x'
    have e : μ x x' = ∑ j, c' j • ∑ i, c i • μ (a i) (a j) + ∑ j, c' j • (- μ (a j) k) + μ x k' := by
      conv_lhs => rw [hx', map_add, map_sum]
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← smul_add, ← hsk]
      conv_lhs => rw [hx]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [SetLike.mem_coe, e]
    refine add_mem (add_mem ?_ ?_) (Submodule.mem_sup_left (h1 _ _ hk'))
    · exact Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw i j)))
    · exact Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.neg_mem _ (h1 _ _ hk)))
  have h3 := Submodule.finrank_mono hle
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (μ x0)) (Submodule.span K {w})
  have h5 : finrank K (Submodule.span K ({w} : Set Y)) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({w} : Set Y)
  have h6 := hrk x0
  omega
end
end AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
