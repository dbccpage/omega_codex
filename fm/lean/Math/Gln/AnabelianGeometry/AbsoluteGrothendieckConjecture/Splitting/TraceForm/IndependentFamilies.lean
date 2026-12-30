import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.MinorsAndAdjugates

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det1
open Matrix
noncomputable section
variable {Λ : Type} [CommRing Λ] [IsDomain Λ] {R : ℕ}

theorem le_finrank_of_linearIndependent_mem (J : Submodule Λ (Fin R → Λ)) {n : ℕ} (v : Fin n → Fin R → Λ) (hJ : ∀ i, v i ∈ J)
    (hv : LinearIndependent Λ v) : n ≤ Module.finrank Λ J := by
  have h1 : LinearIndependent Λ (fun i => (⟨v i, hJ i⟩ : J)) := LinearIndependent.of_comp J.subtype hv
  have h2 := h1.cardinal_le_rank
  have h3 : Module.rank Λ J < Cardinal.aleph0 :=
    (Submodule.rank_le J).trans_lt (Module.rank_lt_aleph0 Λ _)
  rw [← Cardinal.cast_toNat_of_lt_aleph0 h3] at h2
  simpa [Module.finrank] using h2

theorem exists_smul_eq_sum_of_finrank_eq (J : Submodule Λ (Fin R → Λ)) {n : ℕ} (v : Fin n → Fin R → Λ) (hJ : ∀ i, v i ∈ J)
    (hv : LinearIndependent Λ v) (hn : Module.finrank Λ J = n) (w : Fin R → Λ) (hw : w ∈ J) :
    ∃ (c : Λ) (β : Fin n → Λ), c ≠ 0 ∧ c • w = ∑ i, β i • v i := by
  have h1 : ¬ LinearIndependent Λ (Fin.snoc v w : Fin (n + 1) → Fin R → Λ) := fun h => by
    have := le_finrank_of_linearIndependent_mem J _ (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hw
      · simpa using hJ i) h
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h1
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  refine ⟨g (Fin.last n), fun i => -g i.castSucc, fun h0 => ?_, ?_⟩
  · rw [h0, zero_smul, add_zero] at hg
    have := Fintype.linearIndependent_iff.1 hv _ hg
    revert hi
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact fun h => h h0
    · exact fun h => h (this i)
  · simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right hg

theorem exists_linearIndependent_cons_mem (J : Submodule Λ (Fin R → Λ)) (ρ : Fin R → Λ) (hρ : ρ ∈ J) (h0 : ρ ≠ 0) (r : ℕ)
    (hr : r + 1 ≤ Module.finrank Λ J) :
    ∃ m : Fin r → Fin R → Λ, (∀ i, m i ∈ J) ∧ LinearIndependent Λ (Fin.cons ρ m : Fin (r + 1) → Fin R → Λ) := by
  have key : ∃ m : Fin r → J, LinearIndependent Λ (Fin.cons ⟨ρ, hρ⟩ m : Fin (r + 1) → J) := by
    induction r with
    | zero =>
      haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      refine ⟨Fin.elim0, LinearIndependent.of_subsingleton 0 ?_⟩
      intro h
      exact h0 (congrArg Subtype.val h)
    | succ r ih =>
      obtain ⟨m, hm⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hm (by omega)
      exact ⟨Fin.snoc m x, by rw [Fin.cons_snoc_eq_snoc_cons]; exact hx⟩
  obtain ⟨m, hm⟩ := key
  refine ⟨fun i => m i, fun i => (m i).2, ?_⟩
  have e : (Fin.cons ρ (fun i => (m i : Fin R → Λ)) : Fin (r + 1) → Fin R → Λ) =
      J.subtype ∘ (Fin.cons ⟨ρ, hρ⟩ m : Fin (r + 1) → J) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [e]
  exact hm.map' J.subtype J.ker_subtype

theorem linearIndependent_of_columnMinor_ne_zero {n : ℕ} (N : Fin n → Fin R → Λ) (I : Fin n → Fin R) (h : columnMinor N I ≠ 0) :
    LinearIndependent Λ N := by
  refine Fintype.linearIndependent_iff.2 fun g hg => congrFun (eq_zero_of_vecMul_eq_zero h (v := g) ?_)
  funext j
  have := congrFun hg (I j)
  simpa [vecMul, dotProduct] using this

theorem exists_columnMinor_ne_zero {n : ℕ} (N : Fin n → Fin R → Λ) (h : LinearIndependent Λ N) : ∃ I, columnMinor N I ≠ 0 := by
  let K := FractionRing Λ
  let f : (Fin R → Λ) →ₗ[Λ] (Fin R → K) := (Algebra.linearMap Λ K).compLeft (Fin R)
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun x y e => funext fun l =>
    IsFractionRing.injective Λ K (congrFun e l)
  let M : Matrix (Fin n) (Fin R) K := Matrix.of fun i l => algebraMap Λ K (N i l)
  have h1 : LinearIndependent K M.row := (LinearIndependent.iff_fractionRing Λ K).1 (h.map' f hf)
  have h2 := h1.rank_matrix
  rw [rank_eq_finrank_span_cols] at h2
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' K M.col
  letI : Fintype κ := Fintype.ofInjective a ha
  rw [← hs, finrank_span_eq_card hi] at h2
  let e : Fin n ≃ κ := Fintype.equivOfCardEq h2.symm
  refine ⟨a ∘ e, fun h0 => ?_⟩
  have h3 : IsUnit (M.submatrix id (a ∘ e)) := linearIndependent_cols_iff_isUnit.1 (hi.comp e e.injective)
  have h4 := ((isUnit_iff_isUnit_det _).1 h3).ne_zero
  apply h4
  have := (algebraMap Λ K).map_det (Matrix.of fun i j => N i ((a ∘ e) j))
  rw [columnMinor] at h0
  rw [h0, map_zero] at this
  exact this.symm

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det1
