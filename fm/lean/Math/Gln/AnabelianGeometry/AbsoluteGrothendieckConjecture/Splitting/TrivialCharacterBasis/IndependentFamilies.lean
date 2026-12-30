import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.RankOfValues

namespace AbsoluteGrothendieck.WeightTowerSplitting.Cons
open Matrix Module AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
noncomputable section

theorem co_ext {K V ι κ : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (v : ι → V)
    (s : κ → ι) (hs : LinearIndependent K (v ∘ s)) (t : Set ι) : ∃ (n : ℕ) (w : Fin n → ι), (∀ i, w i ∈ t) ∧
      LinearIndependent K (v ∘ Sum.elim s w) ∧ v '' t ⊆ Submodule.span K (Set.range (v ∘ Sum.elim s w)) := by
  classical
  have hinj : Function.Injective s := hs.injective.of_comp
  obtain ⟨b, hbt, hsb, hsp, hb⟩ := exists_linearIndepOn_extension ((linearIndepOn_range_iff hinj v).2 hs)
    (Set.subset_union_left (t := t))
  have hfin : Finite b := LinearIndependent.finite_of_isNoetherian hb
  have hc : Finite (b \ Set.range s : Set ι) := (Set.toFinite b).sdiff.to_subtype
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin (b \ Set.range s : Set ι)
  have hr : Set.range (Sum.elim s fun i => (ε.symm i : ι)) = b := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i | i, rfl⟩
      · exact hsb ⟨i, rfl⟩
      · exact (ε.symm i).2.1
    · intro x hx
      by_cases h : x ∈ Set.range s
      · obtain ⟨i, rfl⟩ := h
        exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr (ε ⟨x, hx, h⟩), by simp⟩
  have hi : Function.Injective (Sum.elim s fun i => (ε.symm i : ι)) := by
    rintro (i | i) (j | j) h
    · rw [hinj h]
    · exact absurd ⟨i, h⟩ (ε.symm j).2.2
    · exact absurd ⟨j, h.symm⟩ (ε.symm i).2.2
    · rw [ε.symm.injective (Subtype.ext h)]
  refine ⟨n, fun i => ε.symm i, fun i => (hbt (ε.symm i).2.1).resolve_left (ε.symm i).2.2, ?_, ?_⟩
  · rw [← linearIndepOn_range_iff hi, hr]; exact hb
  · rw [Set.range_comp, hr]
    exact (Set.image_mono Set.subset_union_right).trans hsp

theorem co_ker {S K κ : Type} [CommRing S] [Field K] [Fintype κ] [DecidableEq κ] {n : ℕ} (E : S →+* K)
    (C : Matrix κ (Fin n) S) (hC : LinearIndependent K fun j r => E (C j r)) (v : Fin n → K)
    (hv : C.map E *ᵥ v = 0) :
    v ∈ Submodule.span K ((fun (w : Fin n → S) r => E (w r)) '' {w | C *ᵥ w = 0}) := by
  obtain ⟨σ, hσ⟩ := minor_field hC
  let G : Matrix (Fin n) κ S := Matrix.of fun r i => if r = σ i then 1 else 0
  have hCG : C * G = Matrix.of fun i j => C i (σ j) := by
    ext i j; simp [G, Matrix.mul_apply]
  have hd : E (C * G).det ≠ 0 := by
    rw [RingHom.map_det, hCG]; exact hσ
  let Q : Matrix (Fin n) (Fin n) S := (C * G).det • 1 - G * ((C * G).adjugate * C)
  have hQ : C * Q = 0 := by
    simp only [Q, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hQv : Q.map E *ᵥ v = E (C * G).det • v := by
    have : Q.map E = E (C * G).det • 1 - G.map E * ((C * G).adjugate.map E * C.map E) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]
      ext i j
      by_cases h : i = j <;> simp [Q, h, -Matrix.map_mul]
    rw [this, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero, mulVec_zero, sub_zero,
      smul_mulVec, one_mulVec]
  have hs : Q.map E *ᵥ v = ∑ r, v r • fun i => E (Q.col r i) := by
    funext i
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [← Submodule.smul_mem_iff _ hd, ← hQv, hs]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_image_of_mem _ (?_ : C *ᵥ Q.col r = 0)))
  funext j
  exact congrFun (congrFun hQ j) r

theorem co_coord {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] {n : ℕ} (f : ι → Fin n → S)
    (τ : Fin n ≃ ι) : ∃ (g : S) (π : Matrix ι (Fin n) S), g = (Matrix.of fun c r => f (τ c) r).det ∧
      (∀ x y, (π *ᵥ f y) x = if x = y then g else 0) ∧ ∀ v, g • v = ∑ x, (π *ᵥ v) x • f x := by
  let N : Matrix (Fin n) (Fin n) S := (Matrix.of fun c r => f (τ c) r)ᵀ
  refine ⟨N.det, Matrix.of fun x r => N.adjugate (τ.symm x) r, det_transpose _, fun x y => ?_, fun v => ?_⟩
  · have := congrFun (congrFun (Matrix.adjugate_mul N) (τ.symm x)) (τ.symm y)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [← this]
    simp [mulVec, dotProduct, N]
  · have h : N.det • v = N *ᵥ (N.adjugate *ᵥ v) := by
      rw [mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec]
    rw [h, ← τ.sum_comp]
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [N, mulVec, dotProduct, mul_comm]

end
end AbsoluteGrothendieck.WeightTowerSplitting.Cons
