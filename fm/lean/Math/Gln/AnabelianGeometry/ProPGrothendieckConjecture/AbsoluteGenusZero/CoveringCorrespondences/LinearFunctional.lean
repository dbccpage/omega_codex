import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function

theorem s5_fun {p : ℕ} [Fact p.Prime] {E M : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M]
    {L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E)} (h : IndependenceExtendsToPadics L) {n : ℕ} (x : Fin n → M →ₗ[ℚ_[p]] E) (hx : ∀ i, x i ∈ L)
    (c : Fin n → ℚ_[p]) (hc : ∑ i, c i • x i = 0) (φ : Dual (RationalSubfieldOfPadics p) ℚ_[p]) : ∑ i, φ (c i) • x i = 0 := by
  classical
  set V : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E) := Submodule.span (RationalSubfieldOfPadics p) (Set.range x) with hV
  haveI : FiniteDimensional (RationalSubfieldOfPadics p) V := FiniteDimensional.span_of_finite _ (Set.finite_range x)
  have hVL : V ≤ L := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hx i)
  let b := Module.finBasis (RationalSubfieldOfPadics p) V
  have hb : LinearIndependent ℚ_[p] (fun s => (b s : M →ₗ[ℚ_[p]] E)) :=
    h _ _ (fun s => hVL (b s).2) (b.linearIndependent.map' V.subtype V.ker_subtype)
  let y : Fin n → V := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hy : ∀ i, x i = ∑ s, b.repr (y i) s • (b s : M →ₗ[ℚ_[p]] E) := fun i => by
    have := congrArg V.subtype (b.sum_repr (y i))
    rw [map_sum] at this
    exact this.symm
  have h0 : ∀ s, ∑ i, b.repr (y i) s • c i = 0 := by
    refine Fintype.linearIndependent_iff.1 hb _ ?_
    rw [← hc]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [hy i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_assoc, smul_comm]
  have h1 : ∀ s, ∑ i, b.repr (y i) s * φ (c i) = 0 := fun s => by
    have := congrArg φ (h0 s)
    simpa [map_sum, map_smul] using this
  calc ∑ i, φ (c i) • x i = ∑ i, ∑ s, (b.repr (y i) s * φ (c i)) • (b s : M →ₗ[ℚ_[p]] E) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hy i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_comm, mul_smul]
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [← Finset.sum_smul, h1, zero_smul]

theorem s5_holds : S5 := by
  intro p r _ E M W _ _ _ _ _ _ L ι e h he hL n x hx hi
  have hk : ∀ k, ∀ z ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L, ∃ i, x = j ∘ₗ ι i}, z ∘ₗ e k ∈ L := by
    intro k z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨j, hj, i, rfl⟩ := hz; exact hL j hj i k
    | zero => simp
    | add a b _ _ ha hb => rw [LinearMap.add_comp]; exact L.add_mem ha hb
    | smul a b _ hb => exact L.smul_mem a hb
  refine Fintype.linearIndependent_iff.2 fun c hc a => ?_
  refine (Module.forall_dual_apply_eq_zero_iff (RationalSubfieldOfPadics p) (c a)).1 fun φ => ?_
  refine Fintype.linearIndependent_iff.1 hi (fun i => φ (c i)) ?_ a
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← he]
  refine iSup_le fun k => ?_
  rintro _ ⟨v, rfl⟩
  have := s5_fun h (fun i => x i ∘ₗ e k) (fun i => hk k _ (hx i)) c (by
    ext w
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hc (e k w)) φ
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun this v

end ProPGrothendieck.AbsoluteGenusZero.N
