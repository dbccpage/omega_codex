import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module
variable {l : ℕ} [Fact l.Prime] {M E : Type} [AddCommGroup M] [Module ℚ_[l] M] [AddCommGroup E] [Module ℚ_[l] E] (L : AddSubgroup (M →ₗ[ℚ_[l]] E))
theorem q3_sat (x : M →ₗ[ℚ_[l]] E) : x ∈ Submodule.span (RationalSubfieldOfPadics l) (L : Set (M →ₗ[ℚ_[l]] E)) ↔ ∃ N : ℤ, N ≠ 0 ∧ N • x ∈ L := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, n, h⟩ := hx
      obtain ⟨N', n', h'⟩ := hy
      refine ⟨N * N', mul_ne_zero n n', ?_⟩
      rw [smul_add]
      refine add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact zsmul_mem h _
      · rw [mul_smul]; exact zsmul_mem h' _
    | smul c x _ hx =>
      obtain ⟨N, n, h⟩ := hx
      obtain ⟨q, hq⟩ : c.1 ∈ (algebraMap ℚ ℚ_[l]).fieldRange := Subfield.bot_eq_of_charZero (K := ℚ_[l]) ▸ c.2
      refine ⟨q.den * N, mul_ne_zero (by simp) n, ?_⟩
      have e : ((q.den : ℤ) * N) • c • x = q.num • N • x := by
        rw [show c • x = c.1 • x from rfl, ← hq, ← Int.cast_smul_eq_zsmul ℚ_[l], ← Int.cast_smul_eq_zsmul ℚ_[l] q.num, ← Int.cast_smul_eq_zsmul ℚ_[l] N, smul_smul, smul_smul]
        congr 1
        have : ((q.den : ℚ) * q : ℚ) = q.num := Rat.den_mul_eq_num q
        have := congrArg (algebraMap ℚ ℚ_[l]) this
        simp only [map_mul, map_natCast, map_intCast] at this
        push_cast
        linear_combination (N : ℚ_[l]) * this
      rw [e]; exact zsmul_mem h _
  · rintro ⟨N, n, h⟩
    have := Submodule.smul_mem _ ((N : RationalSubfieldOfPadics l)⁻¹) (Submodule.subset_span (R := RationalSubfieldOfPadics l) h)
    rwa [← Int.cast_smul_eq_zsmul (RationalSubfieldOfPadics l), smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 n), one_smul] at this
theorem idp_span_of_linearIndependent (h : ∀ (n : ℕ) (x : Fin n → M →ₗ[ℚ_[l]] E), (∀ i, x i ∈ L) → LinearIndependent ℤ x → LinearIndependent ℚ_[l] x) :
    IndependenceExtendsToPadics (Submodule.span (RationalSubfieldOfPadics l) (L : Set (M →ₗ[ℚ_[l]] E))) := by
  intro n x hx li
  choose N n0 hN using fun i => (q3_sat L _).1 (hx i)
  have a := h n (fun i => N i • x i) hN (by
    rw [Fintype.linearIndependent_iff] at li ⊢
    intro c hc i
    have := li (fun i => ((c i * N i : ℤ) : RationalSubfieldOfPadics l)) (by simpa only [Int.cast_smul_eq_zsmul, mul_smul] using hc) i
    exact (mul_eq_zero.1 (Int.cast_eq_zero.1 this)).resolve_right (n0 i))
  rw [Fintype.linearIndependent_iff] at a ⊢
  intro c hc i
  have := a (fun i => c i / N i) (by
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, div_mul_cancel₀ _ (Int.cast_ne_zero.2 (n0 i))]) i
  exact (div_eq_zero_iff.1 this).resolve_right (Int.cast_ne_zero.2 (n0 i))
theorem linearMap_eq_of_zsmul_eq {N : ℤ} (n : N ≠ 0) {x y : M →ₗ[ℚ_[l]] E} (h : N • x = N • y) : x = y := by
  rw [← Int.cast_smul_eq_zsmul ℚ_[l], ← Int.cast_smul_eq_zsmul ℚ_[l]] at h
  exact smul_right_injective _ (Int.cast_ne_zero.2 n) h
end ProPGrothendieck.AbsoluteGenusZero.N
