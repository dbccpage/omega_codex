import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {Q R : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [AddCommGroup R]
def by_L (x : Q) (φ : LocallyConstant Q R) : LocallyConstant Q R := φ.comap ⟨fun t => x * t, continuous_const_mul _⟩
omit [AddCommGroup R] in
theorem by_L_apply (x : Q) (φ : LocallyConstant Q R) (t) : by_L x φ t = φ (x * t) := rfl
theorem by_lc (φ : LocallyConstant Q R) : IsLocallyConstant fun x => by_L x φ := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro ψ
  have h : IsLocallyConstant fun z : Q × Q => φ (z.1 * z.2) - ψ z.2 :=
    (φ.isLocallyConstant.comp_continuous (by fun_prop)).sub (ψ.isLocallyConstant.comp_continuous continuous_snd)
  have h2 := isClosedMap_fst_of_compactSpace _ (h.isOpen_fiber 0).isClosed_compl
  convert h2.isOpen_compl using 1
  ext x
  simp [LocallyConstant.ext_iff, by_L_apply, sub_eq_zero]
theorem sum_fin_telescope_ring {n : ℕ} (G : ℕ → R) : ∑ i : Fin n, (G (i + 1) - G i) = G n - G 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => G (i + 1) - G i), Finset.sum_range_sub]
theorem by_rel {D : Type} [Group D] {g : ℕ} (a b : Fin g → D) (c : Fin 0 → D) : rel a b c = wa a b g := by
  rw [← wc_top_eq_rel, cuspPrefix_zero]
theorem by_ind {p : ℕ} [Fact p.Prime] {g : ℕ} (S : ProPSurfaceGroup p g 0 Q) (H : Subgroup Q) (hH : IsClosed (H : Set Q))
    (ha : ∀ i, S.a i ∈ H) (hb : ∀ i, S.b i ∈ H) (x : Q) : x ∈ H := by
  have : Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [ha i, hb i, i.elim0]
  exact hH.closure_subset_iff.2 this (S.dense x)
end
theorem boundaryPairsWithRelation_holds : BoundaryPairsWithRelation := by
  intro g Q _ _ _ R D _ _ π V o a b c ξ ψ ω hV ad co hξ hD
  have hL : ∀ x, by_L x ξ ∈ V := fun x => hV x ξ hξ _ fun _ => rfl
  have ho : ∀ x y, o (x * y) ξ = o x ξ + o y (by_L (π x) ξ) := fun x y => co x y ξ hξ _ fun _ => rfl
  have hi : ∀ x y, o (x * y⁻¹) ξ = o x ξ - o y (by_L (π (x * y⁻¹)) ξ) := fun x y => by
    have := ho (x * y⁻¹) y
    rw [inv_mul_cancel_right] at this
    rw [this]; abel
  have o1 : o 1 ξ = 0 := by
    have := co 1 1 ξ hξ ξ (by simp)
    simpa using this
  have sb : ∀ x y z, o x (by_L y ξ - by_L z ξ) = o x (by_L y ξ) - o x (by_L z ξ) := fun x y z => by
    rw [eq_sub_iff_add_eq, ← ad x _ (V.sub_mem (hL y) (hL z)) _ (hL z), sub_add_cancel]
  have t1 := sum_fin_telescope_ring (n := g) fun i => o (wa a b i) ξ
  simp only [handlePrefix_zero, o1, sub_zero] at t1
  rw [by_rel, ← t1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ψ i = by_L (π (wa a b i * a i * b i * (a i)⁻¹)) ξ - by_L (π (wa a b i)) ξ := by
    ext s
    have := (hD i (π (wa a b i) * s)).1
    simp only [dA, ← map_handlePrefix, inv_mul_cancel_left] at this
    rw [← neg_neg (ψ i s), ← this, neg_sub]
    simp only [LocallyConstant.sub_apply, by_L_apply, map_mul, map_inv]
    congr 2; group
  have e2 : ω i = by_L (π (wa a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹)) ξ - by_L (π (wa a b i * a i)) ξ := by
    ext s
    have := (hD i (π (wa a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹) * s)).2
    simp only [dA, dB, ← map_handlePrefix, map_mul, map_inv] at this
    simp only [LocallyConstant.sub_apply, by_L_apply, map_mul, map_inv]
    refine Eq.trans ?_ (this.symm.trans ?_)
    · congr 1; group
    · congr 2; group
  have : wa a b (i + 1) = wa a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹ := by rw [wa_succ_eq_mul_commutator]; group
  rw [this, hi, hi, ho, ho, e1, e2, sb, sb]
  abel
end ProPGrothendieck.CuspidalExtension
