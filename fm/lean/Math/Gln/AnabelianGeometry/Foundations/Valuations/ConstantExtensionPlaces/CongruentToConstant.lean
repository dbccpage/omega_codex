import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ExtensionComparison

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem exists_valuation_aeval_lt_one₂ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (V : HPlace ka K)
    [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)] (a : K) (ha : a ∈ V.1) :
    ∃ P : ka[X], P ≠ 0 ∧ V.1.valuation (aeval a P) < 1 := by
  classical
  set Q := V.ring ⧸ (V.max).comap V.ring.subtype
  set N := Module.finrank ka Q
  let f : Fin (N + 1) → Q := fun i =>
    Submodule.Quotient.mk (⟨a ^ (i : ℕ), V.1.pow_mem ha _⟩ : V.ring)
  have hnli : ¬ LinearIndependent ka f := by
    intro h
    have := h.fintype_card_le_finrank
    simp [N] at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  refine ⟨∑ i : Fin (N + 1), C (g i) * X ^ (i : ℕ), ?_, ?_⟩
  · intro h0
    have := congrArg (fun p => Polynomial.coeff p (i0 : ℕ)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i0] at this
    · simp at this; exact hi0 this
    · intro j _ hj
      rw [if_neg]
      intro h; exact hj (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hmk : Submodule.Quotient.mk (∑ i : Fin (N + 1), g i • (⟨a ^ (i : ℕ), V.1.pow_mem ha _⟩ : V.ring)) =
        (0 : Q) := by
      rw [← hg]; change (Submodule.mkQ _) _ = _; rw [map_sum]; simp only [map_smul, f]; rfl
    rw [Submodule.Quotient.mk_eq_zero] at hmk
    have hv : V.1.valuation ((∑ i : Fin (N + 1), g i • (⟨a ^ (i : ℕ), V.1.pow_mem ha _⟩ : V.ring) : V.ring) : K) < 1 :=
      hmk
    convert hv using 2
    simp [Polynomial.aeval_def, Polynomial.eval₂_finset_sum, Algebra.smul_def]

end G
end PadicSections

end

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem exists_valuation_sub_constant_lt_one {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (V : HPlace ka K)
    [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)]
    (W : ValuationSubring (ConstantFieldCompositum₃ ka K)) (hW : W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)
    (a : K) (ha : a ∈ V.1) :
    ∃ c : closureConstantSubfield ka K, W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K c) < 1 := by
  classical
  obtain ⟨P, hP0, hPv⟩ := exists_valuation_aeval_lt_one₂ V a ha
  by_contra hno
  push_neg at hno
  set PO := P.map (algebraMap ka (AlgebraicClosure K)) with hPO
  have hPO0 : PO ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ka _).injective).2 hP0
  have hsplit : C PO.leadingCoeff * (PO.roots.map (fun r => X - C r)).prod = PO :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits PO))
  have hmem : ∀ r ∈ PO.roots, r ∈ closureConstantSubfield ka K := by
    intro r hr
    refine mem_closureConstantSubfield_of_isIntegral (IsAlgebraic.isIntegral ⟨P, hP0, ?_⟩)
    have := (Polynomial.mem_roots hPO0).1 hr
    rwa [Polynomial.IsRoot, hPO, Polynomial.eval_map_algebraMap] at this
  have hlc : PO.leadingCoeff ∈ closureConstantSubfield ka K := by
    rw [hPO, Polynomial.leadingCoeff_map]
    exact mem_closureConstantSubfield_of_isIntegral isIntegral_algebraMap
  have hlc0 : PO.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hPO0
  set ιa := algebraMap K (ConstantFieldCompositum₃ ka K) a
  let s' : Multiset (ConstantFieldCompositum₃ ka K) :=
    PO.roots.attach.map (fun r => ιa - ConstantInConstExt ka K ⟨r.1, hmem r.1 r.2⟩)
  set z := algebraMap K (ConstantFieldCompositum₃ ka K) (aeval a P)
  have hz : z = ConstantInConstExt ka K ⟨_, hlc⟩ * s'.prod := by
    apply Subtype.ext
    have h1 : ((z : ConstantFieldCompositum₃ ka K) : AlgebraicClosure K) = PO.eval (algebraMap K (AlgebraicClosure K) a) := by
      rw [hPO, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]; rfl
    have h2 : ((s'.prod : ConstantFieldCompositum₃ ka K) : AlgebraicClosure K) =
        (PO.roots.map (fun r => algebraMap K (AlgebraicClosure K) a - r)).prod := by
      have := map_multiset_prod (ConstantFieldCompositum₃ ka K).val s'
      refine this.trans (congrArg Multiset.prod ?_)
      simp only [s', Multiset.map_map, Function.comp_def]
      conv_rhs => rw [← Multiset.attach_map_val PO.roots]
      rw [Multiset.map_map]; rfl
    have h3 : PO.eval (algebraMap K (AlgebraicClosure K) a) = PO.leadingCoeff *
        (PO.roots.map (fun r => algebraMap K (AlgebraicClosure K) a - r)).prod := by
      conv_lhs => rw [← hsplit]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl (fun r _ => by simp)
    rw [IntermediateField.coe_mul, h1, h2, h3]
    rfl
  have hzv : W.valuation z < 1 := (valuation_algebraMap_lt_one_iff_of_comap_eq₄ V.1 W hW _).2 hPv
  have hfac : ∀ y ∈ s', W.valuation y = 1 := by
    intro y hy
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hy
    refine le_antisymm ?_ (hno _)
    rw [ValuationSubring.valuation_le_one_iff]
    have hia : ιa ∈ W := by
      rw [← ValuationSubring.mem_comap (f := algebraMap K (ConstantFieldCompositum₃ ka K)), hW]; exact ha
    exact W.sub_mem hia (constantInConstExt_mem_valuationSubring W _)
  have hprod : W.valuation s'.prod = 1 := by
    rw [map_multiset_prod]
    refine Multiset.prod_eq_one (fun y hy => ?_)
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hy
    exact hfac u hu
  have hlcv : W.valuation (ConstantInConstExt ka K ⟨_, hlc⟩) = 1 :=
    valuation_constantInConstExt W _ (fun h => hlc0 (congrArg Subtype.val h))
  rw [hz, map_mul, hlcv, hprod, one_mul] at hzv
  exact lt_irrefl _ hzv

end G
end PadicSections

end
