import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.DegreeBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.PowerIndependence

namespace PadicSections
namespace V

open B

theorem transcendental_of_differential_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsFunField k F) (x : F)
    (hx : O.dd (k := k) x ≠ 0) : Transcendental k x := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 x halg
  exact hx ((KaehlerDifferential.D k F).map_algebraMap c)

theorem exists_common_exponent_isRatFuncRegularAtZero {k F : Type} [Field k] [Field F] [Algebra k F] {x : F}
    (hxt : Transcendental k x) (n : ℕ) (a : ℕ → F) (ha : ∀ j, a j ∈ IntermediateField.adjoin k {x}) :
    ∃ M : ℕ, ∀ j < n, IsRatFuncRegularAtZero (k := k) x (x ^ M * a j) := by
  have h := fun j => exists_pow_mul_regular_at_zero hxt (a j) (ha j)
  choose Mj hMj using h
  refine ⟨∑ j ∈ Finset.range n, Mj j, fun j hj => ?_⟩
  have hle : Mj j ≤ ∑ i ∈ Finset.range n, Mj i :=
    Finset.single_le_sum (f := Mj) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, mul_comm (x ^ Mj j), mul_assoc]
  exact isRatFuncRegularAtZero_mul (by simpa using isRatFuncRegularAtZero_polynomial (k := k) x (Polynomial.X ^ d)) (hMj j)

theorem exists_approx_const_add_uniformizer (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) {k F : Type} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunField k F) (x : F) (Dx : HDiv k F) (hDx : IsDivOf k F x Dx)
    (Z : Finset (HPlace k F)) (hZ : ∀ V, V ∈ Z ↔ V.1.valuation x < 1)
    (t : HPlace k F → F) (ht : ∀ V : HPlace k F, V.1.valuation x < 1 → IsUnif V (t V))
    (c : HPlace k F → k) (N : ℕ) :
    ∃ θ : F, ∀ V ∈ Z, V.1.valuation θ ≤ 1 ∧
      V.1.valuation (θ - algebraMap k F (c V) - t V) ≤ V.1.valuation (t V) ^ N := by
  classical
  obtain ⟨-, hunif, -, -, -, -, -⟩ := hB k F hF
  have hφex : ∀ V : HPlace k F, ∃ φ : F →ₐ[k] LaurentSeries k, V ∈ Z → IsLaurentExpansionAt V (t V) φ := by
    intro V
    by_cases hV : V ∈ Z
    · obtain ⟨φ, hφ⟩ := hE k F hF V (t V) (ht V ((hZ V).1 hV)); exact ⟨φ, fun _ => hφ⟩
    · obtain ⟨t', ht'⟩ := hunif V
      obtain ⟨φ, -⟩ := hE k F hF V t' ht'
      exact ⟨φ, fun h => absurd h hV⟩
  choose φ hφ using hφex
  have hpos : ∀ V ∈ Z, 0 < Dx V := fun V hV =>
    (valuation_lt_one_iff_exponent_pos (ht V ((hZ V).1 hV)) (hDx V (t V) (ht V ((hZ V).1 hV)))).1 ((hZ V).1 hV)
  obtain ⟨θ, hθ⟩ := exists_regular_with_prescribed_coeff hB hE hF x Dx hDx Z hpos t φ hφ N
    (fun V j => if j = 0 then c V else if j = 1 then 1 else 0)
  refine ⟨θ, fun V hV => ⟨(hθ V hV).1, ?_⟩⟩
  rw [valuation_le_pow_iff_laurent_coeff_eq_zero (hφ V hV)]
  intro n hn
  have hC : φ V (algebraMap k F (c V)) = HahnSeries.single 0 (c V) := by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  rw [map_sub, map_sub, hC, (hφ V hV).2.1, LaurentSeriesX, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
    HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases hn0 : n < 0
  · rw [((hφ V hV).2.2 θ).1 (hθ V hV).1 n hn0, if_neg (by omega), if_neg (by omega)]; simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [(hθ V hV).2 j (by omega)]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j <;> simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

theorem monogenic_lemma_at_zeros (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) {k F : Type} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunField k F) (x : F) (hx : O.dd (k := k) x ≠ 0)
    (t : HPlace k F → F) (ht : ∀ V : HPlace k F, V.1.valuation x < 1 → IsUnif V (t V))
    (c : HPlace k F → k)
    (hc : ∀ V W : HPlace k F, V.1.valuation x < 1 → W.1.valuation x < 1 → c V = c W → V = W)
    (M : ℕ) :
    {V : HPlace k F | V.1.valuation x < 1}.Finite ∧
      FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
      ∃ θ : F, (∀ V : HPlace k F, V.1.valuation x < 1 → V.1.valuation θ ≤ 1 ∧
          V.1.valuation (θ - algebraMap k F (c V) - t V) ≤ V.1.valuation (t V) ^ M) ∧
        IntermediateField.adjoin (IntermediateField.adjoin k {x}) {θ} = ⊤ ∧
        ∀ g : F, (∀ V : HPlace k F, V.1.valuation x < 1 → V.1.valuation g ≤ 1) →
          ∃ a : ℕ → IntermediateField.adjoin k {x}, (∀ j, IsRatFuncRegularAtZero (k := k) x (a j : F)) ∧
            g = ∑ j ∈ Finset.range (Module.finrank (IntermediateField.adjoin k {x}) F),
              (a j : F) * θ ^ j := by
  classical
  have hxt := transcendental_of_differential_ne_zero hF x hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hxt isAlgebraic_zero
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := hB k F hF
  obtain ⟨Dx, hDx⟩ := hdiv x hx0
  have hZsub : {V : HPlace k F | V.1.valuation x < 1} ⊆ (Dx.support : Set (HPlace k F)) := by
    intro V hV
    obtain ⟨t', ht'⟩ := hunif V
    have := (valuation_lt_one_iff_exponent_pos ht' (hDx V t' ht')).1 hV
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]; omega
  have hZfin : {V : HPlace k F | V.1.valuation x < 1}.Finite :=
    (Dx.support.finite_toSet).subset hZsub
  set Z := hZfin.toFinset with hZdef
  have hZ : ∀ V, V ∈ Z ↔ V.1.valuation x < 1 := fun V => by
    rw [hZdef, Set.Finite.mem_toFinset]; rfl
  obtain ⟨hfin, hnE⟩ := finiteDimensional_and_finrank_le_sum_zeros hB hE hF x hxt Dx hDx Z hZ
  refine ⟨hZfin, hfin, ?_⟩
  set K := IntermediateField.adjoin k {x} with hK
  set n := Module.finrank K F with hn
  obtain ⟨θ, hθ⟩ := exists_approx_const_add_uniformizer hB hE hF x Dx hDx Z hZ t ht c (max M 2)
  have hpos : ∀ V ∈ Z, 0 < Dx V := fun V hV =>
    (valuation_lt_one_iff_exponent_pos (ht V ((hZ V).1 hV)) (hDx V (t V) (ht V ((hZ V).1 hV)))).1 ((hZ V).1 hV)
  have hθreg : ∀ V ∈ Z, V.1.valuation θ ≤ 1 := fun V hV => (hθ V hV).1
  have hθle : ∀ V ∈ Z, ∀ m ≤ max M 2, V.1.valuation (θ - algebraMap k F (c V) - t V) ≤
      V.1.valuation (t V) ^ m := fun V hV m hm =>
    (hθ V hV).2.trans (pow_le_pow_right_of_le_one' (ht V ((hZ V).1 hV)).1.le hm)
  have hinj : ∀ p : Polynomial k, p.natDegree < n →
      (∀ V ∈ Z, V.1.valuation (Polynomial.aeval θ p) ≤ V.1.valuation x) → p = 0 := by
    intro p hpn hle
    by_contra hp
    have h1 := sum_order_le_natDegree_of_valuation_aeval_le x θ Z t (fun V hV => ht V ((hZ V).1 hV)) c
      (fun V hV W hW => hc V W ((hZ V).1 hV) ((hZ W).1 hW)) (fun V => (Dx V).toNat)
      (fun V hV => by
        rw [hDx V (t V) (ht V ((hZ V).1 hV)), ← zpow_natCast, Int.toNat_of_nonneg (hpos V hV).le])
      (fun V hV => hθle V hV 2 (le_max_right _ _)) p hp hle
    have h2 : ((∑ V ∈ Z, (Dx V).toNat : ℕ) : ℤ) = ∑ V ∈ Z, Dx V := by
      push_cast
      exact Finset.sum_congr rfl fun V hV => Int.toNat_of_nonneg (hpos V hV).le
    have h3 : ((∑ V ∈ Z, (Dx V).toNat : ℕ) : ℤ) ≤ p.natDegree := by exact_mod_cast h1
    omega
  have hdesc := fun a hg => isRatFuncRegularAtZero_coeff_descent (k := k) hx0 Z (fun V hV => (hZ V).1 hV) hθreg n hinj a hg
  have hcoord : ∀ a : ℕ → F, (∀ j, a j ∈ K) →
      (∀ V ∈ Z, V.1.valuation (∑ j ∈ Finset.range n, a j * θ ^ j) ≤ 1) →
      ∀ j < n, IsRatFuncRegularAtZero (k := k) x (a j) := by
    intro a haK hg
    obtain ⟨M', hM'⟩ := exists_common_exponent_isRatFuncRegularAtZero hxt n a haK
    exact hdesc a hg M' hM'
  have hn1 : 0 < n := Module.finrank_pos
  obtain ⟨V0, hV0⟩ : Z.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hnE
    omega
  have hV0x := (hZ V0).1 hV0
  have htt := ht V0 hV0x
  have hvt0 : V0.1.valuation (t V0) ≠ 0 := Voc_unif_ne_zero V0 htt
  have hxinv : x⁻¹ ∈ K := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k x)
  have hli : LinearIndependent K (fun j : Fin n => θ ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j0
    by_contra hne
    have hgF : ((g j0 : K) : F) ≠ 0 := by
      intro h; apply hne; exact Subtype.ext h
    obtain ⟨Dg, hDg⟩ := hdiv _ hgF
    set N' : ℕ := (Dg V0).toNat + 1 with hN'
    let a : ℕ → F := fun j => if h : j < n then x⁻¹ ^ N' * (g ⟨j, h⟩ : F) else 0
    have haK : ∀ j, a j ∈ K := by
      intro j
      by_cases h : j < n
      · simp only [a, dif_pos h]; exact mul_mem (pow_mem hxinv _) (g _).2
      · simp only [a, dif_neg h]; exact zero_mem _
    have hsum : ∑ j ∈ Finset.range n, a j * θ ^ j = x⁻¹ ^ N' * ∑ j : Fin n, g j • θ ^ (j : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => a j * θ ^ j) n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [a, dif_pos j.2, Fin.eta]
      rw [IntermediateField.smul_def]; ring
    have hg0 : ∀ V ∈ Z, V.1.valuation (∑ j ∈ Finset.range n, a j * θ ^ j) ≤ 1 := by
      intro V _; rw [hsum, hg, mul_zero, map_zero]; exact zero_le
    have hL := hcoord a haK hg0 j0 j0.2
    simp only [a, dif_pos j0.2, Fin.eta] at hL
    have hr := regular_of_isRatFuncRegularAtZero hL V0 hV0x
    rw [map_mul, map_pow, map_inv₀, hDx V0 (t V0) htt, hDg V0 (t V0) htt, ← zpow_neg,
      ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hvt0] at hr
    have hlt : -Dx V0 * (N' : ℤ) + Dg V0 < 0 := by
      have h1 := hpos V0 hV0
      have h2 : Dg V0 < N' := by rw [hN']; push_cast; have := Int.self_le_toNat (Dg V0); omega
      nlinarith
    have := zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 hvt0) htt.1 hlt
    rw [zpow_zero] at this
    exact absurd hr (not_le.2 this)
  have hne : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin])
  have hbas : ∀ j, bas j = θ ^ (j : ℕ) := fun j => by
    simp only [bas, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hrep : ∀ g : F, g = ∑ j : Fin n, ((bas.repr g j : K) : F) * θ ^ (j : ℕ) := by
    intro g
    conv_lhs => rw [← bas.sum_repr g]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbas, IntermediateField.smul_def, smul_eq_mul]
  refine ⟨θ, fun V hV => ⟨hθreg V ((hZ V).2 hV), hθle V ((hZ V).2 hV) M (le_max_left _ _)⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    rw [hrep g]
    exact sum_mem fun j _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (pow_mem (IntermediateField.mem_adjoin_simple_self K θ) _)
  · intro g hg
    let a : ℕ → K := fun j => if h : j < n then bas.repr g ⟨j, h⟩ else 0
    have hsum : g = ∑ j ∈ Finset.range n, (a j : F) * θ ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (a j : F) * θ ^ j) n]
      conv_lhs => rw [hrep g]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [a, dif_pos j.2, Fin.eta]
    refine ⟨a, fun j => ?_, hsum⟩
    by_cases hj : j < n
    · exact hcoord (fun j => (a j : F)) (fun j => (a j).2)
        (fun V hV => by rw [← hsum]; exact hg V ((hZ V).1 hV)) j hj
    · simp only [a, dif_neg hj, ZeroMemClass.coe_zero]; exact isRatFuncRegularAtZero_zero x

end V
end PadicSections
