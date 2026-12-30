import Gln.ForMathlib.Valuation.AbsoluteValue.Basic
import Gln.ForMathlib.Valuation.Place.Conjugate
import Gln.ForMathlib.Valuation.Gauss.Family
later_mathlib

open IsLocalRing
open scoped NNReal

namespace FunctionField

variable {L K : Type*} [Field L] [Field K] [Algebra L K]

instance instMulArchimedeanValueGroupOfKrullDimLEOfNatNatSubtypeMemValuationSubring {O : ValuationSubring K} [Ring.KrullDimLE 1 O] : MulArchimedean O.ValueGroup := by
  refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
  let A := (Algebra.adjoin O {y}).toSubring
  have le : O.toSubring ≤ A := fun a ha ↦ Subalgebra.algebraMap_mem _ (⟨a, ha⟩ : O)
  have top : O.ofLE A le = ⊤ := O.eq_of_le_of_ne_self le fun eq ↦
    large.not_ge (O.valuation_le_one ⟨y, eq.ge (Algebra.self_mem_adjoin_singleton O y)⟩)
  obtain ⟨P, rfl⟩ : ∃ P : Polynomial O, P.aeval y = x :=
    (Algebra.adjoin_singleton_eq_range_aeval O y).le (top.ge trivial)
  refine ⟨P.natDegree, ?_⟩
  simpa [large.le, Polynomial.eval_map_algebraMap] using O.valuation.map_eval_le_pow
    (p := P.map (algebraMap O K)) (by simp [O.valuation_le_one]) P.natDegree_map_le y

theorem exists_valuation_comap_eq_and_le_one_iff_mem (u : Valuation L ℝ≥0) (O : ValuationSubring K)
    (powers : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ c : L, O.valuation x ^ n = O.valuation (algebraMap L K c))
    (hO : ∀ c, algebraMap L K c ∈ O ↔ u c ≤ 1) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ ∀ x, v x ≤ 1 ↔ x ∈ O := by
  let u' := O.valuation.comap (algebraMap L K)
  have equiv : u'.IsEquiv u :=
    Valuation.isEquiv_iff_val_le_one.2 (by simp [u', O.valuation_le_one_iff, hO])
  have arch (x y) (large : 1 < O.valuation y) : ∃ e : ℕ, O.valuation x ≤ O.valuation y ^ e := by
    obtain ⟨m, hm, c, hc : O.valuation x ^ m = u' c⟩ := powers x
    obtain ⟨n, hn, d, hd : O.valuation y ^ n = u' d⟩ := powers y
    have one_lt : 1 < u d := equiv.one_lt_iff_one_lt.1 (hd ▸ one_lt_pow₀ large hn.ne')
    obtain ⟨e, le : u c ≤ u d ^ e⟩ := MulArchimedean.arch _ one_lt
    refine ⟨n * e, (pow_le_pow_iff_left₀ zero_le zero_le hm.ne').1 ?_⟩
    calc O.valuation x ^ m ≤ u' (d ^ e) := hc ▸ (equiv ..).2 (by simpa)
      _ = O.valuation y ^ (n * e) := by rw [map_pow, pow_mul, hd]
      _ ≤ (O.valuation y ^ (n * e)) ^ m := le_self_pow (one_le_pow₀ large.le) hm.ne'
  have : MulArchimedean O.ValueGroup := ⟨O.valuation_surjective.forall₂.2 arch⟩
  obtain ⟨w, hw : w.IsEquiv O.valuation⟩ := O.valuation.exists_isEquiv_real
  obtain ⟨c, hc, power : ∀ a, u a = w (algebraMap L K a) ^ c⟩ :=
    ((hw.comap _).trans equiv).exists_eq_rpow
  refine ⟨w.rpow hc, Valuation.ext (power · |>.symm), fun x ↦ ?_⟩
  calc w x ^ c ≤ 1 ↔ w x ≤ 1 := by simpa using! NNReal.rpow_le_rpow_iff (y := 1) hc
    _ ↔ x ∈ O := hw.le_one_iff_le_one.trans (O.valuation_le_one_iff x)

theorem _root_.Valuation.IsGaussFamily.exists_pow_eq {ι Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {T : ι → K} (h : v.IsGaussFamily L T) {z : K}
    (hz : IsAlgebraic (IntermediateField.adjoin L (Set.range T)) z) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, v z ^ n = v (algebraMap L K c) := by
  obtain ⟨n, a, pos, -, ha⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hz
  obtain ⟨c, hc⟩ := h.exists_valuation_eq_valuation_algebraMap a.2
  exact ⟨n, pos, c, ha.trans hc⟩

theorem _root_.IsTranscendenceBasis.exists_isGaussFamily {ι : Type*} {T : ι → K}
    (hT : IsTranscendenceBasis L T) (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.IsGaussFamily L T := by
  obtain ⟨O, above, gauss⟩ := u.valuationSubring.exists_isGaussFamily hT.1
  obtain ⟨v, extension, ring⟩ := exists_valuation_comap_eq_and_le_one_iff_mem u O
    (gauss.exists_pow_eq <| hT.isAlgebraic_field.isAlgebraic ·) (SetLike.ext_iff.1 above)
  exact ⟨v, extension, gauss.of_isEquiv <|
    Valuation.isEquiv_iff_val_le_one.2 (by simp [ring, O.valuation_le_one_iff])⟩

variable (K) in
theorem exists_valuation_comap_eq (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u :=
  let ⟨_, basis⟩ := exists_isTranscendenceBasis L K
  (basis.exists_isGaussFamily u).imp fun _ ↦ And.left

theorem exists_isAlgClosed_isGaussFamily {L : Type} [Field L] (u : Valuation L ℝ≥0) (ι : Type) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω) (W : Valuation Ω ℝ≥0)
      (X : ι → Ω), W.comap
      (algebraMap L Ω) = u ∧ W.IsGaussFamily L X ∧ IsTranscendenceBasis L X := by
  let N := FractionRing (MvPolynomial ι L)
  have : Algebra.IsAlgebraic (MvPolynomial ι L) N :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have basis := ((IsTranscendenceBasis.mvPolynomial ι L).algebraMap_comp (A := N)).algebraMap_comp
    (A := AlgebraicClosure N)
  obtain ⟨W, comap_eq, gauss⟩ := basis.exists_isGaussFamily u
  exact ⟨_, _, inferInstance, _, W, _, comap_eq, gauss, basis⟩

theorem _root_.Valuation.IsGaussFamily.exists_map_eq_map_algebraMap_of_isAlgebraic [IsAlgClosed L]
    {ι Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {T : ι → K} (h : v.IsGaussFamily L T)
    {z : K} (hz : IsAlgebraic (IntermediateField.adjoin L (Set.range T)) z) :
    ∃ c : L, v z = v (algebraMap L K c) := by
  obtain ⟨n, pos, c, hc⟩ := h.exists_pow_eq hz
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c pos
  exact ⟨b, (pow_left_inj₀ zero_le zero_le pos.ne').1 (by simpa using hc)⟩

end FunctionField
