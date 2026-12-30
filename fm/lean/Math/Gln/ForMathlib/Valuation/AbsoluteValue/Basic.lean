import Gln.ForMathlib.Valuation.Congruence
later_mathlib

open UniformSpace in
instance instIsUltrametricDistCompletion {A : Type*} [PseudoMetricSpace A] [IsUltrametricDist A] :
    IsUltrametricDist (Completion A) where
  dist_triangle_max x y z := by
    induction x, y, z using Completion.induction_on₃ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x y z => simpa only [Completion.dist_eq] using dist_triangle_max x y z

namespace AbsoluteValue

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

theorem apply_eq_one_of_pow_eq_one {ζ : K} {n : ℕ} (ne_zero : n ≠ 0) (root : ζ ^ n = 1) :
    v ζ = 1 :=
  (pow_eq_one_iff_of_nonneg (v.nonneg ζ) ne_zero).1 (by rw [← map_pow, root, map_one])

def toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) : Valuation R NNReal where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq v.map_zero
  map_one' := NNReal.eq v.map_one
  map_mul' a b := NNReal.eq (v.map_mul a b)
  map_add_le_max' := hv

@[simp] theorem coe_toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) (a : R) : (v.toValuation hv a : ℝ) = v a := rfl

theorem _root_.Valuation.exists_absoluteValue_eq (V : Valuation K NNReal) :
    ∃ w : AbsoluteValue K ℝ, IsNonarchimedean w ∧ ∀ a, w a = V a :=
  have ultrametric : IsNonarchimedean fun a ↦ (V a : ℝ) := V.map_add
  ⟨{ toFun a := V a
     map_mul' a b := by simp
     nonneg' a := (V a).coe_nonneg
     eq_zero' a := by simp
     add_le' a b := ultrametric.add_le fun a ↦ (V a).coe_nonneg }, ultrametric, fun _ ↦ rfl⟩

theorem _root_.Valuation.exists_isEquiv_real {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] (V : Valuation K Γ) : ∃ W : Valuation K NNReal, W.IsEquiv V := by
  let := ValuativeRel.ofValuation V
  have := Valuation.Compatible.ofValuation V
  obtain ⟨⟨f, mono⟩⟩ := ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean V
  exact ⟨(ValuativeRel.valuation K).map f mono.monotone,
    (Valuation.isEquiv_map_self_of_strictMono _ mono).trans (ValuativeRel.isEquiv _ V)⟩

noncomputable def _root_.Valuation.rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    Valuation K NNReal :=
  V.map { NNReal.rpowMonoidHom c with
    map_zero' := NNReal.zero_rpow hc.ne' }
    (NNReal.monotone_rpow_of_nonneg hc.le)

theorem _root_.Valuation.IsEquiv.exists_eq_rpow {V W : Valuation K NNReal} (equiv : W.IsEquiv V) :
    ∃ c > (0 : ℝ), ∀ a, V a = W a ^ c := by
  obtain ⟨v, -, v_eq⟩ := V.exists_absoluteValue_eq
  obtain ⟨w, -, w_eq⟩ := W.exists_absoluteValue_eq
  have equiv' : w.IsEquiv v := fun a b ↦ by simpa [v_eq, w_eq] using equiv a b
  obtain ⟨c, hc, power : (w · ^ c) = v⟩ := isEquiv_iff_exists_rpow_eq.1 equiv'
  exact ⟨c, hc, fun a ↦ NNReal.eq (by simp [← v_eq, ← w_eq, ← power])⟩

noncomputable def valuationSubring : ValuationSubring K := (v.toValuation hv).valuationSubring

variable {v hv}

@[simp] theorem mem_valuationSubring {a : K} : a ∈ v.valuationSubring hv ↔ v a ≤ 1 := .rfl

theorem valuation_le_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a ≤ (v.valuationSubring hv).valuation b ↔ v a ≤ v b :=
  ((v.toValuation hv).isEquiv_valuation_valuationSubring a b).symm

theorem valuation_lt_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a < (v.valuationSubring hv).valuation b ↔ v a < v b :=
  lt_iff_lt_of_le_iff_le valuation_le_valuation_iff

theorem valuation_eq_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a = (v.valuationSubring hv).valuation b ↔ v a = v b := by
  simp only [le_antisymm_iff, valuation_le_valuation_iff]

theorem valuation_lt_one_iff {a : K} : (v.valuationSubring hv).valuation a < 1 ↔ v a < 1 := by
  simpa using valuation_lt_valuation_iff (hv := hv) (a := a) (b := 1)

theorem valuation_eq_one_iff {a : K} : (v.valuationSubring hv).valuation a = 1 ↔ v a = 1 := by
  simpa using valuation_eq_valuation_iff (hv := hv) (a := a) (b := 1)

theorem _root_.IsNonarchimedean.abs_natCast_le_of_dvd (hv : IsNonarchimedean v) {m n : ℕ}
    (dvd : m ∣ n) : v n ≤ v m :=
  (v.toValuation hv).map_natCast_le_of_dvd dvd

theorem _root_.IsNonarchimedean.abs_add_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a + b) < B :=
  (hv a b).trans_lt (max_lt ha hb)

theorem _root_.IsNonarchimedean.abs_add_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a + b) ≤ B :=
  (hv a b).trans (max_le ha hb)

theorem _root_.IsNonarchimedean.abs_sub_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_le ha (by rwa [v.map_neg])

theorem _root_.IsNonarchimedean.abs_sub_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a - b) < B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_lt ha (by rwa [v.map_neg])

theorem _root_.IsNonarchimedean.abs_sum_lt_of_forall_lt (hv : IsNonarchimedean v) {ι : Type*}
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 < B) (hf : ∀ i ∈ s, v (f i) < B) :
    v (∑ i ∈ s, f i) < B :=
  Finset.sum_induction f (v · < B) (fun _ _ ↦ hv.abs_add_lt) (by simpa) hf

theorem _root_.IsNonarchimedean.abs_sum_le_of_forall_le (hv : IsNonarchimedean v) {ι : Type*}
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun _ _ ↦ hv.abs_add_le) (by simpa) hf

theorem _root_.IsNonarchimedean.absoluteValue_comp {F : Type*} [Field F] (hv : IsNonarchimedean v)
    (f : F →+* K) : IsNonarchimedean (v.comp f.injective) :=
  fun a b ↦ (congrArg v (map_add f a b)).trans_le (hv (f a) (f b))

end AbsoluteValue
