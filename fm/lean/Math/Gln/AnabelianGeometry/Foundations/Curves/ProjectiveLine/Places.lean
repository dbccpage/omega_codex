import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncValuations

open Polynomial IsDedekindDomain Valuation WithZero

variable {k : Type} [Field k]

def wv : Option (HeightOneSpectrum k[X]) → Valuation (RatFunc k) ℤᵐ⁰
  | none => RatFunc.inftyValuation k
  | some u => u.valuation (RatFunc k)

theorem rod {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (RatFunc k) Γ)
    [v.IsNontrivial] [v.IsTrivialOn k] (hle : v RatFunc.X ≤ 1) : v.IsRankOneDiscrete := by
  have h0 : v (RatFunc.uniformizingPolynomial hle : RatFunc k) ≠ 0 := by
    simpa using RatFunc.uniformizingPolynomial_ne_zero hle
  refine ⟨⟨h0.isUnit.unit, ?_, ?_⟩⟩
  · ext γ
    simp only [MonoidWithZeroHom.mem_valueGroup_iff_of_comm, ne_eq,
      map_eq_zero, Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨a, ha, b, hab⟩ ↦ ?_⟩
    · use 1, one_ne_zero, (RatFunc.uniformizingPolynomial hle : RatFunc k) ^ m
      simp only [← Units.val_inj, Units.val_zpow_eq_zpow_val] at hm
      simp [← hm]
    · obtain ⟨ka, hka⟩ := RatFunc.exists_zpow_uniformizingPolynomial hle ha
      obtain ⟨kb, hkb⟩ := RatFunc.exists_zpow_uniformizingPolynomial hle (f := b) (by aesop)
      rw [MonoidWithZeroHom.coe_ofClass, hka, hkb] at hab
      use kb - ka
      have : v (RatFunc.uniformizingPolynomial hle : RatFunc k) ^ ka ≠ 0 := zpow_ne_zero _ h0
      rw [← Units.val_inj, Units.val_zpow_eq_zpow_val, IsUnit.unit_spec, zpow_sub₀ h0, ← hab]
      field_simp
  · rw [← Units.val_lt_val, h0.isUnit.unit_spec, Units.val_one]
    exact RatFunc.valuation_uniformizingPolynomial_lt_one hle

theorem sub_eq {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (V : ValuationSubring (RatFunc k))
    (w : Valuation (RatFunc k) Γ) (h : V.valuation.IsEquiv w) : V = w.valuationSubring := by
  ext x
  rw [mem_valuationSubring_iff, ← ValuationSubring.valuation_le_one_iff, h.le_one_iff_le_one]

theorem wv_algebraMap_const_eq_one (o : Option (HeightOneSpectrum k[X])) (c : k) (hc : c ≠ 0) :
    wv o (algebraMap k (RatFunc k) c) = 1 := by
  cases o with
  | none =>
    show RatFunc.inftyValuation k _ = 1
    exact IsTrivialOn.eq_one c hc
  | some u =>
    have e : algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_apply]
      simp
    show u.valuation (RatFunc k) _ = 1
    rw [e]
    refine le_antisymm (HeightOneSpectrum.valuation_le_one _ _) (not_lt.1 fun h => ?_)
    have hm := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := RatFunc k) u _).1 h
    exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (Polynomial.isUnit_C.2 hc.isUnit))

theorem exists_one_lt_wv (o : Option (HeightOneSpectrum k[X])) : ∃ x : RatFunc k, 1 < wv o x := by
  cases o with
  | none => exact ⟨RatFunc.X, by show 1 < RatFunc.inftyValuation k _; simp [← exp_zero]⟩
  | some u =>
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u.ne_bot
    refine ⟨(algebraMap k[X] (RatFunc k) r)⁻¹, ?_⟩
    show 1 < u.valuation (RatFunc k) _
    have h1 := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := RatFunc k) u r).2 hr
    have h0 : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) r) ≠ 0 := by
      simp [hr0]
    rw [map_inv₀]
    exact one_lt_inv₀ (zero_lt_iff.2 h0) |>.2 h1

def pl (o : Option (HeightOneSpectrum k[X])) : B.HPlace k (RatFunc k) :=
  ⟨(wv o).valuationSubring, fun c => by
    rw [mem_valuationSubring_iff]
    by_cases hc : c = 0
    · simp [hc]
    · rw [wv_algebraMap_const_eq_one o c hc], fun h => by
    obtain ⟨x, hx⟩ := exists_one_lt_wv o
    have : x ∈ (wv o).valuationSubring := h ▸ trivial
    rw [mem_valuationSubring_iff] at this
    exact absurd hx (not_lt.2 this)⟩

theorem pl_valuation_isEquiv_wv (o : Option (HeightOneSpectrum k[X])) : (pl o).1.valuation.IsEquiv (wv o) :=
  (Valuation.isEquiv_valuation_valuationSubring (wv o)).symm

theorem pl_surjective₃ (V : B.HPlace k (RatFunc k)) : ∃ o, V = pl o := by
  set v := V.1.valuation with hv
  have : v.IsTrivialOn k := ⟨fun c hc => by
    have h1 : v (algebraMap k _ c) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 c)
    have h2 : v (algebraMap k _ c⁻¹) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 _)
    rw [map_inv₀, map_inv₀] at h2
    have h0 : v (algebraMap k _ c) ≠ 0 := by simp [hc]
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)⟩
  have : v.IsNontrivial := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ V.1 := by
      by_contra hh
      push Not at hh
      exact V.2.2 (eq_top_iff.2 fun x _ => hh x)
    have h : ¬ v x ≤ 1 := fun h => hx ((ValuationSubring.valuation_le_one_iff _ _).1 h)
    refine ⟨x, fun h0 => h (by rw [h0]; exact zero_le), fun h1 => h h1.le⟩
  rcases lt_or_ge 1 (v RatFunc.X) with hlt | hge
  · exact ⟨none, Subtype.ext (sub_eq _ _ (RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hlt))⟩
  · have := rod v hge
    obtain ⟨u, hu⟩ := RatFunc.valuation_isEquiv_adic_of_valuation_X_le_one hge
    exact ⟨some u, Subtype.ext (sub_eq _ _ hu)⟩

theorem projectiveLinePlace_inj {o o' : Option (HeightOneSpectrum k[X])} (h : pl o = pl o') : o = o' := by
  have h1 : (wv o).valuationSubring = (wv o').valuationSubring := congrArg Subtype.val h
  have he := (Valuation.isEquiv_iff_valuationSubring _ _).2 h1
  cases o with
  | none => cases o' with
    | none => rfl
    | some u => exact absurd he.symm (RatFunc.adicValuation_not_isEquiv_infty_valuation u)
  | some u => cases o' with
    | none => exact absurd he (RatFunc.adicValuation_not_isEquiv_infty_valuation u)
    | some u' => exact congrArg some (HeightOneSpectrum.eq_of_valuation_isEquiv_valuation he)

def plE : Option (HeightOneSpectrum k[X]) ≃ B.HPlace k (RatFunc k) :=
  Equiv.ofBijective pl ⟨fun _ _ h => projectiveLinePlace_inj h, fun V => (pl_surjective₃ V).imp fun _ h => h.symm⟩

theorem plE_apply (o : Option (HeightOneSpectrum k[X])) : plE o = pl o := rfl

theorem wv_ne_zero_of_ne_zero (o : Option (HeightOneSpectrum k[X])) {f : RatFunc k} (hf : f ≠ 0) :
    wv o f ≠ 0 := by
  simpa using hf

theorem e1_lt : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 := by
  rw [← exp_zero, exp_lt_exp]; norm_num

theorem exists_wv_eq_exp_neg_one (o : Option (HeightOneSpectrum k[X])) : ∃ t, wv o t = exp (-1) := by
  cases o with
  | none => exact ⟨1 / RatFunc.X, RatFunc.inftyValuation.X_inv k⟩
  | some u => exact HeightOneSpectrum.valuation_exists_uniformizer (RatFunc k) u

theorem isUnif_iff (o : Option (HeightOneSpectrum k[X])) (t : RatFunc k) :
    B.IsUnif (pl o) t ↔ wv o t = exp (-1) := by
  have e := pl_valuation_isEquiv_wv o
  unfold B.IsUnif
  simp only [e.lt_one_iff_lt_one, e.le_iff_le]
  obtain ⟨π, hπ⟩ := exists_wv_eq_exp_neg_one o
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 π (by rw [hπ]; exact e1_lt)
    rw [hπ] at h3
    have ht0 : wv o t ≠ 0 := fun h => by
      rw [h] at h3; exact exp_ne_zero (le_zero_iff.1 h3)
    rw [← exp_log ht0] at h1 h3 ⊢
    rw [← exp_zero, exp_lt_exp] at h1
    rw [exp_le_exp] at h3
    congr 1; omega
  · intro h
    refine ⟨by rw [h]; exact e1_lt, fun a ha => ?_⟩
    by_cases a0 : a = 0
    · simp [a0]
    rw [h]
    have ha0 := wv_ne_zero_of_ne_zero o a0
    rw [← exp_log ha0] at ha ⊢
    rw [← exp_zero, exp_lt_exp] at ha
    rw [exp_le_exp]; omega

theorem le_zpow_iff (o : Option (HeightOneSpectrum k[X])) {t : RatFunc k}
    (ht : wv o t = exp (-1)) (f : RatFunc k) (d : ℤ) :
    (pl o).1.valuation f ≤ (pl o).1.valuation t ^ (-d) ↔ wv o f ≤ exp d := by
  rw [← map_zpow₀, (pl_valuation_isEquiv_wv o).le_iff_le, map_zpow₀, ht, ← exp_zsmul]
  simp

theorem inL_iff (D : B.HDiv k (RatFunc k)) (f : RatFunc k) :
    B.InL D f ↔ ∀ o, wv o f ≤ exp (D (pl o)) := by
  constructor
  · intro h o
    obtain ⟨t, ht⟩ := exists_wv_eq_exp_neg_one o
    exact (le_zpow_iff o ht f _).1 (h (pl o) t ((isUnif_iff o t).2 ht))
  · intro h V t ht
    obtain ⟨o, rfl⟩ := pl_surjective₃ V
    exact (le_zpow_iff o ((isUnif_iff o t).1 ht) f _).2 (h o)

end RatFuncValuations
end G
end PadicSections
