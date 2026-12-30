import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace V

open B HahnSeries

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}

theorem laurentResidueMulDeriv_X_eq_coeff₂ (a : LaurentSeries k) : LaurentResidueMulDeriv a LaurentSeriesX = a.coeff (-1) := by
  unfold LaurentResidueMulDeriv LaurentSeriesX
  rw [finsum_eq_single _ 1]
  · simp
  · intro n hn
    simp [hn]

theorem expansion_coeff_eq_zero_of_mem (hE : IsLaurentExpansionAt V t φ) {f : F} (hf : f ∈ V.1) {n : ℤ} (hn : n < 0) :
    (φ f).coeff n = 0 :=
  (hE.2.2 f).1 ((V.1.valuation_le_one_iff f).2 hf) n hn

theorem mem_of_expansion_coeff_eq_zero (hE : IsLaurentExpansionAt V t φ) {f : F}
    (h : ∀ n : ℤ, n < 0 → (φ f).coeff n = 0) : f ∈ V.1 :=
  (V.1.valuation_le_one_iff f).1 ((hE.2.2 f).2 h)

theorem uniformizer_ne_zero_of_expansion (hE : IsLaurentExpansionAt V t φ) : t ≠ 0 := by
  intro h
  have h1 := hE.2.1
  rw [h, map_zero] at h1
  have h2 := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp [LaurentSeriesX] at h2

theorem laurentSeries_single_one_zpow (l : ℤ) :
    (single (1 : ℤ) (1 : k) : LaurentSeries k) ^ l = single l 1 := by
  rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, single_pow]; simp
  · rw [zpow_neg, zpow_natCast, single_pow]
    apply inv_eq_of_mul_eq_one_left
    rw [single_mul_single]; simp

theorem expansion_zpow_eq_single (hE : IsLaurentExpansionAt V t φ) (l : ℤ) : φ (t ^ l) = single l 1 := by
  rw [map_zpow₀, hE.2.1, LaurentSeriesX, laurentSeries_single_one_zpow]

theorem mul_zpow_neg_mem_iff_coeff_eq_zero (hE : IsLaurentExpansionAt V t φ) (y : F) (N : ℤ) :
    y * t ^ (-N) ∈ V.1 ↔ ∀ n : ℤ, n < N → (φ y).coeff n = 0 := by
  have key : ∀ m : ℤ, (φ (y * t ^ (-N))).coeff m = (φ y).coeff (m + N) := by
    intro m
    rw [map_mul, expansion_zpow_eq_single hE]
    have := coeff_mul_single_add (x := φ y) (r := (1:k)) (a := m + N) (b := -N)
    rw [show m + N + -N = m by ring, mul_one] at this
    exact this
  constructor
  · intro h n hn
    have := expansion_coeff_eq_zero_of_mem hE h (n := n - N) (by omega)
    rwa [key, show n - N + N = n by ring] at this
  · intro h
    exact mem_of_expansion_coeff_eq_zero hE fun m hm => by rw [key]; exact h _ (by omega)

variable {r : KaehlerDifferential k F →ₗ[k] k}

theorem residue_smul_differential_uniformizer (hE : IsLaurentExpansionAt V t φ)
    (hr : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h)) (g : F) :
    r (g • O.dd (k := k) t) = (φ g).coeff (-1) := by
  show r (g • KaehlerDifferential.D k F t) = _
  rw [hr, hE.2.1, laurentResidueMulDeriv_X_eq_coeff₂]

theorem residue_differential_of_eq_smul (hE : IsLaurentExpansionAt V t φ)
    (hr : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h))
    {θ u : F} (hu : O.dd (k := k) θ = u • O.dd (k := k) t) (s : F) :
    r (s • O.dd (k := k) θ) = (φ (s * u)).coeff (-1) := by
  rw [hu, smul_smul, residue_smul_differential_uniformizer hE hr]

theorem derivative_mem_of_mem_place (hE : IsLaurentExpansionAt V t φ) {θ u : F} (hθ : θ ∈ V.1)
    (hc : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ θ).coeff (n + 1)) : u ∈ V.1 := by
  refine mem_of_expansion_coeff_eq_zero hE fun n hn => ?_
  rw [hc]
  rcases eq_or_lt_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [h]; simp
  · rw [expansion_coeff_eq_zero_of_mem hE hθ h, mul_zero]

theorem residue_regular_smul_differential (hE : IsLaurentExpansionAt V t φ)
    (hr : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h))
    {θ u : F} (hu : O.dd (k := k) θ = u • O.dd (k := k) t)
    (hc : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ θ).coeff (n + 1))
    (hθ : θ ∈ V.1) {s : F} (hs : s ∈ V.1) : r (s • O.dd (k := k) θ) = 0 := by
  rw [residue_differential_of_eq_smul hE hr hu]
  exact expansion_coeff_eq_zero_of_mem hE (V.1.mul_mem _ _ hs (derivative_mem_of_mem_place hE hθ hc)) (by norm_num)

theorem residue_pow_smul_differential (hE : IsLaurentExpansionAt V t φ)
    (hr : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h))
    {θ u : F} {c : k} {M : ℕ} (hM : 2 ≤ M)
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ M)
    (hu : O.dd (k := k) θ = u • O.dd (k := k) t)
    (hc : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ θ).coeff (n + 1))
    {l : ℕ} (hl1 : 1 ≤ l) (hlM : l + 1 ≤ M) :
    r (((θ - algebraMap k F c) ^ l)⁻¹ • O.dd (k := k) θ) = if l = 1 then 1 else 0 := by
  have ht0 := uniformizer_ne_zero_of_expansion hE
  have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
  set a := (θ - algebraMap k F c - t) * t ^ (-(M : ℤ)) with ha_def
  have ha : a ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, ha_def, map_mul, map_zpow₀, zpow_neg, zpow_natCast]
    calc V.1.valuation (θ - algebraMap k F c - t) * (V.1.valuation t ^ M)⁻¹
        ≤ V.1.valuation t ^ M * (V.1.valuation t ^ M)⁻¹ := mul_le_mul_left hθ _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hvt)
  have hθa : θ - algebraMap k F c - t = t ^ M * a := by
    rw [ha_def, zpow_neg, zpow_natCast]; field_simp
  have hlow : ∀ m : ℤ, m < M → (φ θ).coeff m = (if m = 0 then c else 0) + (if m = 1 then 1 else 0) := by
    intro m hm
    have h1 : (φ (θ - algebraMap k F c - t)).coeff m = 0 :=
      (mul_zpow_neg_mem_iff_coeff_eq_zero hE _ M).1 ha m hm
    have h2 : φ θ = algebraMap k (LaurentSeries k) c + LaurentSeriesX + φ (θ - algebraMap k F c - t) := by
      rw [map_sub, map_sub, AlgHom.commutes, hE.2.1]; ring
    have hC : ((algebraMap k (LaurentSeries k)) c).coeff m = if m = 0 then c else 0 := by
      rw [LaurentSeries.algebraMap_apply, C_apply, coeff_single]
      split_ifs <;> rfl
    rw [h2, coeff_add, coeff_add, h1, add_zero, hC, LaurentSeriesX, coeff_single]
    simp
  set b := (u - 1) * t ^ (-((M - 1 : ℕ) : ℤ)) with hb_def
  have hb : b ∈ V.1 := by
    refine (mul_zpow_neg_mem_iff_coeff_eq_zero hE _ _).2 fun n hn => ?_
    rw [map_sub, map_one, HahnSeries.coeff_sub, hc, hlow (n + 1) (by omega), coeff_one]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = -1
      · subst h1; simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg h0]; simp
  obtain ⟨d, hd⟩ : ∃ d, M - 1 = l + d := ⟨M - 1 - l, by omega⟩
  have htM : t ^ M = t * t ^ (M - 1) := by rw [← pow_succ']; congr 1; omega
  set w := 1 + t ^ (M - 1) * a with hw_def
  have hθw : θ - algebraMap k F c = t * w := by
    have : θ - algebraMap k F c = t + t ^ M * a := by rw [← hθa]; ring
    rw [this, hw_def, htM]; ring
  have hub : u = 1 + t ^ (M - 1) * b := by
    rw [hb_def, zpow_neg, zpow_natCast]
    have : t ^ (M - 1) ≠ 0 := pow_ne_zero _ ht0
    field_simp
    ring
  have hvt1 : V.1.valuation t < 1 := hE.1.1
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).1 hvt1.le
  have hsmall : V.1.valuation (t ^ (M - 1) * a) < 1 := by
    rw [map_mul, map_pow]
    have ha1 : V.1.valuation a ≤ 1 := (V.1.valuation_le_one_iff a).2 ha
    calc V.1.valuation t ^ (M - 1) * V.1.valuation a ≤ V.1.valuation t ^ (M - 1) :=
          mul_le_of_le_one_right' ha1
      _ < 1 := pow_lt_one₀ zero_le hvt1 (by omega)
  have hw1 : V.1.valuation w = 1 := Valuation.map_one_add_of_lt _ hsmall
  have hw0 : w ≠ 0 := by intro h; rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hwinv : w⁻¹ ∈ V.1 := by rw [← V.1.valuation_le_one_iff, map_inv₀, hw1, inv_one]
  have hwV : w ∈ V.1 := by rw [← V.1.valuation_le_one_iff, hw1]
  set S := ∑ j ∈ Finset.range l, w ^ j with hS_def
  have hS : S ∈ V.1 := V.1.sum_mem fun j _ => V.1.pow_mem hwV j
  set ρ := (w ^ l)⁻¹ * (b - a * S) with hρ_def
  have hρ : ρ ∈ V.1 := V.1.mul_mem _ _ (by rw [← inv_pow]; exact V.1.pow_mem hwinv l)
    (V.1.sub_mem hb (V.1.mul_mem _ _ ha hS))
  have hgeom : S * (w - 1) = w ^ l - 1 := geom_sum_mul w l
  have hw_1 : w - 1 = t ^ l * t ^ d * a := by rw [hw_def, ← _root_.pow_add, ← hd]; ring
  have hW : w ^ l = 1 + t ^ l * t ^ d * a * S := by
    rw [hw_1] at hgeom; linear_combination -hgeom
  have key : ((θ - algebraMap k F c) ^ l)⁻¹ * u = (t ^ l)⁻¹ + t ^ d * ρ := by
    rw [hθw, hub, show t ^ (M - 1) = t ^ l * t ^ d by rw [hd, _root_.pow_add], hρ_def, mul_pow]
    have hwl : w ^ l ≠ 0 := pow_ne_zero _ hw0
    have htl : t ^ l ≠ 0 := pow_ne_zero _ ht0
    generalize w ^ l = W at hW hwl ⊢
    subst hW
    field_simp
    ring
  rw [residue_differential_of_eq_smul hE hr hu, key, map_add, coeff_add,
    show (t ^ l)⁻¹ = t ^ (-(l : ℤ)) by rw [zpow_neg, zpow_natCast], expansion_zpow_eq_single hE,
    coeff_single,
    expansion_coeff_eq_zero_of_mem hE (V.1.mul_mem _ _ (V.1.pow_mem htV d) hρ) (by norm_num), add_zero]
  by_cases h : l = 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h]

theorem valuation_sub_const_eq_uniformizer (hE : IsLaurentExpansionAt V t φ) {θ : F} {c : k} {M : ℕ} (hM : 2 ≤ M)
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ M) :
    V.1.valuation (θ - algebraMap k F c) = V.1.valuation t := by
  have ht0 := uniformizer_ne_zero_of_expansion hE
  have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
  have hvt1 : V.1.valuation t < 1 := hE.1.1
  have hlt : V.1.valuation (θ - algebraMap k F c - t) < V.1.valuation t := by
    refine lt_of_le_of_lt hθ ?_
    calc V.1.valuation t ^ M ≤ V.1.valuation t ^ 2 := pow_le_pow_of_le_one zero_le hvt1.le hM
      _ < V.1.valuation t := by
        rw [pow_two]
        exact mul_lt_of_lt_one_right (lt_of_le_of_ne zero_le (Ne.symm hvt)) hvt1
  rw [show θ - algebraMap k F c = t + (θ - algebraMap k F c - t) by ring]
  exact Valuation.map_add_eq_of_lt_left _ hlt

theorem inv_sub_const_mem_of_approx (hE : IsLaurentExpansionAt V t φ) {θ : F} {c e : k} {M : ℕ} (hM : 2 ≤ M)
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ M) (hce : c ≠ e) :
    (θ - algebraMap k F e)⁻¹ ∈ V.1 := by
  have hv := valuation_sub_const_eq_uniformizer hE hM hθ
  have hvt1 : V.1.valuation t < 1 := hE.1.1
  have h1 : V.1.valuation (algebraMap k F (c - e)) = 1 := CPDeg1_vconst V (sub_ne_zero.2 hce)
  have h2 : V.1.valuation (θ - algebraMap k F e) = 1 := by
    rw [show θ - algebraMap k F e = algebraMap k F (c - e) + (θ - algebraMap k F c) by
      rw [map_sub]; ring]
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hv, h1]; exact hvt1), h1]
  rw [← V.1.valuation_le_one_iff, map_inv₀, h2, inv_one]

theorem mem_place_of_approx_const_add_uniformizer (hE : IsLaurentExpansionAt V t φ) {θ : F} {c : k} {M : ℕ} (hM : 2 ≤ M)
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ M) : θ ∈ V.1 := by
  have hv := valuation_sub_const_eq_uniformizer hE hM hθ
  have h1 : θ - algebraMap k F c ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, hv]; exact hE.1.1.le
  simpa using V.1.add_mem _ _ h1 (V.2.1 c)

end

end V
end PadicSections
