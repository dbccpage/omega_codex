import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.Places
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

namespace PadicSections
namespace V

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem hahnSeries_single_one_zpow (m : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : k)) ^ m = HahnSeries.single m (1 : k) := by
  have hpow : ∀ n : ℕ, (HahnSeries.single (1 : ℤ) (1 : k)) ^ n = HahnSeries.single (n : ℤ) (1 : k) := by
    intro n; rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hpow]
  · rw [zpow_neg, zpow_natCast, hpow]
    apply inv_eq_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel]
    rfl

theorem valuation_le_zpow_iff_coeff_eq_zero {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : IsLaurentExpansionAt V t φ) (f : F) (m : ℤ) :
    V.1.valuation f ≤ V.1.valuation t ^ m ↔ ∀ n : ℤ, n < m → (φ f).coeff n = 0 := by
  have ht0 : t ≠ 0 := ne_zero_of_isUniformizer₂ hφ.1
  have hX : φ (t ^ m) = HahnSeries.single m (1 : k) := by
    rw [map_zpow₀, hφ.2.1, LaurentSeriesX, hahnSeries_single_one_zpow]
  set g := f / t ^ m with hg
  have hfg : f = g * t ^ m := by rw [hg, div_mul_cancel₀ _ (zpow_ne_zero _ ht0)]
  have hcoeff : ∀ n : ℤ, (φ f).coeff (n + m) = (φ g).coeff n := by
    intro n; rw [hfg, map_mul, hX, HahnSeries.coeff_mul_single_add, mul_one]
  have hvt : V.1.valuation (t ^ m) ≠ 0 := by
    rw [map_zpow₀]; exact zpow_ne_zero _ (Voc_unif_ne_zero V hφ.1)
  constructor
  · intro h n hn
    have hv : V.1.valuation g ≤ 1 := by
      apply valuation_le_one_of_mul_le hvt
      rw [← map_mul, ← hfg, map_zpow₀]; exact h
    have := hcoeff (n - m)
    rw [sub_add_cancel] at this
    rw [this]
    exact (hφ.2.2 g).1 hv _ (by omega)
  · intro h
    have hv : V.1.valuation g ≤ 1 := by
      refine (hφ.2.2 g).2 fun n hn => ?_
      rw [← hcoeff n]; exact h _ (by omega)
    rw [hfg, map_mul, map_zpow₀]
    calc V.1.valuation g * V.1.valuation t ^ m ≤ 1 * V.1.valuation t ^ m := by gcongr
      _ = V.1.valuation t ^ m := one_mul _

end V
end PadicSections

namespace PadicSections
namespace V

open B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

omit [IsAlgClosed k] in
theorem laurentSeries_coeff_algebraMap_mul (c : k) (s : LaurentSeries k) (n : ℤ) :
    ((algebraMap k (LaurentSeries k) c) * s).coeff n = c * s.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem finrank_add_single_le_succ (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) (hF : IsFunField k F) (D : HDiv k F)
    (P : HPlace k F) :
    Module.finrank k (LSp (D + Finsupp.single P 1)) ≤ Module.finrank k (LSp D) + 1 := by
  classical
  obtain ⟨⟨g, hg⟩, hunif, -, -, -, -, -⟩ := hB k F hF
  obtain ⟨t, ht⟩ := hunif P
  obtain ⟨φ, hφ⟩ := hE k F hF P t ht
  have : FiniteDimensional k (LSp (D + Finsupp.single P 1)) := (hg.1 _).1
  have : FiniteDimensional k (LSp D) := (hg.1 _).1
  let ψ : LSp (D + Finsupp.single P 1) →ₗ[k] k :=
    { toFun := fun f => (φ f.1).coeff (-(D P) - 1)
      map_add' := by intro a b; simp only [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := by
        intro a f
        simp only [Submodule.coe_smul, Algebra.smul_def, map_mul, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply]
        exact laurentSeries_coeff_algebraMap_mul a _ _ }
  have hker : (LinearMap.ker ψ).map (LSp (D + Finsupp.single P 1)).subtype ≤ LSp D := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : ψ f = 0 := hf
    change (φ f.1).coeff (-(D P) - 1) = 0 at hf'
    rw [Submodule.coe_subtype, CPMove_mem]
    intro V t' ht'
    have h1 := (CPMove_mem _ f.1).1 f.2 V t' ht'
    rw [Finsupp.add_apply, Finsupp.single_apply] at h1
    by_cases hV : P = V
    · subst hV
      rw [if_pos rfl] at h1
      rw [← valuation_uniformizer_unique ht ht'] at h1 ⊢
      rw [valuation_le_zpow_iff_coeff_eq_zero hφ] at h1 ⊢
      intro n hn
      rcases lt_or_eq_of_le (show n ≤ -(D P) - 1 by omega) with h | h
      · exact h1 n (by omega)
      · rw [h]; exact hf'
    · rw [if_neg hV, add_zero] at h1; exact h1
  have hk : Module.finrank k (LinearMap.ker ψ) ≤ Module.finrank k (LSp D) := by
    rw [← Submodule.finrank_map_subtype_eq]; exact Submodule.finrank_mono hker
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : Module.finrank k (LinearMap.range ψ) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self k).le
  omega

theorem divisor_deg_eq_sum₂ (hB : CurveBasicProperties.{0}) (hF : IsFunField k F) (D : HDiv k F) :
    HDiv.deg D = D.sum fun _ c => c := by
  unfold HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [(hB k F hF).2.2.2.2.2.1 V, Nat.cast_one, mul_one]

theorem divisor_eq_of_le_of_deg_eq (hB : CurveBasicProperties.{0}) (hF : IsFunField k F) {D D' : HDiv k F}
    (hle : D' ≤ D) (hd : HDiv.deg D = HDiv.deg D') : D = D' := by
  have h0 : HDiv.deg (D - D') = 0 := by rw [CPMove_deg_sub]; omega
  rw [divisor_deg_eq_sum₂ hB hF, Finsupp.sum] at h0
  have hnn : ∀ V ∈ (D - D').support, 0 ≤ (D - D') V := fun V _ => by
    rw [Finsupp.sub_apply]; have := hle V; omega
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
  have : D - D' = 0 := by
    ext V
    by_cases hV : V ∈ (D - D').support
    · exact hz V hV
    · simpa using hV
  exact sub_eq_zero.1 this

theorem finrank_riemannRochSpace_le_add_deg_sub (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) (hF : IsFunField k F) :
    ∀ (n : ℕ) (D D' : HDiv k F), D' ≤ D → HDiv.deg D - HDiv.deg D' = n →
      (Module.finrank k (LSp D) : ℤ) ≤ Module.finrank k (LSp D') + n := by
  classical
  intro n
  induction n with
  | zero =>
    intro D D' hle hd
    rw [divisor_eq_of_le_of_deg_eq hB hF hle (by push_cast at hd; omega)]
    simp
  | succ n ih =>
    intro D D' hle hd
    have hne : D ≠ D' := by rintro rfl; push_cast at hd; omega
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra h
      push Not at h
      exact hne (le_antisymm h hle)
    set D'' := D' + Finsupp.single P 1 with hD''
    have hle'' : D'' ≤ D := by
      intro V
      rw [hD'', Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · have := hle V; omega
    have hdeg'' : HDiv.deg D'' = HDiv.deg D' + 1 := by
      rw [hD'', CPMove_deg_add, CPMove_deg_single, (hB k F hF).2.2.2.2.2.1 P]; simp
    have h1 := ih D D'' hle'' (by push_cast at hd ⊢; omega)
    have h2 := finrank_add_single_le_succ hB hE hF D' P
    rw [← hD''] at h2
    push_cast
    omega

theorem riemann_finrank_eq_deg_add_one_sub_genus (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) (hF : IsFunField k F) :
    ∃ (g : ℕ) (D0 : HDiv k F), IsGenus k F g ∧ ∀ D : HDiv k F, D0 ≤ D →
      (Module.finrank k (LSp D) : ℤ) = HDiv.deg D + 1 - g := by
  obtain ⟨⟨g, hg⟩, -, -, -, -, -, -⟩ := hB k F hF
  obtain ⟨D0, hD0⟩ := hg.2
  refine ⟨g, D0, hg, fun D hD => le_antisymm ?_ (hg.1 D).2⟩
  have hnn : 0 ≤ HDiv.deg D - HDiv.deg D0 := by
    rw [← CPMove_deg_sub, divisor_deg_eq_sum₂ hB hF, Finsupp.sum]
    exact Finset.sum_nonneg fun V _ => by rw [Finsupp.sub_apply]; have := hD V; omega
  have := finrank_riemannRochSpace_le_add_deg_sub hB hE hF (HDiv.deg D - HDiv.deg D0).toNat D D0 hD (by omega)
  omega

end V
end PadicSections
