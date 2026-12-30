import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem isDivOf_mul₃ {f g : F} {D D' : HDiv K F} (hf : IsDivOf K F f D)
    (hg : IsDivOf K F g D') : IsDivOf K F (f * g) (D + D') := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₃ {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) :
    IsDivOf K F f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow₃ {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) (n : ℕ) :
    IsDivOf K F (f ^ n) (n • D) := fun V t ht => by
  rw [map_pow, hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul,
    mul_comm]

theorem place_valuation_algebraMap_eq_one₅ {c : K} (hc : c ≠ 0) (V : HPlace K F) :
    V.1.valuation (algebraMap K F c) = 1 := by
  have ha : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have hb : V.1.valuation (algebraMap K F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have hm : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm ha ?_
  by_contra hlt
  push Not at hlt
  have : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) < 1 :=
    lt_of_le_of_lt ((mul_le_mul' le_rfl hb).trans (mul_one _).le) hlt
  rw [hm] at this
  exact lt_irrefl _ this

theorem isDivOf_algebraMap {c : K} (hc : c ≠ 0) : IsDivOf K F (algebraMap K F c) 0 := fun V t _ => by
  rw [place_valuation_algebraMap_eq_one₅ hc V, Finsupp.zero_apply, zpow_zero]

theorem exists_eq_algebraMap_of_isDivOf_zero (hB1 : Module.finrank K (LSp (0 : HDiv K F)) = 1) {q : F}
    (hq : IsDivOf K F q 0) : ∃ c : K, q = algebraMap K F c := by
  have hqL : q ∈ LSp (0 : HDiv K F) := Submodule.subset_span (fun V t ht => by
    rw [hq V t ht]; simp)
  have h1L : (1 : F) ∈ LSp (0 : HDiv K F) := Submodule.subset_span (fun V t ht => by simp)
  have hne : (⟨1, h1L⟩ : LSp (0 : HDiv K F)) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    exact one_ne_zero this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hB1 ⟨q, hqL⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

theorem divisor_deg_mapDomain {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    (h1 : ∀ V : HPlace K F, V.deg = 1) (h1' : ∀ W : HPlace K' F', W.deg = 1)
    (σ : HPlace K' F' → HPlace K F) (B : HDiv K' F') :
    HDiv.deg (Finsupp.mapDomain σ B) = HDiv.deg B := by
  unfold HDiv.deg
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp [h1, h1']

end

end G
end PadicSections
