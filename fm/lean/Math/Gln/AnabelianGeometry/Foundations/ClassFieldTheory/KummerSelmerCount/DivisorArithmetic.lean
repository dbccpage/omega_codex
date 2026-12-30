import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.Defs

noncomputable section

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isDivOf_mul₉ {f g : K} {D E : B.HDiv ka K} (hf : B.IsDivOf ka K f D)
    (hg : B.IsDivOf ka K g E) : B.IsDivOf ka K (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₁₀ {f : K} {D : B.HDiv ka K} (hf : B.IsDivOf ka K f D) :
    B.IsDivOf ka K f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_one_zero₂ : B.IsDivOf ka K (1 : K) 0 := fun V t _ => by simp

theorem isDivOf_pow₈ {f : K} {D : B.HDiv ka K} (hf : B.IsDivOf ka K f D) (n : ℕ) :
    B.IsDivOf ka K (f ^ n) (n • D) := by
  induction n with
  | zero => simpa using (isDivOf_one_zero₂ (ka := ka) (K := K))
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul₉ ih hf

theorem isDivOf_zpow₄ {f : K} {D : B.HDiv ka K} (hf : B.IsDivOf ka K f D) (m : ℤ) :
    B.IsDivOf ka K (f ^ m) (m • D) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using isDivOf_pow₈ hf k
  · rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]
    exact isDivOf_inv₁₀ (isDivOf_pow₈ hf k)

theorem valuation_algebraMap_const_eq_one₁₁ (V : B.HPlace ka K) {c : ka} (hc : c ≠ 0) :
    V.1.valuation (algebraMap ka K c) = 1 := by
  have h1 : V.1.valuation (algebraMap ka K c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap ka K c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap ka K c) * V.1.valuation (algebraMap ka K c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = V.1.valuation (algebraMap ka K c) * V.1.valuation (algebraMap ka K c⁻¹) := h3.symm
    _ ≤ V.1.valuation (algebraMap ka K c) * 1 := by gcongr
    _ = _ := mul_one _

theorem isDivOf_algebraMap_zero₅ {c : ka} (hc : c ≠ 0) : B.IsDivOf ka K (algebraMap ka K c) 0 :=
  fun V t _ => by rw [valuation_algebraMap_const_eq_one₁₁ V hc, Finsupp.zero_apply, zpow_zero]

theorem isDivOf_unique₇ (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {f : K}
    {D E : B.HDiv ka K} (hD : B.IsDivOf ka K f D) (hE : B.IsDivOf ka K f E) : D = E := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h := (hD V t ht).symm.trans (hE V t ht)
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact (zpow_right_strictAnti₀ h0 ht.1).injective h

theorem finsupp_eq_smul_of_forall_dvd {α : Type} (D : α →₀ ℤ) (n : ℤ) (h : ∀ v, n ∣ D v) :
    D = n • D.mapRange (fun z => z / n) (Int.zero_ediv n) := by
  ext v
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (h v)).symm

theorem exists_algebraMap_eq_of_isDivOf_zero₂ (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {f : K} (hf : B.IsDivOf ka K f 0) :
    ∃ c : ka, algebraMap ka K c = f := by
  have hin : ∀ g : K, B.IsDivOf ka K g 0 → g ∈ B.LSp (0 : B.HDiv ka K) := fun g hg =>
    Submodule.subset_span (fun V t ht => by rw [hg V t ht]; simp)
  have h1 : (⟨1, hin 1 isDivOf_one_zero₂⟩ : B.LSp (0 : B.HDiv ka K)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hB.2.2.2.1 ⟨f, hin f hf⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Algebra.smul_def] using this

end G
end PadicSections
