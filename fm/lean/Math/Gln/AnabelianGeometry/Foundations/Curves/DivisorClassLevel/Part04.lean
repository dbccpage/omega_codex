import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.UniformizerValuation
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem functionDivisor_div_pow {κ F : Type} [Field κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (x : B.HPlace κ F) {Q P : F} (hQ : Q ≠ 0) (hP : P ≠ 0) (n : ℕ) :
    dvF κ ((Q * P⁻¹) ^ n) x = n * (dvF κ Q x - dvF κ P x) := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF x
  have h1 := valuation_unif_pos_and_lt_one x ht
  have hg0 : (Q * P⁻¹) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero hQ (inv_ne_zero hP))
  apply zpow_right_injective₀ h1.1 (ne_of_lt h1.2)
  simp only
  rw [← valuation_eq_uniformizer_zpow_functionDivisor hF x hg0 ht, map_pow, map_mul, map_inv₀, valuation_eq_uniformizer_zpow_functionDivisor hF x hQ ht, valuation_eq_uniformizer_zpow_functionDivisor hF x hP ht,
    ← zpow_neg, ← zpow_add₀ (ne_of_gt h1.1), ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem principalDivisor_one_apply {κ F : Type} [Field κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (x : B.HPlace κ F) : dvF κ (1 : F) x = 0 :=
  functionDivisor_apply_eq_of_isDivOf hF one_ne_zero (D := 0) (fun V t _ => by simp) x

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem divisorClassLevel_of_reduction (hJ : ReductionLevelClassProperty) (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (hclos : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    (hnc : ∃ f : L, algebraMap L F f ∉ Set.range (algebraMap κ F))
    (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
    (rp : B.HPlace κ F → B.HPlace k L) (up : B.HPlace k L → B.HPlace κ F) (m n : ℕ)
    (v : Fin m → B.HPlace κ F) (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (hn : (n : k) ≠ 0)
    (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1)
    (hdv : ∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f))
    (hinj : Function.Injective (fun i : Fin m => rp (v i)))
    (hfr : Module.finrank k (B.LSp (∑ i : Fin m, Finsupp.single (rp (v i)) (1 : ℤ) : B.HDiv k L)) = 1)
    (hprin : n • ((∑ i : Fin m, Finsupp.single (v i) (1 : ℤ) : B.HDiv κ F) -
      ∑ i : Fin m, Finsupp.single (up (rp (v i))) (1 : ℤ)) ∈ B.Prin κ F) :
    ∀ i : Fin m, v i = up (rp (v i)) := by
  choose π hπ using fun i => exists_isUnif_of_isFunField₃ hL (rp (v i))
  have hπy : ∀ i, π i ∈ (rp (v i)).1 := fun i =>
    ((rp (v i)).1.valuation_le_one_iff _).1 (hπ i).1.le
  have hπx : ∀ i x, rp x = rp (v i) → algebraMap L F (π i) ∈ x.1 := fun i x hx =>
    (hR.2.2.2.2.1 x (π i) (hx ▸ hπy i)).1
  obtain ⟨a, hadef⟩ : ∃ a : Fin m → κ, a = fun i => vl (v i) (algebraMap L F (π i)) := ⟨_, rfl⟩
  have hav : ∀ i, (v i).1.valuation (algebraMap L F (π i) - algebraMap κ F (a i)) < 1 := by
    intro i; rw [hadef]; exact valuation_sub_vl_lt_one hF (v i) _ (hπx i (v i) rfl)
  have haw : ∀ i, w.valuation (a i) < 1 := by
    intro i
    obtain ⟨hπu, hrdπ⟩ := hR.2.2.1 (π i)
    have h7 := (hR.2.2.2.2.2.2 ⟨_, hπu⟩ (rp (v i)) (fun x hx => hπx i x hx)).2 (v i) rfl
    rw [hrdπ, vl_eq_of_isFunField_of_valuation_lt_one hL _ (π i) 0 (by rw [map_zero, sub_zero]; exact (hπ i).1), map_zero,
      sub_zero] at h7
    rw [hadef]; exact h7
  have hzero : ∀ i, a i = 0 → v i = up (rp (v i)) := by
    intro i hai
    have h1 := constantReduction_divisor_places hL hF hR (rp (v i)) (hπ i) (haw i) (v i) rfl (hav i) (v i) rfl
    have h2 := constantReduction_divisor_uniformizer hL hR hup hdv (rp (v i)) (hπ i) (v i) rfl
    rw [hai, map_zero, sub_zero, h2] at h1
    by_contra hne
    simp [hne] at h1
  by_contra hall
  push Not at hall
  obtain ⟨i₁, hi₁⟩ := hall
  have ha1 : a i₁ ≠ 0 := fun h => hi₁ (hzero i₁ h)
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => w.valuation (a i))
    ⟨i₁, Finset.mem_univ _⟩
  obtain ⟨ϖ, hϖdef⟩ : ∃ ϖ, a i₀ = ϖ := ⟨_, rfl⟩
  rw [hϖdef] at hmax
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    have := hmax i₁ (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ha1 this
  have hϖ : w.valuation ϖ < 1 := hϖdef ▸ haw i₀
  have hwϖ : w.valuation ϖ ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hϖ0
  have hcw : ∀ i, a i * ϖ⁻¹ ∈ w := fun i => (w.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ (zero_lt_iff.2 hwϖ)]
    exact hmax i (Finset.mem_univ _))
  have hau : ∀ i, algebraMap κ F (a i) ∈ u := fun i =>
    (constantReduction_mem hR _).2 ((w.valuation_le_one_iff _).1 (haw i).le)
  have hcu : ∀ i, algebraMap κ F (a i * ϖ⁻¹) ∈ u := fun i => (constantReduction_mem hR _).2 (hcw i)
  have hpu : ∀ i, algebraMap L F (π i)⁻¹ ∈ u := fun i => (hR.2.2.1 _).1
  let Pu : Fin m → u := fun i => ⟨_, hpu i⟩
  let Au : Fin m → u := fun i => ⟨_, hau i⟩
  let Cu : Fin m → u := fun i => ⟨_, hcu i⟩
  let fi : Fin m → u := fun i => -(Cu i * Pu i * ∑ j ∈ Finset.range n, (1 - Au i * Pu i) ^ j)
  let f : B.HPlace k L → u := fun y => ∑ i : Fin m, if rp (v i) = y then fi i else 0
  have hfv : ∀ j, f (rp (v j)) = fi j := by
    intro j
    simp only [f]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro i _ hij; rw [if_neg]; exact fun h => hij (hinj h)
    · intro h; exact absurd (Finset.mem_univ j) h
  have hf0 : ∀ y, (∀ i, rp (v i) ≠ y) → f y = 0 := by
    intro y hy; simp only [f]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (hy i)]
  have hfin : (Function.support f).Finite := by
    apply (Set.finite_range (fun i => rp (v i))).subset
    intro y hy
    by_contra hy'
    apply hy
    apply hf0
    intro i h; exact hy' ⟨i, h⟩
  have hrdP : ∀ i, rd (Pu i) = (π i)⁻¹ := fun i => (hR.2.2.1 _).2
  have hrdA : ∀ i, rd (Au i) = 0 := fun i => constantReduction_rd0 hR _ ((constantReduction_vlt hR _).2 (haw i))
  have hrdf : ∀ i, rd (fi i) = -(rd (Cu i) * (π i)⁻¹ * (n : L)) := by
    intro i
    simp only [fi, map_neg, map_mul, map_sum, map_pow, map_sub, map_one, hrdP, hrdA, zero_mul,
      sub_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hrdC : ∀ i (y : B.HPlace k L), rd (Cu i) ∈ y.1 := fun i y =>
    (hR.2.2.2.2.2.2 (Cu i) y (fun x _ => x.2.1 _)).1
  have hC0 : Cu i₀ = 1 := Subtype.ext (by
    simp only [Cu, OneMemClass.coe_one]
    rw [hϖdef, mul_inv_cancel₀ hϖ0, map_one])
  have hιϖ : algebraMap κ F ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have hg : ∀ i, 1 + algebraMap κ F ϖ * ((fi i : u) : F) =
      ((algebraMap L F (π i) - algebraMap κ F (a i)) * (algebraMap L F (π i))⁻¹) ^ n := by
    intro i
    have hπ0 : algebraMap L F (π i) ≠ 0 := (map_ne_zero _).2 (place_uniformizer_ne_zero _ (hπ i))
    have e1 : ((fi i : u) : F) = -(algebraMap κ F (a i * ϖ⁻¹) * algebraMap L F (π i)⁻¹ *
        ∑ j ∈ Finset.range n, (1 - algebraMap κ F (a i) * algebraMap L F (π i)⁻¹) ^ j) := by
      simp [fi, Cu, Pu, Au]
    have e2 : (algebraMap L F (π i) - algebraMap κ F (a i)) * (algebraMap L F (π i))⁻¹ =
        1 - algebraMap κ F (a i) * algebraMap L F (π i)⁻¹ := by
      rw [map_inv₀]; field_simp
    rw [e1, e2, ← one_sub_mul_geom_sum_one_sub, map_mul, map_inv₀ (algebraMap κ F) ϖ]
    field_simp
    ring
  have hQ0 : ∀ j, algebraMap L F (π j) - algebraMap κ F (a j) ≠ 0 := by
    intro j hQ
    obtain ⟨hπu, hrdπ⟩ := hR.2.2.1 (π j)
    have h := congrArg rd (show (⟨_, hπu⟩ : u) - Au j = 0 from Subtype.ext (by
      rw [AddSubgroupClass.coe_sub]; exact hQ))
    rw [map_sub, hrdπ, hrdA, sub_zero, map_zero] at h
    exact place_uniformizer_ne_zero _ (hπ j) h
  obtain ⟨G, hG0, hGD⟩ := hprin
  have hdiv : ∀ x, dvF κ G x = dvF κ (1 + algebraMap κ F ϖ * f (rp x)) x := by
    intro x
    rw [functionDivisor_apply_eq_of_isDivOf hF hG0 hGD x, Finsupp.smul_apply, Finsupp.sub_apply]
    by_cases hx : ∃ j, rp (v j) = rp x
    · obtain ⟨j, hj⟩ := hx
      rw [← hj, hfv j, hg j]
      rw [sum_single_one_apply_of_unique _ x j (fun i hi => hinj (show rp (v i) = rp (v j) by rw [hi, hj])),
        sum_single_one_apply_of_unique _ x j (fun i hi => hinj (show rp (v i) = rp (v j) by
          rw [← placeReduction_placeLift hL hR hup (rp (v i)), hi, hj]))]
      have hxd : rp x = rp (v j) := hj.symm
      rw [functionDivisor_div_pow hF x (hQ0 j) ((map_ne_zero _).2 (place_uniformizer_ne_zero _ (hπ j))) n,
        constantReduction_divisor_places hL hF hR (rp (v j)) (hπ j) (haw j) (v j) rfl (hav j) x hxd,
        constantReduction_divisor_uniformizer hL hR hup hdv (rp (v j)) (hπ j) x hxd, nsmul_eq_mul]
      by_cases h1 : x = v j <;> by_cases h2 : x = up (rp (v j)) <;> simp [h1, h2, eq_comm]
    · push Not at hx
      rw [hf0 _ hx, ZeroMemClass.coe_zero, mul_zero, add_zero, principalDivisor_one_apply hF x,
        sum_single_one_apply_eq_zero _ x (fun i hi => hx i (by rw [← hi])),
        sum_single_one_apply_eq_zero _ x (fun i hi => hx i (by rw [← hi, placeReduction_placeLift hL hR hup]))]
      simp
  obtain ⟨aa, h, -, hreg⟩ := hJ k L κ F hL hF htr hcomp hclos hnc w u rd rp ϖ f G hR hϖ hfin hG0 hdiv
  have hreg' := hreg hϖ0
  have hn' : (n : L) = algebraMap k L (n : k) := (map_natCast _ n).symm
  have hlD : B.InL (∑ i : Fin m, Finsupp.single (rp (v i)) (1 : ℤ)) (rd h) := by
    intro V t ht
    by_cases hV : ∃ j, rp (v j) = V
    · obtain ⟨j, rfl⟩ := hV
      rw [sum_single_one_apply_of_unique _ _ j (fun i hi => hinj hi), if_pos rfl]
      have hr := hreg' (rp (v j))
      rw [hfv j, hrdf j] at hr
      have hl : rd h = -(rd (Cu j) * (π j)⁻¹ * (n : L)) -
          (-(rd (Cu j) * (π j)⁻¹ * (n : L)) - rd h) := by ring
      have htv := valuation_unif_pos_and_lt_one _ ht
      have hone : (1 : (rp (v j)).1.ValueGroup) ≤ (rp (v j)).1.valuation t ^ (-(1 : ℤ)) :=
        one_le_zpow_of_nonpos₀ htv.1 htv.2.le (by norm_num)
      rw [hl]
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [Valuation.map_neg, map_mul, map_mul, map_inv₀, ← valuation_eq_of_isUniformizer _ ht (hπ j), zpow_neg_one]
        have hc1 := ((rp (v j)).1.valuation_le_one_iff _).2 (hrdC j (rp (v j)))
        have hn1 : (rp (v j)).1.valuation (n : L) ≤ 1 :=
          ((rp (v j)).1.valuation_le_one_iff _).2 (by rw [hn']; exact (rp (v j)).2.1 _)
        calc _ ≤ (rp (v j)).1.valuation (rd (Cu j)) * ((rp (v j)).1.valuation t)⁻¹ :=
              mul_le_of_le_one_right' hn1
          _ ≤ ((rp (v j)).1.valuation t)⁻¹ := mul_le_of_le_one_left' hc1
      · exact le_trans (((rp (v j)).1.valuation_le_one_iff _).2 hr) hone
    · push Not at hV
      rw [sum_single_one_apply_eq_zero _ _ hV, neg_zero, zpow_zero]
      have hr := hreg' V
      rw [hf0 V hV, map_zero, zero_sub] at hr
      have := V.1.neg_mem _ hr
      rw [neg_neg] at this
      exact (V.1.valuation_le_one_iff _).2 this
  have hD0 : ∀ V, 0 ≤ (∑ i : Fin m, Finsupp.single (rp (v i)) (1 : ℤ) : B.HDiv k L) V := by
    intro V
    rw [Finsupp.finset_sum_apply]
    apply Finset.sum_nonneg
    intro i _
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨μ, hμ⟩ := exists_const_of_finrank_eq_one hD0 hfr (rd h) hlD
  have hr0 := hreg' (rp (v i₀))
  rw [hfv i₀, hrdf i₀, hC0, map_one, one_mul, hμ] at hr0
  set Y := rp (v i₀)
  have hnL : (n : L) ≠ 0 := by rw [hn']; exact (map_ne_zero _).2 hn
  have h1 : (π i₀)⁻¹ * (n : L) ∈ Y.1 := by
    have e : (π i₀)⁻¹ * (n : L) = -(-((π i₀)⁻¹ * (n : L)) - algebraMap k L μ) - algebraMap k L μ := by
      ring
    rw [e]
    exact Y.1.sub_mem (Y.1.neg_mem _ hr0) (Y.2.1 μ)
  have hninv : ((n : L))⁻¹ ∈ Y.1 := by rw [hn', ← map_inv₀]; exact Y.2.1 _
  have h2 := Y.1.mul_mem _ _ h1 hninv
  rw [mul_assoc, mul_inv_cancel₀ hnL, mul_one] at h2
  rcases ((valuation_lt_one_iff_mem_and_inv_not_mem₄ Y.1 _).1 (hπ i₀).1).2 with h3 | h3
  · exact place_uniformizer_ne_zero _ (hπ i₀) h3
  · exact h3 h2

end

theorem divisorClassLevelImplication_holds : DivisorClassLevelImplication := by
  intro hJ k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp hclos hnc w u rd rp up m n v hR hn hup hdv
    hinj hfr hprin
  exact divisorClassLevel_of_reduction hJ hL hF htr hcomp hclos hnc w u rd rp up m n v hR hn hup hdv hinj hfr hprin

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
