import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.IntegralDerivative
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.IntegralNoPole
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_eq_of_isUnif₁₃ {V : HPlace k F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem valuation_unif_zpow_inj {V : HPlace k F} {t : F} (ht : IsUnif V t) {m n : ℤ}
    (h : V.1.valuation t ^ m = V.1.valuation t ^ n) : m = n :=
  zpow_right_injective₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.ne h

theorem const_eq_zero_of_valuation_lt_one₆ {V : HPlace k F} {f : F} (κ : k) (hf : V.1.valuation f < 1)
    (h : V.1.valuation (f - algebraMap k F κ) < 1) : κ = 0 := by
  apply eq_zero_of_valuation_const_lt_one (V := V)
  have : algebraMap k F κ = f - (f - algebraMap k F κ) := by ring
  rw [this]
  exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt hf h)

theorem valuation_algebraMap_mul_lt_one {V : HPlace k F} (α : k) {p : F} (hp : V.1.valuation p < 1) :
    V.1.valuation (algebraMap k F α * p) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_valuation_const_le_one V α)) hp

theorem lt_comb {V : HPlace k F} (α β : k) {p q : F} (hp : V.1.valuation p < 1)
    (hq : V.1.valuation q < 1) :
    V.1.valuation (algebraMap k F α * p + algebraMap k F β * q) < 1 :=
  lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt (valuation_algebraMap_mul_lt_one α hp) (valuation_algebraMap_mul_lt_one β hq))

theorem one_lt_valuation_uniformizer_zpow_neg_one {V : HPlace k F} {t : F} (ht : IsUnif V t) : 1 < V.1.valuation t ^ (-1 : ℤ) := by
  rw [zpow_neg_one]
  exact (one_lt_inv₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht))).2 ht.1

theorem le1_sub {V : HPlace k F} {g : F} (hg : V.1.valuation g ≤ 1) (b : k) :
    V.1.valuation (g - algebraMap k F b) ≤ 1 :=
  (V.1.valuation.map_sub _ _).trans (max_le hg (place_valuation_const_le_one V b))


theorem tangent_member_local_analysis [IsAlgClosed k] (hF : IsFunField k F) (hDI : PadicSections.Z.DerivIntegralOfIntegralOn k F)
    (δ : Derivation k F F) {y g : F} (hy1 : δ y = 1) {F0 : HDiv k F}
    (hyR : ∀ V : HPlace k F, F0 V = 0 → V.1.valuation y ≤ 1 ∧ V.1.valuation g ≤ 1)
    (hB : ∀ (V : HPlace k F) (t : F), IsUnif V t → F0 V ≠ 0 → F0 V = 1 ∧
      ((V.1.valuation y = V.1.valuation t ^ (-1 : ℤ) ∧ V.1.valuation g ≤ 1) ∨
       (V.1.valuation g = V.1.valuation t ^ (-1 : ℤ) ∧ V.1.valuation y ≤ 1)))
    (x : HPlace k F) (hx0 : F0 x = 0) {c a e : k} (hc : IsUnif x (y - algebraMap k F c))
    (ha : x.1.valuation (δ g - algebraMap k F a) < 1)
    (he : x.1.valuation (g - algebraMap k F e) < 1)
    (hdd : x.1.valuation (δ (δ g)) = 1) (hu : x.1.valuation (δ g) = 1)
    (hsep : ∀ V : HPlace k F, V ≠ x → ¬ (V.1.valuation (δ g - algebraMap k F a) < 1 ∧
      V.1.valuation ((g - y * δ g) - algebraMap k F (e - c * a)) < 1))
    (hbad : ∀ V : HPlace k F, V ≠ x → F0 V = 0 →
      ¬ ((∃ c' : k, IsUnif V (y - algebraMap k F c')) ∧ V.1.valuation (δ g) ≤ 1) →
      ∀ c' e' : k, V.1.valuation (y - algebraMap k F c') < 1 →
        V.1.valuation (g - algebraMap k F e') < 1 →
        ¬ x.1.valuation (algebraMap k F e' - algebraMap k F c' * δ g - (g - y * δ g)) < 1)
    (s : Fin 3 → k) (hs : IsTangentMember y g F0 x s) : HasReducedResidualMember y g F0 x s := by
  obtain ⟨hs0, D, hmem, hD2⟩ := hs
  set f := algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g with hf
  have hdf : δ f = algebraMap k F (s 1) + algebraMap k F (s 2) * δ g := by
    rw [hf, map_add, map_add, Derivation.map_algebraMap, Derivation.leibniz, Derivation.leibniz,
      Derivation.map_algebraMap, Derivation.map_algebraMap, hy1]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
  have hddf : δ (δ f) = algebraMap k F (s 2) * δ (δ g) := by
    rw [hdf, map_add, Derivation.map_algebraMap, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
  have hγ := hmem x _ hc
  rw [Finsupp.sub_apply, hx0, sub_zero] at hγ
  have hf2 : x.1.valuation f ≤ x.1.valuation (y - algebraMap k F c) ^ (1 + 1) := by
    rw [hγ, ← zpow_natCast]; exact (valuation_unif_zpow_le_iff₂ hc).2 (by push_cast; omega)
  have hδf := valuation_derivation_le_pow_of_le_pow_succ hDI δ hy1 hc 1 hf2
  rw [pow_one] at hδf
  have hδf1 : x.1.valuation (δ f) < 1 := lt_of_le_of_lt hδf hc.1
  have hf1 : x.1.valuation f < 1 := lt_of_le_of_lt hf2 (pow_lt_one₀ zero_le hc.1 (by norm_num))
  have K1 : s 0 + s 1 * c + s 2 * e = 0 := by
    refine const_eq_zero_of_valuation_lt_one₆ _ hf1 ?_
    have : f - algebraMap k F (s 0 + s 1 * c + s 2 * e) = algebraMap k F (s 1) *
        (y - algebraMap k F c) + algebraMap k F (s 2) * (g - algebraMap k F e) := by
      rw [hf]; simp only [map_add, map_mul]; ring
    rw [this]; exact lt_comb _ _ hc.1 he
  have K2 : s 1 + s 2 * a = 0 := by
    refine const_eq_zero_of_valuation_lt_one₆ _ hδf1 ?_
    have : δ f - algebraMap k F (s 1 + s 2 * a) =
        algebraMap k F (s 2) * (δ g - algebraMap k F a) := by
      rw [hdf]; simp only [map_add, map_mul]; ring
    rw [this]; exact valuation_algebraMap_mul_lt_one _ ha
  have h2 : s 2 ≠ 0 := by
    intro h2
    apply hs0
    have h1 : s 1 = 0 := by linear_combination K2 - a * h2
    have h0 : s 0 = 0 := by linear_combination K1 - c * h1 - e * h2
    funext i; fin_cases i <;> simp [h0, h1, h2]
  have hs1 : s 1 = -(s 2 * a) := by linear_combination K2
  have hs0' : s 0 = s 2 * a * c - s 2 * e := by linear_combination K1 - c * K2
  have hfeq : f = algebraMap k F (s 2) * (g - algebraMap k F a * y - algebraMap k F (e - c * a)) := by
    rw [hf, hs1, hs0']; simp only [map_sub, map_mul, map_neg]; ring
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hu] at ha
    exact lt_irrefl _ ha
  have hs2u : x.1.valuation (algebraMap k F (s 2)) = 1 := place_valuation_const_eq_one₈ h2
  have hDx3 : D x ≤ 2 := by
    by_contra h3
    push Not at h3
    have h3' : x.1.valuation f ≤ x.1.valuation (y - algebraMap k F c) ^ (2 + 1) := by
      rw [hγ, ← zpow_natCast]; exact (valuation_unif_zpow_le_iff₂ hc).2 (by push_cast; omega)
    have h1' := valuation_derivation_le_pow_of_le_pow_succ hDI δ hy1 hc 2 h3'
    have h2' := valuation_derivation_le_pow_of_le_pow_succ hDI δ hy1 hc 1 h1'
    rw [hddf, map_mul, hs2u, hdd, one_mul, pow_one] at h2'
    exact lt_irrefl _ (lt_of_le_of_lt h2' hc.1)
  have hDx : D x = 2 := by omega
  have hV : ∀ V : HPlace k F, V ≠ x → 0 ≤ D V ∧ D V ≤ 1 := by
    intro V hVx
    obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
    have hv := hmem V t ht
    rw [Finsupp.sub_apply] at hv
    by_cases h0 : F0 V = 0
    · rw [h0, sub_zero] at hv
      obtain ⟨hyV, hgV⟩ := hyR V h0
      have hfV : V.1.valuation f ≤ 1 := by
        rw [hf]
        refine (V.1.valuation.map_add _ _).trans (max_le ?_ ?_)
        · refine (V.1.valuation.map_add _ _).trans (max_le (place_valuation_const_le_one V _) ?_)
          rw [map_mul]; exact mul_le_one' (place_valuation_const_le_one V _) hyV
        · rw [map_mul]; exact mul_le_one' (place_valuation_const_le_one V _) hgV
      have hD0 : 0 ≤ D V := by
        rw [hv, ← zpow_zero (V.1.valuation t)] at hfV
        exact (valuation_unif_zpow_le_iff₂ ht).1 hfV
      refine ⟨hD0, ?_⟩
      by_contra h2V
      push Not at h2V
      have hf2V : V.1.valuation f ≤ V.1.valuation t ^ (2 : ℤ) := by
        rw [hv]; exact (valuation_unif_zpow_le_iff₂ ht).2 (by omega)
      have hf1V : V.1.valuation f < 1 := by
        refine lt_of_le_of_lt hf2V ?_
        rw [zpow_ofNat]; exact pow_lt_one₀ zero_le ht.1 (by norm_num)
      obtain ⟨c', hc'⟩ := exists_valuation_sub_const_lt_one V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V) y hyV
      obtain ⟨e', he'⟩ := exists_valuation_sub_const_lt_one V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V) g hgV
      have K1' : s 0 + s 1 * c' + s 2 * e' = 0 := by
        refine const_eq_zero_of_valuation_lt_one₆ _ hf1V ?_
        have : f - algebraMap k F (s 0 + s 1 * c' + s 2 * e') = algebraMap k F (s 1) *
            (y - algebraMap k F c') + algebraMap k F (s 2) * (g - algebraMap k F e') := by
          rw [hf]; simp only [map_add, map_mul]; ring
        rw [this]; exact lt_comb _ _ hc' he'
      by_cases hgood : (∃ c'' : k, IsUnif V (y - algebraMap k F c'')) ∧ V.1.valuation (δ g) ≤ 1
      · obtain ⟨⟨c'', hc''⟩, -⟩ := hgood
        have heq := valuation_eq_of_isUnif₁₃ ht hc''
        have hf2' : V.1.valuation f ≤ V.1.valuation (y - algebraMap k F c'') ^ (1 + 1) := by
          rw [← heq, ← zpow_natCast]; exact hf2V
        have hδV := valuation_derivation_le_pow_of_le_pow_succ hDI δ hy1 hc'' 1 hf2'
        rw [pow_one] at hδV
        have hδV1 := lt_of_le_of_lt hδV hc''.1
        have hdfe : δ f = algebraMap k F (s 2) * (δ g - algebraMap k F a) := by
          rw [hdf, hs1]; simp only [map_neg, map_mul]; ring
        have hua : V.1.valuation (δ g - algebraMap k F a) < 1 := by
          rw [hdfe, map_mul, place_valuation_const_eq_one₈ h2, one_mul] at hδV1; exact hδV1
        apply hsep V hVx ⟨hua, ?_⟩
        have hs2F : algebraMap k F (s 2) ≠ 0 := by
          rw [Ne, map_eq_zero_iff _ (algebraMap k F).injective]; exact h2
        have e1 : (g - y * δ g) - algebraMap k F (e - c * a) =
            (algebraMap k F (s 2))⁻¹ * f - y * (δ g - algebraMap k F a) := by
          rw [hfeq, ← mul_assoc, inv_mul_cancel₀ hs2F, one_mul]; ring
        rw [e1]
        refine lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt ?_ ?_)
        · rw [map_mul, map_inv₀, place_valuation_const_eq_one₈ h2, inv_one, one_mul]; exact hf1V
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hyV) hua
      · apply hbad V hVx h0 hgood c' e' hc' he'
        have K3 : e' - c' * a - (e - c * a) = 0 := by
          have : s 2 * (e' - c' * a - (e - c * a)) = 0 := by
            rw [hs1, hs0'] at K1'; linear_combination K1'
          exact (mul_eq_zero.1 this).resolve_left h2
        have e2 : algebraMap k F e' - algebraMap k F c' * δ g - (g - y * δ g) =
            algebraMap k F (e' - c' * a - (e - c * a)) - algebraMap k F c' * (δ g - algebraMap k F a) -
            ((g - algebraMap k F e) - (y - algebraMap k F c) * δ g -
              algebraMap k F c * (δ g - algebraMap k F a)) := by
          simp only [map_sub, map_mul]; ring
        rw [e2, K3, map_zero, zero_sub]
        refine lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt ?_ ?_)
        · rw [Valuation.map_neg]; exact valuation_algebraMap_mul_lt_one _ ha
        · refine lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt ?_ (valuation_algebraMap_mul_lt_one _ ha))
          refine lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt he ?_)
          rw [map_mul, hu, mul_one]; exact hc.1
    · obtain ⟨h1, hcase⟩ := hB V t ht h0
      rw [h1] at hv
      have hvf : V.1.valuation f = V.1.valuation t ^ (-1 : ℤ) := by
        rw [hfeq, map_mul, place_valuation_const_eq_one₈ h2, one_mul]
        rcases hcase with ⟨hyv, hgv⟩ | ⟨hgv, hyv⟩
        · have e3 : g - algebraMap k F a * y - algebraMap k F (e - c * a) =
              (g - algebraMap k F (e - c * a)) + -(algebraMap k F a * y) := by ring
          have hay : V.1.valuation (-(algebraMap k F a * y)) = V.1.valuation t ^ (-1 : ℤ) := by
            rw [Valuation.map_neg, map_mul, place_valuation_const_eq_one₈ ha0, one_mul, hyv]
          rw [e3, Valuation.map_add_eq_of_lt_right, hay]
          rw [hay]; exact lt_of_le_of_lt (le1_sub hgv _) (one_lt_valuation_uniformizer_zpow_neg_one ht)
        · have e3 : g - algebraMap k F a * y - algebraMap k F (e - c * a) =
              g + -(algebraMap k F a * y + algebraMap k F (e - c * a)) := by ring
          have hle : V.1.valuation (-(algebraMap k F a * y + algebraMap k F (e - c * a))) ≤ 1 := by
            rw [Valuation.map_neg]
            refine (V.1.valuation.map_add _ _).trans (max_le ?_ (place_valuation_const_le_one V _))
            rw [map_mul]; exact mul_le_one' (place_valuation_const_le_one V _) hyv
          rw [e3, Valuation.map_add_eq_of_lt_left, hgv]
          rw [hgv]; exact lt_of_le_of_lt hle (one_lt_valuation_uniformizer_zpow_neg_one ht)
      have := valuation_unif_zpow_inj ht (hv.symm.trans hvf)
      omega
  refine ⟨hs0, D, hmem, by omega, Finsupp.le_def.2 fun V => ?_, fun V => ?_⟩
  · by_cases hVx : V = x
    · subst hVx; simp [hDx]
    · simp [Ne.symm hVx, (hV V hVx).1]
  · by_cases hVx : V = x
    · subst hVx; simp [hDx]
    · simp [Ne.symm hVx, (hV V hVx).2]

end G
end PadicSections
