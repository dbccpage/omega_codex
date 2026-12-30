import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LocalPolynomialMean
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open MeasureTheory ArtinGalois.AW
open scoped ComplexConjugate

theorem bs (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

theorem integ {n : ℕ} {sp : Prop} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] (f : grp n sp → ℂ)
    (hf : Continuous f) (M : ℝ) (hM : ∀ g, ‖f g‖ ≤ M) : Integrable f μ := by
  have := bs n sp
  exact Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

theorem coef {n : ℕ} {sp : Prop} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] (φ : ℕ → grp n sp → ℂ)
    (hc : ∀ j, Continuous (φ j)) (hs : ∀ j, ∃ C : ℝ, ∀ g, ‖φ j g‖ ≤ C)
    (ho : ∀ j k, ∫ g, φ j g * conj (φ k g) ∂μ = if j = k then 1 else 0)
    (h : grp n sp → ℂ) (a : ℕ → ℂ) (T : Finset ℕ) (hh : ∀ g, h g = ∑ k ∈ T, a k * conj (φ k g)) (j : ℕ) :
    ∫ g, h g * φ j g ∂μ = if j ∈ T then a j else 0 := by
  have e1 : (fun g => h g * φ j g) = fun g => ∑ k ∈ T, a k * (φ j g * conj (φ k g)) := by
    funext g; rw [hh g, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, integral_finsetSum]
  · simp_rw [integral_const_mul, ho, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq T j a
  · intro k _
    refine Integrable.const_mul ?_ _
    obtain ⟨Cj, hCj⟩ := hs j
    obtain ⟨Ck, hCk⟩ := hs k
    refine integ μ _ ((hc j).mul (Complex.continuous_conj.comp (hc k))) (Cj * Ck) fun g => ?_
    simp only [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hCj g) (hCk g) (norm_nonneg _) (le_trans (norm_nonneg _) (hCj g))

end ArtinGaloisProofs.a12_l7n_triv7

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def GradedOrthonormalFamily : Prop := ∀ n : ℕ, 1 ≤ n →
  ∀ (sp : Prop) (μ : Measure (grp n sp)), IsProbabilityMeasure μ → μ.IsMulLeftInvariant → ∀ ζ : Circle,
  ∃ (φ : ℕ → grp n sp → ℂ) (dg : ℕ → ℕ),
    (∀ j, Continuous (φ j)) ∧ (∀ j, ∃ C : ℝ, ∀ g, ‖φ j g‖ ≤ C) ∧
    (∀ j k, ∫ g, φ j g * conj (φ k g) ∂μ = if j = k then 1 else 0) ∧
    (∀ e, {j | dg j ≤ e}.Finite) ∧
    φ 0 = (fun _ => 1) ∧ dg 0 = 0 ∧ (∀ j, j ≠ 0 → 1 ≤ dg j) ∧
    (∀ j, (fun g => conj (φ j g)) ∈ LocPoly n sp (ζ : ℂ) (dg j)) ∧
    ∀ e, ∀ h ∈ LocPoly n sp (ζ : ℂ) e, ∃ (a : ℕ → ℂ) (T : Finset ℕ), (∀ j ∈ T, dg j ≤ e) ∧
      ∀ g, h g = ∑ j ∈ T, a j * conj (φ j g)

def LocalPolynomialMeanContinuation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C O : ℝ,
  ∀ (sp : Prop) (μ : Measure (grp n sp)), IsProbabilityMeasure μ → μ.IsMulLeftInvariant → ∀ ζ : Circle,
  ∀ q : ℕ, 2 ≤ q → ∀ (m m' : ℕ) (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ),
    (∀ s, ∑ a, (A a s).card ≤ R) → (∀ s, ∑ j, (B j s).card ≤ 2 * R) →
    (∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) → (∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R))) →
    ∃ F : (grp n sp → ℂ) → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ,
      (∀ e, ∀ f ∈ LocPoly n sp (ζ : ℂ) e, DifferentiableOn ℂ (F f) (Uset (th R) m m') ∧
        ∀ z, Reg (th R) 0 z → Integrable (fun g => f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A B z) g) μ ∧
          F f z = ∫ g, f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A B z) g ∂μ) ∧
      ∀ (e : ℕ) σ z, 0 ≤ σ → Reg (th R) σ z → ∀ (t : Finset ℕ) (f : ℕ → grp n sp → ℂ),
        (∀ i ∈ t, f i ∈ LocPoly n sp (ζ : ℂ) e) →
        (∀ i ∈ t, ∀ k ∈ t, ∫ g, f i g * conj (f k g) ∂μ = if i = k then 1 else 0) →
        ∑ i ∈ t, ‖F (f i) z‖ ^ 2 ≤ C ^ (e + 1) * (q : ℝ) ^ (2 * (σ + O) * e)

set_option maxHeartbeats 800000 in
theorem localMeanWithTestPolynomial_of_orthonormalFamily (hF : GradedOrthonormalFamily) (hM : LocalPolynomialMeanContinuation) (hP : LocalFactorMeanBound) : LocalMeanWithTestPolynomial := by
  intro wSU wSp R
  obtain ⟨n₁, hn₁⟩ := hM wSU wSp R
  obtain ⟨n₂, K₁, hn₂⟩ := hP wSU wSp R
  refine ⟨max (max n₁ n₂) 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨C, O₂, hC⟩ := hn₁ n hn1
  set C' : ℝ := |C| + 1 with hC'
  set L : ℕ := ⌈2 * C'⌉₊ with hL
  refine ⟨|O₂| + 1 + L, 2 * |K₁| + K₁ ^ 2 + 4 * C', fun sp μ hμ hinv ζ => ?_⟩
  obtain ⟨φ, dg, hcont, hbd, horth, hfin, h0, hd0, hdpos, hconjP, hspan⟩ := hF n hn3 sp μ hμ hinv ζ
  refine ⟨φ, dg, hcont, hbd, horth, hfin, ?_, ?_⟩
  · intro e h hh j hj
    obtain ⟨a, T, hT, hsum⟩ := hspan e h hh
    rw [ArtinGaloisProofs.a12_l7n_triv7.coef μ φ hcont hbd horth h a T hsum j, if_neg]
    intro hjT; have := hT j hjT; omega
  · intro q hq m m' A Bm hA hBc hα hβ
    obtain ⟨F, hFe, hFb⟩ := hC sp μ hμ hinv ζ q hq m m' A Bm hA hBc hα hβ
    obtain ⟨H, hHd, hHe, hHb⟩ := hn₂ n hn2 sp μ hμ hinv ζ q hq m m' A Bm hA hBc hα hβ
    refine ⟨fun j => if j = 0 then H else F (fun g => conj (φ j g)), fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = 0
      · simp only [hj, if_true]; exact hHd
      · simp only [hj, if_false]; exact (hFe (dg j) _ (hconjP j)).1
    · intro z hz e h hh
      obtain ⟨a, T, hT, hsum⟩ := hspan e h hh
      have key : ∀ j, (if j = 0 then H else F (fun g => conj (φ j g))) z =
          ∫ g, conj (φ j g) * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A Bm z) g ∂μ := by
        intro j
        by_cases hj : j = 0
        · subst hj; simp only [if_true, h0, map_one, one_mul]; exact hHe z hz
        · simp only [hj, if_false]; exact ((hFe (dg j) _ (hconjP j)).2 z hz).2
      have lhs : ∫ g, h g * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A Bm z) g ∂μ =
          ∑ k ∈ T, a k * ∫ g, conj (φ k g) * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A Bm z) g ∂μ := by
        have e1 : (fun g => h g * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A Bm z) g) =
            fun g => ∑ k ∈ T, a k * (conj (φ k g) * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A Bm z) g) := by
          funext g; rw [hsum g, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e1, integral_finsetSum]
        · exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        · intro k _; exact (((hFe (dg k) _ (hconjP k)).2 z hz).1).const_mul _
      rw [lhs]
      simp_rw [ArtinGaloisProofs.a12_l7n_triv7.coef μ φ hcont hbd horth h a T hsum]
      rw [tsum_eq_sum (s := T)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos hk, key k, mul_comm]
      · intro k hk; rw [if_neg hk, mul_zero]
    · intro σ z hσ hz s
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have hq0 : (0:ℝ) ≤ q := by positivity
      have hqp : (0:ℝ) < q := by positivity
      have hC'1 : (1:ℝ) ≤ C' := by rw [hC']; linarith [abs_nonneg C]
      set u : ℝ := (q:ℝ) ^ (-2:ℝ) with hu
      have hu0 : 0 ≤ u := Real.rpow_nonneg hq0 _
      have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
      set r : ℝ := (q:ℝ) ^ (-2 * (1 + (L:ℝ))) with hr
      set y : ℝ := C' * r with hy
      have hr0 : 0 ≤ r := Real.rpow_nonneg hq0 _
      have hy0 : 0 ≤ y := by positivity
      have hyu : y ≤ u / 2 := by
        have e1 : r = u * ((q:ℝ) ^ (2 * L))⁻¹ := by
          rw [hr, hu, ← Real.rpow_natCast, ← Real.rpow_neg hq0, ← Real.rpow_add hqp]
          congr 1; push_cast; ring
        have hL1 : 2 * C' ≤ (L:ℝ) := Nat.le_ceil _
        have hL2 : (L:ℝ) ≤ (q:ℝ) ^ (2 * L) := by
          have h4 : L < 4 ^ L := Nat.lt_pow_self (by norm_num)
          have h4' : (L:ℝ) ≤ (4:ℝ) ^ L := by exact_mod_cast h4.le
          have h5 : (4:ℝ) ^ L ≤ (q:ℝ) ^ (2 * L) := by
            have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq
            have h16 : (4:ℝ) ≤ (q:ℝ) ^ 2 := by nlinarith
            rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h16 _
          linarith
        have hX : 0 < (q:ℝ) ^ (2 * L) := by positivity
        rw [hy, e1]
        have : C' * (u * ((q:ℝ) ^ (2 * L))⁻¹) = u * (C' / (q:ℝ) ^ (2 * L)) := by field_simp
        rw [this]
        have : C' / (q:ℝ) ^ (2 * L) ≤ 1 / 2 := by rw [div_le_iff₀ hX]; linarith
        nlinarith
      have hy2 : y ≤ 1 / 2 := by linarith
      have t0 : ‖H z‖ ^ 2 ≤ 1 + (2 * |K₁| + K₁ ^ 2) * u := by
        have h1 : ‖H z - 1‖ ≤ |K₁| * u := by
          refine le_trans (hHb σ z hσ hz) ?_
          have h2 : (q:ℝ) ^ (-2 - σ) ≤ u := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
          have hp : 0 ≤ (q:ℝ) ^ (-2 - σ) := Real.rpow_nonneg hq0 _
          calc K₁ * (q:ℝ) ^ (-2 - σ) ≤ |K₁| * (q:ℝ) ^ (-2 - σ) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
            _ ≤ |K₁| * u := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have h2 : ‖H z‖ ≤ 1 + |K₁| * u := by
          have := norm_sub_norm_le (H z) 1; rw [norm_one] at this; linarith
        have h3 : 0 ≤ ‖H z‖ := norm_nonneg _
        have h4 : |K₁| ^ 2 = K₁ ^ 2 := sq_abs K₁
        calc ‖H z‖ ^ 2 ≤ (1 + |K₁| * u) ^ 2 := pow_le_pow_left₀ h3 h2 2
          _ = 1 + 2 * |K₁| * u + K₁ ^ 2 * u ^ 2 := by rw [add_sq, mul_pow, h4]; ring
          _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg K₁) hu0) (sub_nonneg.2 hu1)]
      have td : ∀ d : ℕ, 1 ≤ d → ∀ t : Finset ℕ, (∀ j ∈ t, dg j = d) →
          ∑ j ∈ t, ‖F (fun g => conj (φ j g)) z‖ ^ 2 * (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ)) ≤ C' * y ^ d := by
        intro d hd t ht
        rw [← Finset.sum_mul]
        have hB := hFb d σ z hσ hz t (fun j g => conj (φ j g)) (fun j hj => ht j hj ▸ hconjP j) (by
          intro i _ k _
          have : (fun g => conj (φ i g) * conj (conj (φ k g))) = fun g => conj (φ i g * conj (φ k g)) := by
            funext g; simp
          simp only [Complex.conj_conj] at this ⊢
          rw [show (fun g => conj (φ i g) * φ k g) = fun g => conj (φ i g * conj (φ k g)) by funext g; simp,
            integral_conj, horth]
          split_ifs <;> simp)
        have hw : 0 ≤ (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ)) := Real.rpow_nonneg hq0 _
        have hc1 : C ^ (d + 1) ≤ C' ^ (d + 1) := le_trans (le_abs_self _) (by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw [hC']; linarith) _)
        have hp1 : 0 ≤ (q:ℝ) ^ (2 * (σ + O₂) * d) := Real.rpow_nonneg hq0 _
        have hq2 : (q:ℝ) ^ (2 * (σ + O₂) * d) ≤ (q:ℝ) ^ (2 * (σ + |O₂|) * d) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self O₂]) (Nat.cast_nonneg _))
        have hc0 : 0 ≤ C' ^ (d + 1) := pow_nonneg (by linarith) _
        have e1 : (q:ℝ) ^ (2 * (σ + |O₂|) * d) * (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ))
            ≤ r ^ d := by
          rw [← Real.rpow_add hqp, hr, ← Real.rpow_mul_natCast hq0]
          refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
          have hd0' : (0:ℝ) ≤ d := Nat.cast_nonneg _
          nlinarith [abs_nonneg O₂]
        calc (∑ j ∈ t, ‖F (fun g => conj (φ j g)) z‖ ^ 2) * (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ))
            ≤ (C' ^ (d + 1) * (q:ℝ) ^ (2 * (σ + |O₂|) * d)) * (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_trans hB (mul_le_mul hc1 hq2 hp1 hc0)) hw
          _ = C' ^ (d + 1) * ((q:ℝ) ^ (2 * (σ + |O₂|) * d) * (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ))) := by ring
          _ ≤ C' ^ (d + 1) * r ^ d := mul_le_mul_of_nonneg_left e1 hc0
          _ = C' * y ^ d := by rw [hy]; ring
      show ∑ j ∈ s, ‖(if j = 0 then H else F (fun g => conj (φ j g))) z‖ ^ 2 *
          (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (dg j : ℝ)) ≤ 1 + (2 * |K₁| + K₁ ^ 2 + 4 * C') * u
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j = 0)]
      have hA0 : ∑ j ∈ s with j = 0, ‖(if j = 0 then H else F (fun g => conj (φ j g))) z‖ ^ 2 *
          (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (dg j : ℝ)) ≤ 1 + (2 * |K₁| + K₁ ^ 2) * u := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := {0}) ?_ ?_) ?_
        · intro j hj; exact Finset.mem_singleton.2 (Finset.mem_filter.1 hj).2
        · intro j _ _; positivity
        · rw [Finset.sum_singleton, if_pos rfl, hd0, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]; exact t0
      have hA1 : ∑ j ∈ s with ¬ j = 0, ‖(if j = 0 then H else F (fun g => conj (φ j g))) z‖ ^ 2 *
          (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (dg j : ℝ)) ≤ 4 * C' * u := by
        set s' := s.filter (fun j => ¬ j = 0) with hs'
        have s1 : ∑ j ∈ s', ‖(if j = 0 then H else F (fun g => conj (φ j g))) z‖ ^ 2 *
            (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (dg j : ℝ)) =
            ∑ d ∈ s'.image dg, ∑ j ∈ s' with dg j = d, ‖F (fun g => conj (φ j g)) z‖ ^ 2 *
              (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := dg) (t := s'.image dg) (fun j hj => Finset.mem_image_of_mem dg hj)]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_filter.1 hj
          rw [if_neg (Finset.mem_filter.1 hj'.1).2, hj'.2]
        have s2 : ∑ d ∈ s'.image dg, ∑ j ∈ s' with dg j = d, ‖F (fun g => conj (φ j g)) z‖ ^ 2 *
              (q:ℝ) ^ (-2 * (σ + (|O₂| + 1 + L)) * (d : ℝ)) ≤ ∑ d ∈ s'.image dg, C' * (2 * y * (1 / 2 : ℝ) ^ d) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
          have hd1 : 1 ≤ dg j := hdpos j (Finset.mem_filter.1 hj).2
          refine le_trans (td (dg j) hd1 _ fun i hi => (Finset.mem_filter.1 hi).2) ?_
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          obtain ⟨k, hk⟩ : ∃ k, dg j = k + 1 := ⟨dg j - 1, by omega⟩
          rw [hk]
          have : y ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hy0 hy2 k
          calc y ^ (k + 1) = y * y ^ k := by ring
            _ ≤ y * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left this hy0
            _ = 2 * y * (1 / 2 : ℝ) ^ (k + 1) := by ring
        have s4 : ∑ d ∈ s'.image dg, C' * (2 * y * (1 / 2 : ℝ) ^ d) ≤ C' * (2 * y * 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by linarith)
          exact le_trans (Summable.sum_le_tsum _ (fun i _ => by positivity) summable_geometric_two)
            (le_of_eq tsum_geometric_two)
        have : C' * (2 * y * 2) ≤ 4 * C' * u := by nlinarith
        linarith
      have hsum := add_le_add hA0 hA1
      linarith
end ArtinGalois.AutomorphicHeckeAnalysis
