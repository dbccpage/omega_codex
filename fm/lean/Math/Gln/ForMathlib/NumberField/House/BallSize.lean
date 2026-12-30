import Gln.ForMathlib.Elimination.Arithmetic.HeightBound
import Gln.ForMathlib.Elimination.Polynomial.Ball
import Gln.ForMathlib.NumberField.Approximation.IntegralScaling
import Gln.ForMathlib.NumberField.House.Ball
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial NumberField Real Size IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : ℝ}

namespace Subring

variable {R : Subring (𝓞 F)}

theorem house_le_of_mem_logHouseBall {c : 𝓞 F} (hc : c ∈ R.logHouseBall B) :
    house (c : F) ≤ exp B :=
  (WittVanishing.house_le_exp_logHouse c).trans (exp_le_exp.2 hc.2)

theorem logHouseBall_logHouseBall_subset (hB : 0 ≤ B) :
    Size.smallPolyValues g (R.logHouseBall B) ⊆ R.logHouseBall (g * (B + 1)) := by
  refine fun a ha ↦ ⟨smallPolyValues_subset_subring (Set.sep_subset _ _) ha,
    (WittVanishing.logHouse_le_iff (by positivity)).2 fun v ↦ ?_⟩
  have le : (R.logHouseBall B).MapsTo (algebraMap (𝓞 F) F) {x | v x ≤ exp B} :=
    fun _ hc ↦ (WittVanishing.logHouse_le_iff hB).1 hc.2 v
  calc v a ≤ (2 * exp B) ^ g :=
        absoluteValue_le_of_mem_smallPolyValues v.1 (one_le_exp hB) (fun _ ↦ id)
          (map_mem_smallPolyValues (algebraMap (𝓞 F) F) le ha)
    _ ≤ exp (g * (B + 1)) := by grw [exp_nat_mul, exp_add, mul_comm, exp_one_gt_two]

end Subring

namespace Size

open WittVanishing

variable {σ α : Type*} {Λ : ℝ}

variable (F) in
abbrev houseBall (Λ : ℝ) : Set (𝓞 F) := (⊤ : Subring (𝓞 F)).logHouseBall Λ

theorem abs_le_of_mem_houseBall {y : 𝓞 F} (hy : y ∈ houseBall F Λ) (w : Place F) :
    w.abs (y : F) ≤ exp (w.arch * Λ) := by
  grw [w.abs_le_house_pow y.isIntegral_coe, exp_nat_mul, ← hy.2]
  exact pow_le_pow_left₀ (house_nonneg _) (house_le_exp_logHouse y) _

theorem absLogHeight₁_le_of_mem_houseBall {x : F} (hx : x ∈ algebraMap (𝓞 F) F '' houseBall F Λ) :
    absLogHeight₁ x ≤ Λ := by
  obtain ⟨y, ⟨-, le⟩, rfl⟩ := hx
  exact (absLogHeight₁_le_of_house_le y.isIntegral_coe (logHouse_nonneg y)
    (house_le_exp_logHouse y)).trans le

theorem affineLogHeight_aeval_le_of_mem_smallPolysOver [Finite σ] [Finite α] {R : Subring (𝓞 F)}
    (hΛ : 0 ≤ Λ) {P : α → MvPolynomial σ (𝓞 F)}
    (hP : ∀ l, P l ∈ smallPolysOver g (R.logHouseBall Λ) σ) (x : σ → F) :
    affineLogHeight (fun l ↦ aeval x (P l)) ≤ g * (affineLogHeight x + (Λ + 1)) := by
  have local_le (w : Place F) (M : ℝ) (hM : 1 ≤ M) (x_le : ∀ i, w.abs (x i) ≤ M) (l : α) :
      w.abs (aeval x (P l)) ≤ exp (g * (Λ + 1)) ^ w.arch * M ^ g := by
    let C := exp (w.arch * Λ)
    have hC : 1 ≤ C := one_le_exp (by positivity)
    have mem : aeval x (P l) ∈ smallPolyValues g {a | w.abs a ≤ C * M} := by
      refine map_mem_smallPolyValues (aeval x) ?_ (hP l)
      rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · grw [← hM]
        simpa using abs_le_of_mem_houseBall ⟨trivial, hc.2⟩ w
      · grw [← hC]
        simpa using x_le i
    calc _ ≤ (2 ^ w.arch * (C * M)) ^ g :=
          abs_le_of_mem_smallPolyValues w (one_le_mul_of_one_le_of_one_le hC hM) (fun _ ↦ id) mem
      _ = ((exp Λ * 2) ^ g) ^ w.arch * M ^ g := by
          simp only [C, exp_nat_mul]
          ring
      _ ≤ _ := by grw [exp_nat_mul, exp_add, exp_one_gt_two]
  grw [affineLogHeight_le_of_forall_place (exp_nonneg _) g local_le,
    posLog_eq_log (by simpa using by positivity), log_exp, ← mul_add]

theorem mem_smallPolysOver_of_coeff_mem {R : Type*} [CommRing R] [Fintype σ] {S : Set R}
    {P : MvPolynomial σ R}
    {d : ℕ} (degree : P.totalDegree ≤ d) (coeff : ∀ a ∈ P.support, P.coeff a ∈ S) :
    P ∈ smallPolysOver (d * Fintype.card σ + (1 + d)) S σ := by
  have few_terms : P.support.card ≤ 2 ^ (d * Fintype.card σ) := by
    grw [card_support_le_pow_of_totalDegree_le degree, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  rw [P.as_sum]
  exact sum_mem_smallPolyValues_add few_terms fun a ha ↦
    monomial_mem_smallPolysOver_add (mem_smallPolyValues_self le_rfl (coeff a ha))
      ((le_totalDegree ha).trans degree)

theorem exists_map_eq_C_mul [Fintype σ] {P : MvPolynomial σ F} {d : ℕ} {H : ℝ}
    (degree : P.totalDegree ≤ d) (coeff : ∀ a, absLogHeight₁ (P.coeff a) ≤ H) :
    ∃ (c : F) (P' : MvPolynomial σ (𝓞 F)), c ≠ 0 ∧ map
    (algebraMap _ F) P' = C c * P ∧ P' ∈ smallPolysOver
      (d * Fintype.card σ + (1 + d))
      (houseBall F ((d + 1) ^ Fintype.card σ * H + logDegreeRootDiscr F)) σ := by
  have hH : 0 ≤ H := (absLogHeight₁_nonneg _).trans (coeff 0)
  have height_le : absLogHeight (fun a : P.support ↦ P.coeff a) ≤ (d + 1) ^ Fintype.card σ * H := by
    grw [absLogHeight_le_affineLogHeight, affineLogHeight_le_sum, ← Nat.cast_succ, ← Nat.cast_pow,
      ← card_support_le_pow_of_totalDegree_le degree]
    simpa using Finset.sum_le_card_nsmul P.support.attach _ H fun a _ ↦ coeff a
  obtain ⟨c, y, hc, hy⟩ := exists_integral_house_le fun a : P.support ↦ P.coeff a
  have y_mem (a : P.support) :
      y a ∈ houseBall F ((d + 1) ^ Fintype.card σ * H + logDegreeRootDiscr F) :=
    ⟨trivial,
      logHouse_le_of_house_le
        (by positivity [one_le_logDegreeRootDiscr F]) (by grw [(hy a).2, height_le])⟩
  obtain ⟨P', mem, eq⟩ := (image_map_smallPolysOver (algebraMap _ F)).ge <|
    mem_smallPolysOver_of_coeff_mem ((totalDegree_smul_le c P).trans degree) fun a ha ↦
      ⟨_, y_mem ⟨a, support_smul ha⟩, (hy _).1⟩
  exact ⟨c, P', hc, eq.trans (smul_eq_C_mul ..), mem⟩

end Size
