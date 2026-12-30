import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K ProPGrothendieck.CurveTowers.C Filter
open AbsoluteGrothendieck.L0 (Qb)
section
variable {A E : Type} [CommRing A] [Field E] {w : AbsoluteValue E ℝ} (na : IsNonarchimedean w) {π : A →+* E} (h1 : ∀ a, w (π a) ≤ 1) {y : E}
include na
theorem d0_lt (y1 : w y ≤ 1) {g : A[X]} (h : ∀ i, w (π (g.coeff i)) < 1) : w (g.eval₂ π y) < 1 := by
  rw [eval₂_eq_sum_range]; exact abv_sum_lt_one_of_forall_lt_one na fun i _ => abv_mul_lt_of_lt_of_le_one (h i) (pow_mem (show y ∈ abvIntegerSubring na from y1) i)
include h1
theorem d0_le (y1 : w y ≤ 1) (g : A[X]) : w (g.eval₂ π y) ≤ 1 := by
  rw [eval₂_eq_sum_range]; exact (abvIntegerSubring na).sum_mem fun i _ => mul_mem (h1 _) (pow_mem (show y ∈ abvIntegerSubring na from y1) i)
theorem abs_eval_eq_one_of_bezout_mod_maximal (y1 : w y ≤ 1) {g Q α β : A[X]} (h : ∀ i, w (π ((α * g + β * Q - 1).coeff i)) < 1) (q : w (Q.eval₂ π y) < 1) : w (g.eval₂ π y) = 1 := (d0_le na h1 y1 g).eq_of_not_lt fun o => by
  have := abv_sub_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na (abv_mul_lt_of_lt_of_le_one o (d0_le na h1 y1 α)) (abv_mul_lt_of_lt_of_le_one q (d0_le na h1 y1 β))) (d0_lt na y1 h)
  simp [mul_comm] at this
theorem d0_nr {x : E} (y1 : w y ≤ 1) (e : w (y - x) < 1) (g : A[X]) : w (g.eval₂ π y - g.eval₂ π x) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  exact abv_sum_lt_one_of_forall_lt_one na fun i _ => by rw [← mul_sub, mul_comm]; exact abv_mul_lt_of_lt_of_le_one ((abv_pow_sub_pow_le_abv_sub na y1 (et_int na e y1) i).trans_lt e) (h1 _)
theorem abs_le_one_of_monic_root {g : A[X]} (m : g.Monic) (e : g.eval₂ π y = 0) : w y ≤ 1 := not_lt.1 fun o => by
  rw [m.as_sum, eval₂_add, eval₂_finsetSum, eval₂_X_pow, add_eq_zero_iff_neg_eq] at e
  have := valuation_sum_lt na (Finset.range g.natDegree) (fun i => (C (g.coeff i) * X ^ i).eval₂ π y) (pow_pos (one_pos.trans o) g.natDegree) fun i m => by
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) (h1 _)).trans_lt (pow_lt_pow_right₀ o (Finset.mem_range.1 m))
  rw [← e] at this
  simp at this
end
theorem d0_qr {F : Type} [Field F] {v : AbsoluteValue F ℝ} {hv : IsNonarchimedean v} {N : Subfield F} {z : abvIntegerSubring hv} {f : (subfieldValuationIntegers hv N)[X]} (h0 : aeval z f = 0) (h1 : ¬ v (aeval z (derivative f)).1 < 1) :
    ∃ Q h : (subfieldValuationIntegers hv N)[X], Q.Monic ∧ Q.natDegree ≠ 0 ∧ (∀ i, v ((f - Q * h).coeff i).1 < 1) ∧ v (aeval z h).1 = 1 ∧ ∀ g : (subfieldValuationIntegers hv N)[X], v (aeval z g).1 = 1 → ∃ α β, ∀ i, v ((α * g + β * Q - 1).coeff i).1 < 1 := by
  obtain ⟨κ, _, ρ, hρ⟩ := sl_res hv
  have i := (d0_sep hρ ⟨f, h0, h1⟩).isIntegral
  have sm (g : (subfieldValuationIntegers hv N)[X]) (e : g.map (d0s hρ N) = 0) i : v (g.coeff i).1 < 1 := (hρ _).1 (by
    have := congrArg (fun P => (coeff P i).1) e
    simp only [coeff_map] at this
    exact this)
  obtain ⟨Q, q1, q2, q3⟩ := lifts_and_natDegree_eq_and_monic (map_surjective _ (senTheory_map_surjective hρ) _) (minpoly.monic i)
  obtain ⟨f2, e⟩ := minpoly.dvd (slk hρ N) (ρ z) (p := f.map (d0s hρ N)) (by rw [d0_key, h0, map_zero])
  obtain ⟨h, rfl⟩ := map_surjective _ (senTheory_map_surjective hρ) f2
  refine ⟨Q, h, q3, q2 ▸ (minpoly.natDegree_pos i).ne', sm _ (by simp [q1, e]), (aeval z h).2.eq_of_not_lt fun c => h1 ?_, fun g o => ?_⟩
  · rw [← hρ, ← d0_key hρ] at c ⊢
    rw [← derivative_map, e, derivative_mul]
    simp [c]
  obtain ⟨β, α, k⟩ := (minpoly.irreducible i).coprime_iff_not_dvd.2 fun d : _ ∣ g.map (d0s hρ N) => by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero d (minpoly.aeval _ _)
    rw [d0_key, hρ] at this
    exact this.ne o
  obtain ⟨α, rfl⟩ := map_surjective _ (senTheory_map_surjective hρ) α
  obtain ⟨β, rfl⟩ := map_surjective _ (senTheory_map_surjective hρ) β
  exact ⟨α, β, sm _ (by simp [q1, ← k, add_comm])⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem isNonarchimedean_padicAlgClosure : IsNonarchimedean (NormedField.toAbsoluteValue (Qb p)) := IsUltrametricDist.norm_add_le_max
variable (p) in
def d0C : integralElementsSubring₂ (isNonarchimedean_padicAlgClosure (p := p)) →+* integralSeriesOverFiniteExtensions p := (PowerSeries.C.comp (Subring.subtype _)).codRestrict _ fun c =>
  ⟨⟨ℚ_[p]⟮c.1⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), fun n => by
    rw [RingHom.comp_apply, PowerSeries.coeff_C]; split_ifs; exacts [mem_adjoin_simple_self _ _, zero_mem _]⟩, fun n => by
    rw [RingHom.comp_apply, PowerSeries.coeff_C]; split_ifs; exacts [c.2, by simp]⟩
variable (p) in
def distinguishedSeries : integralSeriesOverFiniteExtensions p := ⟨PowerSeries.X, ⟨⊥, inferInstance, fun n => by rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩, fun n => by rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩
variable (p) in
def seriesEvaluation : integralSeriesOverFiniteExtensions p →+* Qb p := PowerSeries.constantCoeff.comp (integralSeriesOverFiniteExtensions p).subtype
theorem d0_cl (a : integralSeriesOverFiniteExtensions p) : ‖seriesEvaluation p a‖ ≤ integralSeriesGaussNorm p a := by simpa [seriesEvaluation] using norm_coeff_le_integralSeriesGaussNorm a 0
theorem d0_cC (c) : seriesEvaluation p (d0C p c) = c := PowerSeries.constantCoeff_C _
theorem seriesEvaluation_distinguishedSeries : seriesEvaluation p (distinguishedSeries p) = 0 := PowerSeries.constantCoeff_X
theorem isUnit_of_norm_seriesEvaluation_eq_one {a : integralSeriesOverFiniteExtensions p} (h : ‖seriesEvaluation p a‖ = 1) : IsUnit a := integralSeries_isUnit_of_norm_coeff_zero a (by simpa [seriesEvaluation] using h)
theorem integralSeriesGaussNorm_const (c) : integralSeriesGaussNorm p (d0C p c) = ‖c.1‖ := le_antisymm (integralSeriesGaussNorm_le_of_norm_coeff_le fun n => by
  rw [show (d0C p c).1 = PowerSeries.C c.1 from rfl, PowerSeries.coeff_C]; split_ifs <;> simp) (d0_cC c ▸ d0_cl _)
variable (p) in
theorem d0_E : ∃ (E : Type) (_ : Field E) (_ : Algebra (Qb p) E) (w : AbsoluteValue E ℝ) (j : integralSeriesOverFiniteExtensions p →+* E), IsNonarchimedean w ∧ Function.Injective j ∧ (∀ a, w (j a) = integralSeriesGaussNorm p a) ∧
    (∀ c, algebraMap _ E c.1 = j (d0C p c)) ∧ ∀ c, w (algebraMap (Qb p) E c) = ‖c‖ := by
  let E := FractionRing (integralSeriesOverFiniteExtensions p)
  have ji := IsFractionRing.injective (integralSeriesOverFiniteExtensions p) E
  have su (a : Qb p) : ∃ b c : integralElementsSubring₂ (isNonarchimedean_padicAlgClosure (p := p)), a = algebraMap _ _ b / algebraMap _ _ c := by
    rcases le_total ‖a‖ 1 with o | o
    · exact ⟨⟨a, o⟩, 1, (div_one a).symm⟩
    · exact ⟨1, ⟨a⁻¹, (norm_inv a).trans_le (inv_le_one_of_one_le₀ o)⟩, by rw [map_one, one_div]; exact (inv_inv a).symm⟩
  have := IsFractionRing.of_field _ _ su
  have fi : Function.Injective ((algebraMap (integralSeriesOverFiniteExtensions p) E).comp (d0C p)) := ji.comp fun a b e => Subtype.ext ((d0_cC a).symm.trans ((congrArg (seriesEvaluation p) e).trans (d0_cC b)))
  obtain ⟨w₀, e₀⟩ := CurveTowers.T.B.h1_val _ (isNonarchimedean_integralSeriesGaussNorm (p := p))
  obtain ⟨w, ew⟩ : ∃ w : Valuation E NNReal, ∀ a, w (algebraMap _ E a) = w₀ a :=
    ⟨w₀.extendToLocalization (S := nonZeroDivisors _) (fun a m o => nonZeroDivisors.ne_zero m ((integralSeriesGaussNorm p).eq_zero.1 (by rw [← e₀, (w₀.mem_supp_iff a).1 o]; rfl))) E, fun a => Valuation.extendToLocalization_apply_map_apply ..⟩
  have na a b : (w (a + b) : ℝ) ≤ max (w a : ℝ) (w b) := by exact_mod_cast w.map_add a b
  let w' : AbsoluteValue E ℝ := ⟨⟨fun a => w a, by simp⟩, by simp, by simp, fun a b => (na a b).trans (max_le_add_of_nonneg (w a).2 (w b).2)⟩
  have e a : w' (algebraMap _ E a) = integralSeriesGaussNorm p a := (congrArg _ (ew a)).trans (e₀ a)
  have al := IsFractionRing.lift_algebraMap (K := Qb p) fi
  refine ⟨E, inferInstance, (IsFractionRing.lift fi).toAlgebra, w', algebraMap _ _, na, ji, e, al, fun c => ?_⟩
  obtain ⟨a, b, rfl⟩ := su c
  show w' (IsFractionRing.lift fi _) = _
  rw [map_div₀, map_div₀, al, al, norm_div]
  exact congrArg₂ _ ((e _).trans (integralSeriesGaussNorm_const a)) ((e _).trans (integralSeriesGaussNorm_const b))
theorem hensel_exists_series_root_of_simple_root {f : (integralSeriesOverFiniteExtensions p)[X]} (m : f.Monic) {y : Qb p} (y1 : ‖y‖ ≤ 1) (e : f.eval₂ (seriesEvaluation p) y = 0) (u : ‖f.derivative.eval₂ (seriesEvaluation p) y‖ = 1) : ∃ Y, f.eval Y = 0 ∧ seriesEvaluation p Y = y := by
  choose K k1 k2 using fun a : integralSeriesOverFiniteExtensions p => a.2.1
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y)
  have := finiteDimensional_iSup_of_finset (t := K) (s := f.coeffs)
  let K' := (⨆ a ∈ f.coeffs, K a) ⊔ ℚ_[p]⟮y⟯
  let R : Subring (Qb p) := K'.toSubring ⊓ integralElementsSubring₂ isNonarchimedean_padicAlgClosure
  let μ : PowerSeries R →+* integralSeriesOverFiniteExtensions p := (PowerSeries.map R.subtype).codRestrict _ fun Y => ⟨⟨K', inferInstance, fun n => (PowerSeries.coeff n Y).2.1⟩, fun n => (PowerSeries.coeff n Y).2.2⟩
  obtain ⟨g, g1, -, g2⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range (f := μ) f).2 fun a o => ⟨.mk fun n => ⟨PowerSeries.coeff n a.1,
    le_sup_left (b := ℚ_[p]⟮y⟯) (le_iSup₂_of_le (f := fun a _ => K a) a o le_rfl (k2 a n)), a.2.2 n⟩, Subtype.ext (PowerSeries.ext fun n => (PowerSeries.coeff_map _ _ _).trans (by simp))⟩) m
  rw [← g1] at e u ⊢
  let x : R := ⟨y, le_sup_right (a := ⨆ a ∈ f.coeffs, K a) (mem_adjoin_simple_self _ y), y1⟩
  have cm a : seriesEvaluation p (μ a) = (PowerSeries.constantCoeff a).1 := rfl
  have ev (q : (PowerSeries R)[X]) : (PowerSeries.constantCoeff (q.eval (PowerSeries.C x))).1 = (q.map μ).eval₂ (seriesEvaluation p) y := by
    rw [← cm, eval₂_map, ← RingHom.comp_apply, ← eval₂_at_apply, RingHom.comp_apply, cm, PowerSeries.constantCoeff_C]
  obtain ⟨a, ha, k⟩ := HenselianRing.is_henselian (I := .span {PowerSeries.X}) g g2 (PowerSeries.C x) (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 (Subtype.ext ((ev g).trans e))))
    (IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [derivative_map, ← ev] at u
      generalize PowerSeries.constantCoeff (g.derivative.eval (PowerSeries.C x)) = t at u
      exact IsUnit.of_mul_eq_one (⟨t.1⁻¹, K'.inv_mem t.2.1, (norm_inv _).trans_le (by rw [u, inv_one])⟩ : R) (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (u ▸ one_ne_zero)))))))
  refine ⟨μ a, by rw [eval_map, eval₂_at_apply, ha.eq_zero, map_zero], ?_⟩
  have := PowerSeries.X_dvd_iff.1 (Ideal.mem_span_singleton.1 k)
  rw [map_sub, sub_eq_zero, PowerSeries.constantCoeff_C] at this
  rw [cm, this]
theorem exists_root_norm_sub_lt_one_of_monic {g : (Qb p)[X]} (m : g.Monic) {y : Qb p} (h : ‖g.eval y‖ < 1) : ∃ x, g.eval x = 0 ∧ ‖y - x‖ < 1 := by
  by_contra! n
  rw [(IsAlgClosed.splits g).eq_prod_roots_of_monic m, eval_multiset_prod] at h
  refine h.not_ge (Multiset.prod_induction (fun x => 1 ≤ ‖x‖) _ (fun x y s t => by simpa using one_le_mul_of_one_le_of_one_le s t) (by simp) ?_)
  simp only [Multiset.mem_map]
  rintro _ ⟨_, ⟨r, o, rfl⟩, rfl⟩
  simpa using n r (isRoot_of_mem_roots o)
end ProPGrothendieck.SO.G
