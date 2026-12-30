import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open IntermediateField ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F}

theorem exists_norm_sub_pow_pow_lt_one (c : Qb p) (h : ‖c‖ ≤ 1) : ∃ m : ℕ, ‖c - (c ^ m) ^ p‖ < 1 := by
  rcases h.eq_or_lt with e | lt
  · obtain ⟨ζ, ⟨n, hn, hζ⟩, o⟩ := ForallProSigmaSurfaceQuotients.l1_lift c e
    have z1 := ForallProSigmaSurfaceQuotients.l1_n1 (ForallProSigmaSurfaceQuotients.l1_ne hn) (by rw [← norm_pow, hζ, norm_one])
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := ζ) (((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hζ))
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (⟨c, h⟩ : unitBallValuationSubring₂ p) ⟨ζ, z1.le⟩ (p * m)
    have hq' : c ^ (p * m) - ζ ^ (p * m) = (c - ζ) * q := congrArg Subtype.val hq
    refine ⟨m, ?_⟩
    rw [pow_mul ζ, hm] at hq'
    rw [← pow_mul', show c - c ^ (p * m) = (c - ζ) - (c ^ (p * m) - ζ) by ring, hq']
    exact ForallProSigmaSurfaceQuotients.l1_sub o (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) o q.2)
  · exact ⟨1, ForallProSigmaSurfaceQuotients.l1_sub lt (by rw [pow_one, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) lt hp.out.ne_zero)⟩

variable (p v y) in
def isNormOneDenominator (q : F) : Prop := ∃ g : (unitBallValuationSubring₂ p)[X], g.Monic ∧ ∃ u ∈ integralPolynomialRing p y, v (u - 1) < 1 ∧ q = aeval y g * u

theorem mem_integralPolynomialRing_of_isNormOneDenominator {q : F} (h : isNormOneDenominator p v y q) : q ∈ integralPolynomialRing p y := by
  obtain ⟨g, -, u, hu, -, rfl⟩ := h
  exact mul_mem (mem_integralPolynomialRing_iff.2 ⟨g, rfl⟩) hu

theorem mem_adjoin_simple_of_mem_integralPolynomialRing {a : F} (h : a ∈ integralPolynomialRing p y) : a ∈ (Qb p)⟮y⟯ := mem_of_mem_integralPolynomialRing (p := p) _ (fun c _ => IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ y) h

theorem mem_algebra_adjoin_of_mem_integralPolynomialRing {a : F} (h : a ∈ integralPolynomialRing p y) : a ∈ Algebra.adjoin (Qb p) {y} := mem_of_mem_integralPolynomialRing (p := p) _ (fun c _ => Subalgebra.algebraMap_mem _ c) (Algebra.self_mem_adjoin_singleton _ y) h

variable (p y) in
abbrev dsA : Algebra (integralPolynomialRing p y) (Qb p)⟮y⟯ := ((integralPolynomialRing p y).subtype.codRestrict _ fun a => mem_adjoin_simple_of_mem_integralPolynomialRing a.2).toAlgebra

theorem exists_finset_mem_adjoin_subfield (r : (Qb p)⟮y⟯) : ∃ T : Finset (Qb p), ∀ k : Subfield (Qb p), (∀ c ∈ T, c ∈ k) → r.1 ∈ k⟮y⟯ := by
  classical
  obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 r.2
  have : ∀ (P : (Qb p)[X]) (k : Subfield (Qb p)), (∀ c ∈ P.coeffs, c ∈ k) → aeval y P ∈ k⟮y⟯ := fun P k h => by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    exact sum_mem fun i hi => mul_mem (IntermediateField.algebraMap_mem k⟮y⟯ ⟨_, h _ (coeff_mem_coeffs (mem_support_iff.1 hi))⟩) (pow_mem (mem_adjoin_simple_self _ y) _)
  exact ⟨P.coeffs ∪ Q.coeffs, fun k h => e ▸ div_mem (this P k fun c hc => h c (by simp [hc])) (this Q k fun c hc => h c (by simp [hc]))⟩

namespace dsC
variable (H : dsC v D L y)
include H
theorem p1 : v (p : F) < 1 := by rw [s0_nat H.hc]; exact Padic.norm_p_lt_one
theorem le : (Qb p)⟮y⟯ ≤ L := adjoin_simple_le_iff.2 H.sm.1.1
theorem abs_le_one_of_isIntegral_polynomialRing {a : F} (h : IsIntegral (integralPolynomialRing p y) a) : v a ≤ 1 := mem_valuationSubring_of_isIntegral_integralPolynomialRing (abvValuationSubring v H.hv) (fun c hc => (H.hc c).trans_le hc) H.sm.1.2.1 h
theorem vD {q : F} (h : isNormOneDenominator p v y q) : v q = 1 := by
  obtain ⟨g, hg, u, -, hu, rfl⟩ := h
  rw [map_mul, abv_aeval_eq_one_of_monic H.hv H.hc H.sm.1 g hg, abv_eq_one_of_abv_sub_one_lt_one H.hv hu, mul_one]
theorem smul (c : Qb p) (a : F) : v (c • a) = ‖c‖ * v a := by rw [Algebra.smul_def, map_mul, H.hc]
theorem isNormOneDenominator_mul {q r : F} (h : isNormOneDenominator p v y q) (h' : isNormOneDenominator p v y r) : isNormOneDenominator p v y (q * r) := by
  obtain ⟨g, hg, u, hu, u1, rfl⟩ := h
  obtain ⟨g', hg', u', hu', u1', rfl⟩ := h'
  refine ⟨g * g', hg.mul hg', u * u', mul_mem hu hu', ?_, by rw [map_mul]; ring⟩
  rw [show u * u' - 1 = (u - 1) * u' + (u' - 1) by ring]
  exact (H.hv _ _).trans_lt (max_lt (by rwa [map_mul, abv_eq_one_of_abv_sub_one_lt_one H.hv u1', mul_one]) u1')

theorem fsN (s : Set F) (hs : s.Finite) (h : s ⊆ L) : ∃ (N : Subfield F) (r : ℝ), s ⊆ N ∧ 0 ≤ r ∧ r < 1 ∧ ∀ a ∈ N, (∃ c, algebraMap (Qb p) F c ∈ N ∧ v a = ‖c‖) ∧ (v a < 1 → v a ≤ r) := by
  obtain ⟨N, ϖ, -, h1, h2, h3⟩ := H.sm.2.1 (hs.preimage (f := fun a : L => a.1) Subtype.val_injective.injOn).toFinset
  obtain ⟨r, r0, r1, hr⟩ := s0_disc (norm_nonneg ϖ)
  refine ⟨N, r, fun a ha => h1 ⟨a, h ha⟩ (by simpa using ha), r0, r1, fun a ha => ?_⟩
  by_cases a0 : a = 0
  · exact ⟨⟨0, by simp, by simp [a0]⟩, fun _ => by simpa [a0] using r0⟩
  obtain ⟨n, hn⟩ := (h3 a ha).1 a0
  exact ⟨⟨ϖ ^ n, by rw [map_zpow₀]; exact zpow_mem h2 n, by rw [hn, norm_zpow]⟩, hn ▸ hr n⟩

theorem nrm {a : F} (h : a ∈ L) : ∃ c : Qb p, v a = ‖c‖ := by
  obtain ⟨N, r, h1, -, -, h2⟩ := H.fsN {a} (Set.finite_singleton a) (by simpa using h)
  exact (h2 a (h1 rfl)).1.imp fun _ o => o.2

theorem nrm' {a : F} (h : a ∈ L) (a0 : a ≠ 0) : ∃ c : Qb p, c ≠ 0 ∧ v a = ‖c‖ ∧ v (c⁻¹ • a) = 1 := by
  obtain ⟨c, hc⟩ := H.nrm h
  have : ‖c‖ ≠ 0 := hc ▸ v.ne_zero a0
  exact ⟨c, by simpa using this, hc, by rw [H.smul, norm_inv, hc, inv_mul_cancel₀ this]⟩

theorem scale₃ {a : F} (h : a ∈ L) : ∃ c : Qb p, c ≠ 0 ∧ v (c • a) ≤ 1 := by
  by_cases a0 : a = 0
  · exact ⟨1, one_ne_zero, by simp [a0]⟩
  obtain ⟨c, c0, -, e⟩ := H.nrm' h a0
  exact ⟨c⁻¹, inv_ne_zero c0, e.le⟩

theorem isAlgebraic_integralPolynomialRing (a : F) : IsAlgebraic (integralPolynomialRing p y) a := by
  let _ := dsA p y
  have : IsScalarTower (integralPolynomialRing p y) (Qb p)⟮y⟯ F := .of_algebraMap_eq fun _ => rfl
  have k : ∀ P : (Qb p)[X], IsAlgebraic (integralPolynomialRing p y) (aeval y P) := fun P => by
    obtain ⟨c, c0, e⟩ := H.scale₃ (H.le (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ y (p := P))))
    rw [← map_smul] at e
    have h1 : IsAlgebraic (integralPolynomialRing p y) (aeval y (c • P)) := isAlgebraic_algebraMap (⟨_, aeval_mem_integralPolynomialRing_of_abv_le_one H.hv H.hc H.sm.1 _ e⟩ : integralPolynomialRing p y)
    have h2 : IsAlgebraic (integralPolynomialRing p y) (algebraMap _ F c⁻¹) := by
      rcases (unitBallValuationSubring₂ p).mem_or_inv_mem c with o | o
      · rw [map_inv₀]; exact (isAlgebraic_algebraMap (⟨_, algebraMap_mem_integralPolynomialRing ⟨c, o⟩⟩ : integralPolynomialRing p y)).inv
      · exact isAlgebraic_algebraMap (⟨_, algebraMap_mem_integralPolynomialRing ⟨_, o⟩⟩ : integralPolynomialRing p y)
    have := h2.mul h1
    rwa [← Algebra.smul_def, map_smul, inv_smul_smul₀ c0] at this
  have : Algebra.IsAlgebraic (integralPolynomialRing p y) (Qb p)⟮y⟯ := ⟨fun r => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 r.2
    refine (isAlgebraic_algebraMap_iff (algebraMap (Qb p)⟮y⟯ F).injective).1 ?_
    show IsAlgebraic _ r.1
    rw [e, div_eq_mul_inv]
    exact (k P).mul (k Q).inv⟩
  exact (H.alg.isAlgebraic a).restrictScalars _

theorem den {a : F} (h : a ∈ L) (a1 : v a ≤ 1) : ∃ q, isNormOneDenominator p v y q ∧ q * a ∈ dsB L y := by
  obtain ⟨d, d0, hd⟩ := (H.isAlgebraic_integralPolynomialRing a).exists_integral_multiple
  obtain ⟨P, hP⟩ := mem_integralPolynomialRing_iff.1 d.2
  rw [← aeval_map_algebraMap (Qb p)] at hP
  obtain ⟨c, c0, g, hg, u, hu, u1, e⟩ := exists_aeval_eq_smul_monic_mul_principalUnit H.hv H.hc H.sm.1 (P.map (algebraMap _ (Qb p))) (fun o => d0 (Subtype.ext (by rw [← hP, o, map_zero]; rfl)))
  have q : isNormOneDenominator p v y (aeval y g * u) := ⟨g, hg, u, hu, u1, rfl⟩
  have e2 : c⁻¹ • (d.1 * a) = aeval y g * u * a := by rw [← hP, e, smul_mul_assoc, inv_smul_smul₀ c0]
  exact ⟨_, q, e2 ▸ H.sat _ ⟨mul_mem (H.le (mem_adjoin_simple_of_mem_integralPolynomialRing d.2)) h, hd⟩ _ (by rwa [e2, map_mul, H.vD q, one_mul])⟩

open IntermediateField.algebraAdjoinAdjoin in
theorem trc (w : extendScalars H.le) (hw : w.1 ∈ dsB L y) : (Algebra.trace (Qb p)⟮y⟯ _ w).1 ∈ integralPolynomialRing p y := by
  have := H.fin H.le
  have h1 : IsIntegral (integralPolynomialRing p y) (Algebra.trace (Qb p)⟮y⟯ _ w).1 := by
    let _ := dsA p y
    have : IsScalarTower (integralPolynomialRing p y) (Qb p)⟮y⟯ F := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower (integralPolynomialRing p y) (extendScalars H.le) F := .of_algebraMap_eq fun _ => rfl
    have : IsIntegral (integralPolynomialRing p y) w := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (extendScalars H.le) F).injective).1 hw.2
    exact (Algebra.isIntegral_trace (L := (Qb p)⟮y⟯) this).algebraMap (B := F)
  generalize Algebra.trace (Qb p)⟮y⟯ _ w = t at h1
  have := (transcendental_chart_coordinate H.hv H.hc H.sm.1).uniqueFactorizationMonoid_adjoin
  have h2 : IsIntegral (Algebra.adjoin (Qb p) {y}) t.1 := isIntegral_of_subring_le (S := (Algebra.adjoin (Qb p) {y}).toSubring) (fun _ => mem_algebra_adjoin_of_mem_integralPolynomialRing) h1
  obtain ⟨⟨s, hs⟩, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (Qb p)⟮y⟯ F).injective).1 h2)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval _ y).le hs
  exact aeval_mem_integralPolynomialRing_of_abv_le_one H.hv H.hc H.sm.1 P (H.abs_le_one_of_isIntegral_polynomialRing h1)

theorem exists_common_denominator_linearMap (l : extendScalars H.le →ₗ[(Qb p)⟮y⟯] (Qb p)⟮y⟯) : ∃ c : Qb p, c ≠ 0 ∧ ∃ q, isNormOneDenominator p v y q ∧ ∀ b : extendScalars H.le, b.1 ∈ dsB L y → c • (q * (l b).1) ∈ integralPolynomialRing p y := by
  have := H.fin H.le
  have : CharZero (Qb p)⟮y⟯ := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨β, rfl⟩ := ((Algebra.traceForm (Qb p)⟮y⟯ (extendScalars H.le)).toDual (traceForm_nondegenerate _ _)).surjective l
  obtain ⟨c, c0, hc⟩ := H.scale₃ (a := β.1) β.2
  obtain ⟨q, hq, h⟩ := H.den (L.smul_mem (y := β.1) β.2) hc
  refine ⟨c, c0, q, hq, fun b hb => ?_⟩
  have := H.trc ((c • (⟨q, mem_adjoin_simple_of_mem_integralPolynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator hq)⟩ : (Qb p)⟮y⟯)) • (β * b)) (by
    convert mul_mem h hb using 1
    show (c • q) * (β.1 * b.1) = _
    simp only [Algebra.smul_def]; ring)
  rw [map_smul] at this
  rw [← smul_mul_assoc]
  exact this

theorem exists_bound_linearMap_extendScalars (l : extendScalars H.le →ₗ[(Qb p)⟮y⟯] (Qb p)⟮y⟯) : ∃ C, ∀ z : extendScalars H.le, v (l z).1 ≤ C * v z.1 := by
  obtain ⟨c, c0, q, hq, h⟩ := H.exists_common_denominator_linearMap l
  refine ⟨‖c‖⁻¹, fun z => ?_⟩
  by_cases z0 : z = 0
  · simp [z0]
  obtain ⟨d, d0, e, e1⟩ := H.nrm' (a := z.1) z.2 (by simpa using z0)
  obtain ⟨r, hr, h'⟩ := H.den (L.smul_mem (y := z.1) z.2) e1.le
  have := H.abs_le_one_of_isIntegral_polynomialRing (mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 (h ((d⁻¹ • (⟨r, mem_adjoin_simple_of_mem_integralPolynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator hr)⟩ : (Qb p)⟮y⟯)) • z) (by
    convert h' using 1
    show (d⁻¹ • r) * z.1 = _
    simp only [Algebra.smul_def]; ring))).2
  rw [l.map_smul] at this
  change v (c • (q * (d⁻¹ • r * (l z).1))) ≤ 1 at this
  rw [H.smul, map_mul, map_mul, H.smul, H.vD hq, H.vD hr, norm_inv, one_mul, mul_one, ← le_inv_mul_iff₀ (norm_pos_iff.2 c0), inv_mul_le_iff₀ (norm_pos_iff.2 d0)] at this
  rwa [e, mul_comm, ← mul_one ‖c‖⁻¹]

theorem spn (k : Subfield (Qb p)) (hk : ∀ a ∈ k⟮y⟯, ∃ c ∈ k, v a = ‖c‖) (r : F) (hr : r ∈ k⟮y⟯) (r1 : v r ≤ 1) :
    ∃ b : Fin p → F, (∀ i, b i ∈ k⟮y⟯ ∧ v (b i) ≤ 1) ∧ v (r - ∑ i, y ^ i.1 * b i ^ p) < 1 := by
  classical
  have y1 := H.sm.1.2.1
  have pw : ∀ (a : F) (n : ℕ), v a ≤ 1 → v (a ^ n) ≤ 1 := fun a n ha => by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) ha
  have k1 : ∀ P : k[X], v (aeval y P) ≤ 1 → ∃ b : Fin p → F, (∀ i, b i ∈ k⟮y⟯ ∧ v (b i) ≤ 1) ∧ v (aeval y P - ∑ i, y ^ i.1 * b i ^ p) < 1 := fun P hP => by
    have h1 := norm_coeff_le_one_of_abv_aeval_le_one H.hv H.hc H.sm.1 (P.map (algebraMap k _)) (by rwa [aeval_map_algebraMap])
    rw [aeval_eq_sum_range]
    refine Finset.sum_induction _ (fun r => ∃ b : Fin p → F, (∀ i, b i ∈ k⟮y⟯ ∧ v (b i) ≤ 1) ∧ v (r - ∑ i, y ^ i.1 * b i ^ p) < 1) ?_ ⟨0, by simp, by simp [hp.out.ne_zero]⟩ fun l _ => ?_
    · rintro r s ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
      refine ⟨a + b, fun i => ⟨add_mem (a1 i).1 (b1 i).1, (H.hv _ _).trans (max_le (a1 i).2 (b1 i).2)⟩, ?_⟩
      rw [show r + s - ∑ i : Fin p, y ^ i.1 * (a + b) i ^ p = (r - ∑ i, y ^ i.1 * a i ^ p) + (s - ∑ i, y ^ i.1 * b i ^ p) - ∑ i : Fin p, y ^ i.1 * ((a i + b i) ^ p - a i ^ p - b i ^ p) by
        simp only [mul_sub, Finset.sum_sub_distrib, Pi.add_apply]; ring]
      refine (s0_sub H.hv _ _).trans_lt (max_lt ((H.hv _ _).trans_lt (max_lt a2 b2)) (valuation_sum_lt H.hv _ _ one_pos fun i _ => ?_))
      rw [map_mul]
      refine mul_lt_one_of_nonneg_of_lt_one_right (pw _ _ y1) (v.nonneg _) ((s0_add_pow H.hv _ _ (r := 1) (pow_le_one₀ (v.nonneg _) (a1 i).2) (pow_le_one₀ (v.nonneg _) (b1 i).2)).trans_lt ?_)
      rw [one_mul]; exact H.p1
    · have h2 := h1 l
      rw [coeff_map] at h2
      obtain ⟨m, hm⟩ := exists_norm_sub_pow_pow_lt_one _ h2
      refine ⟨Pi.single ⟨l % p, Nat.mod_lt _ hp.out.pos⟩ (algebraMap k F (P.coeff l) ^ m * y ^ (l / p)), fun i => ?_, ?_⟩
      · rw [Pi.single_apply]; split_ifs
        · refine ⟨mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (pow_mem (mem_adjoin_simple_self _ y) _), ?_⟩
          rw [map_mul]; exact mul_le_one₀ (pw _ _ ((H.hc _).trans_le h2)) (v.nonneg _) (pw _ _ y1)
        · simp
      · rw [Finset.sum_eq_single ⟨l % p, Nat.mod_lt _ hp.out.pos⟩ (fun i _ o => by simp [o, hp.out.ne_zero]) (by simp), Pi.single_eq_same, mul_pow, ← pow_mul y, mul_left_comm, ← pow_add,
          Nat.mod_add_div', Algebra.smul_def, ← sub_mul, map_mul]
        rw [← H.hc, map_sub, map_pow, map_pow] at hm
        exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) hm (pw _ _ y1)
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hr
  by_cases q0 : aeval y Q = 0
  · exact ⟨0, by simp, by simp [q0, hp.out.ne_zero]⟩
  have am : ∀ Q : k[X], aeval y Q ∈ k⟮y⟯ := fun Q => algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ y)
  obtain ⟨c, hc, e⟩ := hk _ (am Q)
  have c0 : ‖c‖ ≠ 0 := e ▸ v.ne_zero q0
  obtain ⟨d, hd⟩ : ∃ d : k, v (aeval y (C d * Q)) = 1 := ⟨⟨c⁻¹, inv_mem hc⟩, by
    rw [map_mul, aeval_C, map_mul, e]; exact (congrArg (· * ‖c‖) (H.hc c⁻¹)).trans (by simp [c0])⟩
  have d0 : aeval y (C d * Q) ≠ 0 := fun o => by simp [o] at hd
  have e1 : aeval y (C d * P * (C d * Q) ^ (p - 1)) = aeval y P / aeval y Q * aeval y (C d * Q) ^ p := by
    rw [← mul_pow_sub_one hp.out.ne_zero (aeval y (C d * Q)), map_mul, map_pow, ← mul_assoc, map_mul, map_mul]
    congr 1; field_simp
  obtain ⟨b, b1, b2⟩ := k1 _ (by rw [e1, map_mul, map_pow, hd]; simpa using r1)
  refine ⟨fun i => b i / aeval y (C d * Q), fun i => ⟨div_mem (b1 i).1 (am _), by rw [map_div₀, hd, div_one]; exact (b1 i).2⟩, ?_⟩
  rw [e1] at b2
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  rw [sub_div' (pow_ne_zero _ d0), map_div₀, map_pow, hd, one_pow, div_one]
  exact b2

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_orthonormal_basis_extendScalars : ∃ (n : ℕ) (e : Module.Basis (Fin n) (Qb p)⟮y⟯ (extendScalars H.le)), (∀ j, v (e j).1 ≤ 1) ∧ ∀ z j, v (e.repr z j).1 ≤ v z.1 := by
  have := H.fin H.le
  let b := Module.finBasis (Qb p)⟮y⟯ (extendScalars H.le)
  choose T hT using exists_finset_mem_adjoin_subfield (p := p) (y := y)
  obtain ⟨N, r, hN, r0, r1, h⟩ := H.fsN (insert y ((Set.range fun i => (b i).1) ∪ algebraMap (Qb p) F '' ((⋃ k, T (b.repr 1 k)) ∪ ⋃ i, ⋃ j, ⋃ k, T (b.repr (b i * b j) k))))
    (((Set.finite_range _).union (((Set.finite_iUnion fun _ => Finset.finite_toSet _).union (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Finset.finite_toSet _)).image _)).insert _) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨c, -, rfl⟩)
      exacts [H.sm.1.1, (b i).2, L.algebraMap_mem c])
  let k := N.comap (algebraMap (Qb p) F)
  have kN : ∀ a ∈ k⟮y⟯, a ∈ N := fun a ha => (adjoin_le_subfield k {y} (K := N) (by rintro _ ⟨c, rfl⟩; exact c.2) (Set.singleton_subset_iff.2 (hN (.inl rfl)))) ha
  have kF : ∀ a ∈ k⟮y⟯, a ∈ (Qb p)⟮y⟯ := fun a ha => (adjoin_le_subfield k {y} (K := (Qb p)⟮y⟯.toSubfield) (by rintro _ ⟨c, rfl⟩; exact IntermediateField.algebraMap_mem (Qb p)⟮y⟯ c.1)
    (Set.singleton_subset_iff.2 (mem_adjoin_simple_self _ y))) ha
  let N1 := k⟮y⟯.toSubfield.comap (algebraMap (Qb p)⟮y⟯ F)
  let E := dsE b N1.toSubring (fun l => hT _ k fun c hc => hN (.inr (.inr ⟨c, .inl (Set.mem_iUnion.2 ⟨l, hc⟩), rfl⟩))) fun i j l =>
    hT _ k fun c hc => hN (.inr (.inr ⟨c, .inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨l, hc⟩⟩⟩), rfl⟩))
  have EN : ∀ z ∈ E, z.1 ∈ N := fun z hz => by
    rw [← b.sum_repr z, AddSubmonoidClass.coe_finsetSum]
    exact sum_mem fun i _ => mul_mem (kN _ (hz i)) (hN (.inr (.inl ⟨i, rfl⟩)))
  refine ⟨_, exists_orthonormal_basis_abv (p := p) (v := v.comp (algebraMap (extendScalars H.le) F).injective) (fun a b => H.hv a.1 b.1) b N1 E (fun _ => Iff.rfl) H.exists_bound_linearMap_extendScalars (fun z hz => ?_) r0 r1 (fun z hz => (h _ (EN z hz)).2)
    H.p1 ⟨y, H.sm.1.1⟩ H.sm.1.2.1 (fun a j => ?_) fun c hc c1 => ?_⟩
  · obtain ⟨c, hc, e⟩ := (h _ (EN z hz)).1
    exact ⟨algebraMap _ _ c, IntermediateField.algebraMap_mem k⟮y⟯ ⟨c, hc⟩, e.trans (H.hc c).symm⟩
  · have := s0_one H.hv H.p1 L.toSubfield H.sm.1.1 H.sm.1.2.1 H.sm.1.2.2 (fun i => (a i).1) (fun i => (a i).2) j
    refine this.trans_eq (congrArg v ?_)
    show _ = algebraMap (extendScalars H.le) F _
    simp only [map_sum, map_mul, map_pow]; rfl
  · obtain ⟨a, a1, a2⟩ := H.spn k (fun a ha => (h _ (kN a ha)).1) c.1 hc c1
    exact ⟨fun i => ⟨a i, kF _ (a1 i).1⟩, a1, lt_of_eq_of_lt (congrArg v (by
      show algebraMap (extendScalars H.le) F (algebraMap _ _ c - _) = _
      simp only [map_sub, map_sum, map_mul, map_pow]; rfl)) a2⟩

theorem exists_finite_model_of_chart : ∃ (n : ℕ) (f : Fin n → F) (q : F), (∀ j, f j ∈ dsB L y) ∧ isNormOneDenominator p v y q ∧ ∀ b ∈ dsB L y, ∃ r : Fin n → F, (∀ j, r j ∈ integralPolynomialRing p y) ∧ q * b = ∑ j, r j * f j := by
  classical
  obtain ⟨n, e, e1, e2⟩ := H.exists_orthonormal_basis_extendScalars
  choose q hq h using fun j => H.den (a := (e j).1) (e j).2 (e1 j)
  choose c c0 s hs h' using fun j => H.exists_common_denominator_linearMap (e.coord j)
  refine ⟨n, fun j => q j * e j, ∏ j, q j * s j, h, Finset.prod_induction _ _ (fun _ _ => H.isNormOneDenominator_mul) ⟨1, monic_one, 1, one_mem _, by simp, by simp⟩ fun j _ => H.isNormOneDenominator_mul (hq j) (hs j), fun b hb => ?_⟩
  refine ⟨fun j => (∏ i ∈ Finset.univ.erase j, q i * s i) * (s j * (e.repr ⟨b, hb.1⟩ j).1), fun j => mul_mem (prod_mem fun i _ => mem_integralPolynomialRing_of_isNormOneDenominator (H.isNormOneDenominator_mul (hq i) (hs i))) ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (Algebra.adjoin_singleton_eq_range_aeval _ y).le (Subalgebra.smul_mem _ (mem_algebra_adjoin_of_mem_integralPolynomialRing (h' j ⟨b, hb.1⟩ hb)) (c j)⁻¹)
    rw [inv_smul_smul₀ (c0 j)] at hP
    change aeval y P = s j * (e.repr ⟨b, hb.1⟩ j).1 at hP
    rw [← hP]
    refine aeval_mem_integralPolynomialRing_of_abv_le_one H.hv H.hc H.sm.1 P ?_
    rw [hP, map_mul, H.vD (hs j), one_mul]
    exact (e2 _ _).trans (H.abs_le_one_of_isIntegral_polynomialRing hb.2)
  · have := congrArg Subtype.val (e.sum_repr ⟨b, hb.1⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at this
    refine (congrArg _ this.symm).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    show _ * ((e.repr ⟨b, hb.1⟩ j).1 * (e j).1) = _
    ring
end dsC
end ProPGrothendieck.CurveTowers.G
