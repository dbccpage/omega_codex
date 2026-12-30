import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.Orbits
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def levelDisplacementBound (H : Subgroup (padicInertiaSubgroup p)) (g : padicInertiaSubgroup p → ℤ_[p]) (γ : padicInertiaSubgroup p) (m : ℕ)
    (t : ℝ) : Prop :=
  ∀ x, isIntegralOverBase x → isFixedAtHomLevel H g (m + 1) x → ‖(γ ^ p ^ m) • x - x‖ ≤ t * ‖x‖

theorem isFixedAtHomLevel_sub {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]} {m : ℕ} {a b : ℂ_[p]}
    (ha : isFixedAtHomLevel H g m a) (hb : isFixedAtHomLevel H g m b) : isFixedAtHomLevel H g m (a - b) :=
  fun τ hτ hd => by rw [inertia_smul_sub_padicComplex, ha τ hτ hd, hb τ hτ hd]

theorem isFixedAtHomLevel_one {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]} {m : ℕ} :
    isFixedAtHomLevel H g m 1 := fun τ _ _ => inertia_smul_one_padicComplex τ

theorem isFixedAtHomLevel_mono {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]} {m : ℕ} {a : ℂ_[p]}
    (ha : isFixedAtHomLevel H g m a) : isFixedAtHomLevel H g (m + 1) a :=
  fun τ hτ hd => ha τ hτ (dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) hd)

section Lev

variable {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]}
  (hadd : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) {γ : padicInertiaSubgroup p} (hγ : γ ∈ H) (hg : g γ = 1)
include hadd hγ hg

theorem galoisSubgroupOrbit_pow {m : ℕ} {y : ℂ_[p]} (hy : isFixedAtHomLevel H g (m + 1) y) {τ : padicInertiaSubgroup p}
    (hτ : τ ∈ H) (hd : (p : ℤ_[p]) ^ m ∣ g τ) : ∃ j < p, τ • y = (γ ^ p ^ m) ^ j • y := by
  obtain ⟨j, hj, h, hh, hdh, rfl⟩ := exists_level_subgroup_decomposition hadd hγ hg hτ hd
  exact ⟨j, hj, by rw [inertia_mul_smul_padicComplex, hy h hh hdh]⟩

theorem fix_p2 {m : ℕ} {y : ℂ_[p]} (hy : isFixedAtHomLevel H g (m + 2) y) (N : ℕ) :
    ((γ ^ p ^ m) ^ (p ^ 2 * N)) • y = y := by
  apply hy _ (H.pow_mem (H.pow_mem hγ _) _)
  rw [hom_pow_prime_pow_pow_eq_mul hadd hγ hg]
  exact ⟨(N : ℤ_[p]), by push_cast; ring⟩

theorem norm_smul_sub_le_rpow_of_levelDisplacementBound {m : ℕ} {t : ℝ} (hB : levelDisplacementBound H g γ m t) (ht0 : 0 ≤ t)
    {y : ℂ_[p]} (hy : isIntegralOverBase y) (hfy : isFixedAtHomLevel H g (m + 2) y) :
    ‖(γ ^ p ^ m) • y - y‖ ≤ t ^ ((p : ℝ)⁻¹) * ‖y‖ := by
  classical
  have huH : γ ^ p ^ m ∈ H := H.pow_mem hγ _
  by_cases hy0 : y = 0
  · rw [hy0, inertia_smul_zero_padicComplex, sub_zero, norm_zero, mul_zero]
  set K := homLevelSubgroup hadd (m + 1) with hK
  set S := (galoisSubgroupOrbit_finite K hy).toFinset with hSdef
  have hS : ∀ z, z ∈ S ↔ ∃ τ ∈ K, τ • y = z := fun z => by
    rw [hSdef, Set.Finite.mem_toFinset]; rfl
  set P := ∏ z ∈ S, (X - C z) with hP
  have hSpow : ∀ z ∈ S, ∃ j < p, z = ((γ ^ p ^ m) ^ p) ^ j • y := by
    intro z hz
    obtain ⟨τ, hτ, rfl⟩ := (hS z).1 hz
    obtain ⟨j, hj, h⟩ := galoisSubgroupOrbit_pow hadd hγ hg (m := m + 1) hfy hτ.1 hτ.2
    refine ⟨j, hj, ?_⟩
    rw [h, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ, mul_assoc]
  have hcard : S.card ≤ p := by
    calc S.card ≤ ((Finset.range p).image fun j => ((γ ^ p ^ m) ^ p) ^ j • y).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨j, hj, rfl⟩ := hSpow z hz
          exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
      _ ≤ (Finset.range p).card := Finset.card_image_le
      _ = p := Finset.card_range p
  have hyS : y ∈ S := (hS y).2 ⟨1, K.one_mem, inertia_one_smul_padicComplex y⟩
  have hnorm : ∀ z ∈ S, ‖z‖ = ‖y‖ := by
    intro z hz
    obtain ⟨τ, -, rfl⟩ := (hS z).1 hz
    exact norm_inertia_smul_padicComplex τ y
  have hcoef := norm_coeff_prod_X_sub_C_mul_pow_le S ‖y‖ (norm_nonneg _) (fun z hz => (hnorm z hz).le)
  have hcfix : ∀ j, isFixedAtHomLevel H g (m + 1) (P.coeff j) := fun j =>
    (isFixedAtHomLevel_iff hadd).2 fun τ hτ => smul_coeff_orbit_polynomial hS hτ j
  have hcalg : ∀ j, isIntegralOverBase (P.coeff j) := fun j => isIntegralOverBase_coeff_orbit_polynomial hS hy j
  set φ : ℂ_[p] →+* ℂ_[p] := (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.inertiaAlgHom (γ ^ p ^ m) : ℂ_[p] →+* ℂ_[p]) with hφ
  have hE1 : (P.map φ).eval y = ∏ z ∈ S, (y - (γ ^ p ^ m) • z) := by
    rw [hP, Polynomial.map_prod, eval_prod]
    refine Finset.prod_congr rfl fun z _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C]
    rfl
  have hE2 : (P.map φ).eval y = ∑ i ∈ Finset.range (P.natDegree + 1),
      ((γ ^ p ^ m) • P.coeff i - P.coeff i) * y ^ i := by
    have h0 : P.eval y = 0 := eval_orbit_polynomial_eq_zero hS
    have hsub : (P.map φ).eval y = (P.map φ).eval y - P.eval y := by rw [h0, sub_zero]
    rw [hsub, eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _)),
      eval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, sub_mul]
    rfl
  have hbound : ‖(P.map φ).eval y‖ ≤ t * ‖y‖ ^ S.card := by
    rw [hE2]
    refine padicComplex_norm_sum_le_of_le _ _ (mul_nonneg ht0 (pow_nonneg (norm_nonneg _) _)) fun i _ => ?_
    rw [norm_mul, norm_pow]
    calc ‖(γ ^ p ^ m) • P.coeff i - P.coeff i‖ * ‖y‖ ^ i ≤ (t * ‖P.coeff i‖) * ‖y‖ ^ i :=
          mul_le_mul_of_nonneg_right (hB _ (hcalg i) (hcfix i)) (pow_nonneg (norm_nonneg _) _)
      _ = t * (‖P.coeff i‖ * ‖y‖ ^ i) := by ring
      _ ≤ t * ‖y‖ ^ S.card := mul_le_mul_of_nonneg_left (hcoef i) ht0
  have hfac : ∀ z ∈ S, ‖(γ ^ p ^ m) • y - y‖ ≤ ‖y - (γ ^ p ^ m) • z‖ := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := hSpow z hz
    have hw : (γ ^ p ^ m) • ((γ ^ p ^ m) ^ p) ^ j • y = ((γ ^ p ^ m) ^ (p * j + 1)) • y := by
      rw [← inertia_mul_smul_padicComplex, ← pow_mul, ← pow_succ']
    have hnum : (p * j + 1) * (1 + p * (p - j)) = 1 + p ^ 2 * (1 + j * (p - j)) := by
      zify [hj.le]; ring
    have hwi : ((γ ^ p ^ m) ^ (p * j + 1)) ^ (1 + p * (p - j)) • y = (γ ^ p ^ m) • y := by
      rw [← pow_mul, hnum, pow_add, pow_one, inertia_mul_smul_padicComplex, fix_p2 hadd hγ hg hfy]
    calc ‖(γ ^ p ^ m) • y - y‖
        = ‖((γ ^ p ^ m) ^ (p * j + 1)) ^ (1 + p * (p - j)) • y - y‖ := by rw [hwi]
      _ ≤ ‖((γ ^ p ^ m) ^ (p * j + 1)) • y - y‖ := norm_pow_smul_sub_le_norm_smul_sub _ y _
      _ = ‖y - (γ ^ p ^ m) • ((γ ^ p ^ m) ^ p) ^ j • y‖ := by rw [hw, norm_sub_rev]
  have hprod : ‖(γ ^ p ^ m) • y - y‖ ^ S.card ≤ t * ‖y‖ ^ S.card := by
    calc ‖(γ ^ p ^ m) • y - y‖ ^ S.card = ∏ z ∈ S, ‖(γ ^ p ^ m) • y - y‖ :=
          (Finset.prod_const _).symm
      _ ≤ ∏ z ∈ S, ‖y - (γ ^ p ^ m) • z‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
      _ = ‖∏ z ∈ S, (y - (γ ^ p ^ m) • z)‖ := (norm_prod _ _).symm
      _ = ‖(P.map φ).eval y‖ := by rw [hE1]
      _ ≤ _ := hbound
  have hy0' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set q := ‖(γ ^ p ^ m) • y - y‖ / ‖y‖ with hq
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hy0'.le
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hy0']
    exact padicComplex_norm_sub_le_of_le (le_of_eq (norm_inertia_smul_padicComplex _ _)) le_rfl
  have hqn : q ^ S.card ≤ t := by
    rw [hq, div_pow, div_le_iff₀ (pow_pos hy0' _)]; exact hprod
  have hqt : q ≤ t ^ ((p : ℝ)⁻¹) := by
    by_contra hlt
    rw [not_le] at hlt
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have h1 : t < q ^ p := by
      calc t = (t ^ ((p : ℝ)⁻¹)) ^ p := (Real.rpow_inv_natCast_pow ht0 hp0).symm
        _ < q ^ p := pow_lt_pow_left₀ hlt (Real.rpow_nonneg ht0 _) hp0
    have h2 : q ^ p ≤ q ^ S.card := pow_le_pow_of_le_one hq0 hq1 hcard
    linarith
  calc ‖(γ ^ p ^ m) • y - y‖ = q * ‖y‖ := by rw [hq, div_mul_cancel₀ _ hy0'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hqt (norm_nonneg _)

end Lev

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
