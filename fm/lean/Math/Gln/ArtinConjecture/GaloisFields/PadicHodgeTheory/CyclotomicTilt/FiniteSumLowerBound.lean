import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.ExponentShift
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
open ArtinGaloisProofs.CyclotomicTiltDivisibility (ZetaFlatScaledPower zetaFlatScaledPower_add sigmaF_Zc_eq_Zc_chi_mul tiltNorm_zetaFlatScaledPower_sub_one z0)
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem finite_sum_lower_bound_all_levels (hz : IsZeta z) (hp7 : 7 ≤ p) {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (hε : EpsNear m γ)
    (hε' : ¬ EpsNear (m + 1) γ) {u : ℤ_[p]} (hu : ‖u‖ = 1) (hzu : z = zetaFlat z0 (u : ℚ_[p]))
    (J N : ℕ) (hJ : 1 ≤ J) (V : ℕ → Fl p) (hV : ∀ e, InV z (V e)) (hV0 : V 0 = 0)
    (h : piT z ^ N ∣ σF γ (∑ e ∈ Finset.range (p ^ J), zr z J ^ e * V e) -
      ∑ e ∈ Finset.range (p ^ J), zr z J ^ e * V e) :
    ∀ e < p ^ J, piT z ^ (N - p ^ (m - 1)) ∣ V e := by
  classical
  set P := p ^ J with hP
  have hP0 : 0 < P := pow_pos hp.out.pos J
  set A := (chi γ).appr J with hAdef
  have hA : ¬ p ∣ A := not_dvd_appr γ hJ
  set σ : ℕ → ℕ := fun e => e * A % P with hσ
  have hσlt : ∀ e, σ e < P := fun e => Nat.mod_lt _ hP0
  choose y hy using fun e => exists_y (p := p) γ J e
  set F : ℕ → Fl p := fun e => ZetaFlatScaledPower u (y e) * σF γ (V e) with hF
  have hσF : ∀ S : Finset ℕ, σF γ (∑ e ∈ S, zr z J ^ e * V e) = ∑ e ∈ S, zr z J ^ σ e * F e := by
    intro S
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, σF_t hzu γ J e (σ e) (y e) (hy e)]; simp only [hF]; ring
  set C : ℕ → Fl p := fun i => (∑ e ∈ (Finset.range P).filter (fun e => σ e = i), F e) - V i with hC
  have exists_place_above₆ : ∀ S T : Finset ℕ, (∀ e ∈ S, σ e ∈ T) →
      ∑ i ∈ T, zr z J ^ i * ∑ e ∈ S.filter (fun e => σ e = i), F e = ∑ e ∈ S, zr z J ^ σ e * F e := by
    intro S T hST
    rw [← Finset.sum_fiberwise_of_maps_to hST]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  have hreg : σF γ (∑ e ∈ Finset.range P, zr z J ^ e * V e) - ∑ e ∈ Finset.range P, zr z J ^ e * V e =
      ∑ i ∈ Finset.range P, zr z J ^ i * C i := by
    simp only [hC, mul_sub, Finset.sum_sub_distrib]
    rw [exists_place_above₆ _ _ fun e _ => Finset.mem_range.2 (hσlt e), hσF]
  have hCV : ∀ i < P, InClosureIntPolynomials z (C i) := by
    intro i _
    refine InClosureIntPolynomials.sub (InClosureIntPolynomials.sum _ _ fun e _ => InClosureIntPolynomials.mul (inClosureIntPolynomials_zetaPower hz hu hzu _) (inClosureIntPolynomials_galois hz hu hzu γ (InClosureIntPolynomials.inClosureIntPolynomials_of_inV (hV e))))
      (InClosureIntPolynomials.inClosureIntPolynomials_of_inV (hV i))
  have hCd := ortho hz J N C hCV (hreg ▸ h)
  intro e he
  by_cases e0 : e = 0
  · rw [e0, hV0]; exact dvd_zero _
  set b := padicValNat p e with hbdef
  have hb1 : p ^ b ∣ e := pow_padicValNat_dvd
  have hb2 : ¬ p ^ (b + 1) ∣ e := pow_succ_padicValNat_not_dvd e0
  have hbJ : b < J := by
    by_contra hc
    have : p ^ J ∣ e := (Nat.pow_dvd_pow p (not_lt.1 hc)).trans hb1
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero e0) this) (not_le.2 he)
  set q : ℕ → Prop := fun i => p ^ b ∣ i ∧ ¬ p ^ (b + 1) ∣ i with hq
  set Eb := (Finset.range P).filter q with hEb
  have hσE : ∀ i < P, (σ i ∈ Eb ↔ i ∈ Eb) := by
    intro i hi
    simp only [hEb, hq, Finset.mem_filter, Finset.mem_range, hi, true_and, hσ]
    rw [dvd_mod_iff' hA hbJ.le, dvd_mod_iff' hA (by omega : b + 1 ≤ J)]
    exact ⟨fun h => h.2, fun h => ⟨Nat.mod_lt _ hP0, h⟩⟩
  have heE : e ∈ Eb := by simp [hEb, hq, he, hb1, hb2]
  have hX : piT z ^ N ∣ σF γ (∑ i ∈ Eb, zr z J ^ i * V i) - ∑ i ∈ Eb, zr z J ^ i * V i := by
    have e1 : σF γ (∑ i ∈ Eb, zr z J ^ i * V i) - ∑ i ∈ Eb, zr z J ^ i * V i = ∑ i ∈ Eb, zr z J ^ i * C i := by
      have e2 : ∀ i ∈ Eb, (Finset.range P).filter (fun e => σ e = i) = Eb.filter (fun e => σ e = i) := by
        intro i hi
        ext e'
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(hσE e' (Finset.mem_range.1 h1)).1 (h2 ▸ hi), h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨(Finset.mem_filter.1 h1).1, h2⟩
      have e4 : ∑ i ∈ Eb, zr z J ^ i * C i = ∑ i ∈ Eb, zr z J ^ i * ∑ e ∈ Eb.filter (fun e => σ e = i), F e -
          ∑ i ∈ Eb, zr z J ^ i * V i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hC]; dsimp only; rw [e2 i hi, mul_sub]
      rw [e4, exists_place_above₆ Eb Eb fun e' he' => (hσE e' (Finset.mem_range.1 (Finset.mem_filter.1 he').1)).2 he', hσF]
    rw [e1]
    exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hCd i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) _
  set s := J - b - m with hs
  have hX' := dvd_pow_sub hX (p ^ s)
  have hχ := chi_pow_exact hm hε hε' s
  have hy2 : ∀ i ∈ Eb, ∃ y' : ℤ_[p], chi (γ ^ p ^ s) * i = i + (p : ℤ_[p]) ^ J * y' ∧
      ‖y'‖ = (p : ℝ) ^ (-((m + s + b - J : ℕ) : ℤ)) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    exact exists_y2 hχ hi'.1 hi'.2 (by omega)
  choose! y2 hy2a hy2b using hy2
  set G : ℕ → Fl p := fun i => ZetaFlatScaledPower u (y2 i) * σF (γ ^ p ^ s) (V i) - V i with hG
  have e3 : σF (γ ^ p ^ s) (∑ i ∈ Eb, zr z J ^ i * V i) - ∑ i ∈ Eb, zr z J ^ i * V i =
      ∑ i ∈ Finset.range P, zr z J ^ i * (if q i then G i else 0) := by
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, σF_t hzu _ J i i (y2 i) (hy2a i hi)]; simp only [hG]; ring
  have hGV : ∀ i < P, InClosureIntPolynomials z (if q i then G i else 0) := by
    intro i _
    split_ifs
    · exact InClosureIntPolynomials.sub (InClosureIntPolynomials.mul (inClosureIntPolynomials_zetaPower hz hu hzu _) (inClosureIntPolynomials_galois hz hu hzu _ (InClosureIntPolynomials.inClosureIntPolynomials_of_inV (hV i)))) (InClosureIntPolynomials.inClosureIntPolynomials_of_inV (hV i))
    · exact InClosureIntPolynomials.zero
  have hGd := ortho hz J N _ hGV (e3 ▸ hX') e he
  rw [if_pos (Finset.mem_filter.1 heE).2] at hGd
  have hy0 : ((y2 e : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0
    have : ‖y2 e‖ = 0 := by rw [← PadicInt.padic_norm_e_of_padicInt, h0, norm_zero]
    rw [hy2b e heE] at this
    exact absurd this (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  have hD : ‖((y2 e : ℤ_[p]) : ℚ_[p])‖⁻¹ ≤ ((p ^ (m - 1) : ℕ) : ℝ) := by
    rw [PadicInt.padic_norm_e_of_padicInt, hy2b e heE, ← zpow_neg, neg_neg, Nat.cast_pow, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
  have hεg : EpsNear (m + s) (γ ^ p ^ s) := epsNear_of_norm (by rw [hχ])
  exact step3 hz hp7 hm (by omega : m ≤ m + s) hεg (hV e) hD (tiltNorm_zetaFlatScaledPower_sub_one u hu hy0) hGd

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
