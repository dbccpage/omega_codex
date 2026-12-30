import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.WittApproximation
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.ThetaKernel
import Gln.AnabelianGeometry.Foundations.Algebra.TwoGeneratorIdeal.Main
noncomputable section
open Classical Polynomial Filter
namespace PadicSections.G.LocalCurveModels
namespace LtL_P2_O
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P2_K
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem not_sq (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (t : O) (ht : sh t = ϖ) (X : R) (hX : D.al ϖ * X = D.al ϖ - te t)
    (ξ : ℕ → ℂ_[l]) (hξ0 : ξ 0 = 1) (hξs : ∀ n, ξ (n + 1) ^ l = ξ n) (hξ1 : ξ 1 ≠ 1)
    (e0 : O) (he0 : ∀ (n : ℕ) (b : B), b ^ l ^ n = (e0 : B) → sh b = ξ n) :
    ¬ X ^ 2 ∣ ((te e0 : D.A) : R) - 1 := by
  intro hdiv
  have H2 := HilbertFormsHodgeTate.B2_of HilbertFormsHodgeTate.twoGeneratorIdeal_holds l B O sh k ϖ q R D te θ t X hB ht hX
  obtain ⟨om, hom⟩ := wittLiftExists_holds l B O sh k ϖ q R D te θ hB
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have hLp := norm_prime_padicComplex_pos l
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hθX : θ X = 0 := ((H2.1 X).2.1).mpr (dvd_refl X)
  have hcan : ∀ a b : R, X * a = X * b → a = b := by
    intro a b h
    have h0 : X * (a - b) = 0 := by rw [mul_sub, h, sub_self]
    have := (H2.1 (a - b)).1
    rw [h0, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  have hbij : Function.Bijective fun a : B => a ^ (l ^ 2) := by
    have := hT.perf.iterate 2
    rwa [pow_iterate] at this
  obtain ⟨e2B, he2⟩ := hbij.2 (e0 : B)
  simp only at he2
  have hs2 : sh e2B = ξ 2 := he0 2 e2B he2
  have hζl : ξ 1 ^ l = 1 := by rw [hξs 0, hξ0]
  have hζ2n : ‖ξ 2‖ = 1 :=
    norm_one_of_pow (ξ 2) (l * l) (by have := (Fact.out : l.Prime).pos; positivity) (by rw [pow_mul, hξs 1, hζl])
  have he2O : e2B ∈ O := by rw [hT.mem, hs2, hζ2n]
  let e2 : O := ⟨e2B, he2O⟩
  let e1 : O := e2 ^ l
  have he1B : (e1 : B) = e2B ^ l := rfl
  have hs1 : sh (e1 : B) = ξ 1 := he0 1 (e1 : B) (by rw [he1B, pow_one, ← pow_mul, ← sq]; exact he2)
  have hc0 := c0_norm D te θ hB om hom e1 e2 rfl (ξ 1) (ξ 2) hζl hξ1 (hξs 1) hs2
  have hkd := exists_eq_xi_mul_add_pow_mul D te θ hB om hom e1 (ξ 1) hs1 hζl hξ1 hc0
  set ξW := ∑ i ∈ Finset.range l, (WittVector.teichmuller l e1) ^ i with hξW
  set ξ₀ := om ξW with hξ₀
  have hξ₀e : ξ₀ = ∑ i ∈ Finset.range l, ((te e1 : D.A) : R) ^ i := by
    rw [hξ₀, hξW, map_sum]; simp only [map_pow, hom.2.1]
  have hθe1 : θ ((te e1 : D.A) : R) = ξ 1 := (hB.1 e1).2.trans hs1
  have hθξ₀ : θ ξ₀ = 0 := by
    rw [hξ₀e, map_sum]
    simp only [map_pow, hθe1]
    rw [geom_sum_eq hξ1, hζl, sub_self, zero_div]
  have he0e : e0 = e1 ^ l := by
    apply Subtype.ext
    change (e0 : B) = ((e2B ^ l) ^ l)
    rw [← pow_mul, ← sq]; exact he2.symm
  have hfac : ((te e0 : D.A) : R) - 1 = (((te e1 : D.A) : R) - 1) * ξ₀ := by
    rw [he0e, map_pow, hξ₀e, mul_comm, geom_sum_mul]; push_cast; rfl
  have hθe1' : θ (((te e1 : D.A) : R) - 1) ≠ 0 := by
    rw [map_sub, map_one, hθe1]; exact sub_ne_zero.mpr hξ1
  obtain ⟨v, hv⟩ := ((H2.1 ξ₀).2.1).mp hθξ₀
  obtain ⟨z, hz⟩ := hdiv
  have hvz : X * z = (((te e1 : D.A) : R) - 1) * v :=
    hcan _ _ (by rw [← mul_assoc, ← sq, ← hz, hfac, hv]; ring)
  have hθv : θ v = 0 := by
    have := congrArg θ hvz
    rw [map_mul, map_mul, hθX, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hθe1'
  obtain ⟨v', hv'⟩ := ((H2.1 v).2.1).mp hθv
  have hξsq : ξ₀ = X ^ 2 * v' := by rw [hv, hv', sq, mul_assoc]
  obtain ⟨P, hP, hP0, hP1⟩ := LtL_P2_E.exists_integral_poly_simple_root k ϖ
  set f := D.al.comp (algebraMap ℚ_[l] k.1) with hf
  set Y := ((te t : D.A) : R) - D.al ϖ with hY
  have hYX : Y = -(D.al ϖ * X) := by rw [hY, hX]; ring
  have hθY : θ Y = 0 := by rw [hYX, map_neg, map_mul, hθX, mul_zero, neg_zero]
  obtain ⟨κ, hκ⟩ := Polynomial.binomExpansion (P.map f) (D.al ϖ) Y
  have hadd : D.al ϖ + Y = (te t : R) := by rw [hY]; ring
  have hev : ∀ Q : ℚ_[l][X], Q.eval₂ f (D.al ϖ) = D.al (aeval ϖ Q) := fun Q => by
    rw [aeval_def, hom_eval₂]
  rw [hadd, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval_map, hev P, hP0,
    map_zero, zero_add, hev] at hκ
  set dd := D.al (aeval ϖ (derivative P)) with hdd
  have hθdd : θ dd = ((aeval ϖ (derivative P) : k.1) : ℂ_[l]) := hB.2.1 _
  have hD'ne : ((aeval ϖ (derivative P) : k.1) : ℂ_[l]) ≠ 0 := by exact_mod_cast hP1
  have hϖc : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hϖ
  have hbound : ∀ N : ℕ, ‖(ϖ : ℂ_[l]) * ((aeval ϖ (derivative P) : k.1) : ℂ_[l])‖ ≤ ‖(l : ℂ_[l])‖ ^ N := by
    intro N
    obtain ⟨x, a, ha, hxa⟩ := LtL_P2_E.approx D te om hom P hP t N
    have hθP : θ (P.eval₂ f (te t : R)) = 0 := by
      rw [LtL_P2_E.theta_eval_poly D te θ hB, (hB.1 t).2, ht, LtL_P2_E.eval_padic_polynomial_coe_eq_aeval, hP0]; simp
    have hθx : ‖θ (om x)‖ ≤ ‖(l : ℂ_[l])‖ ^ N := by
      have e : θ (om x) = -((l : ℂ_[l]) ^ N * θ a) := by
        have := congrArg θ hxa
        rw [hθP, map_add, map_mul, map_pow, map_natCast] at this
        linear_combination -this
      rw [e, norm_neg, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((hB.2.2 a).trans (HilbertFormsHodgeTate.bmaxPeriodRing_norm_coe_le_one D ⟨a, ha⟩))
    obtain ⟨c, y, hcy⟩ := hkd N x hθx
    set zN := om y + a with hzN
    have hzA : zN ∈ D.A := D.A.add_mem (hom.1 y) ha
    have hmain : P.eval₂ f (te t : R) = ξ₀ * om c + (l : R) ^ N * zN := by
      rw [hxa, hcy, map_add, map_mul, map_mul, map_pow, map_natCast]; ring
    have hE2 : (l : R) ^ N * zN = X * (-(D.al ϖ) * (dd + κ * Y) - X * (v' * om c)) := by
      have h1 : Y * (dd + κ * Y) = P.eval₂ f (te t : R) := by rw [hκ]; ring
      rw [hmain, hξsq] at h1
      linear_combination -h1 + (dd + κ * Y) * hYX
    have hθz : θ zN = 0 := by
      have := congrArg θ hE2
      rw [map_mul, map_mul, hθX, zero_mul, map_pow, map_natCast] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero))
    obtain ⟨r, hr⟩ := ((H2.1 zN).2.1).mp hθz
    have hr1 : ‖r‖ ≤ 1 := by
      rw [← (H2.1 r).1, ← hr]; exact HilbertFormsHodgeTate.bmaxPeriodRing_norm_coe_le_one D ⟨zN, hzA⟩
    have hE3 : (l : R) ^ N * r = -(D.al ϖ) * (dd + κ * Y) - X * (v' * om c) :=
      hcan _ _ (by rw [← hE2, hr]; ring)
    have hθ3 := congrArg θ hE3
    simp only [map_mul, map_pow, map_natCast, map_sub, map_neg, map_add, hθY, hθX, hB.2.1, hθdd, mul_zero,
      add_zero, zero_mul, sub_zero] at hθ3
    have e4 : (ϖ : ℂ_[l]) * ((aeval ϖ (derivative P) : k.1) : ℂ_[l]) = -((l : ℂ_[l]) ^ N * θ r) := by
      rw [hθ3]; ring
    rw [e4, norm_neg, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((hB.2.2 r).trans hr1)
  have hzero : ‖(ϖ : ℂ_[l]) * ((aeval ϖ (derivative P) : k.1) : ℂ_[l])‖ = 0 :=
    le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hLp.le (norm_prime_padicComplex_lt_one₇ l))
      (Eventually.of_forall hbound)) (norm_nonneg _)
  exact mul_ne_zero hϖc hD'ne (norm_eq_zero.mp hzero)
end LtL_P2_O
end PadicSections.G.LocalCurveModels
