import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.IntegrandBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq ContourSizeConditions)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

lemma norm_omega_le_rpow_on_strip (ax : W.Ax c) : ∃ K T₀ : ℝ, 0 < K ∧ ∀ i, T₀ ≤ W.T i → ContourSizeConditions W c i → ∀ π, W.Pool c i π →
    ∀ s : ℂ, W.ι i ≤ s.re → s.re ≤ 2 * W.ι i → |s.im| ≤ 3 * W.H c i →
      ‖W.ω i π s‖ ≤ K * W.T i ^ (4 * c.C₁ * c.C + c.C + 3) := by
  obtain ⟨K1, T1, K10, h1⟩ := ax.a5.ωbd 1 one_pos
  obtain ⟨K0, K00, hb⟩ := ax.a4.brumleyBound₂
  refine ⟨K1 / K0, T1, by positivity, fun i hi sz π hπ x hx1 hx2 hx3 => ?_⟩
  have T0 := sz.T0
  have T1' := sz.T1
  have L0 := sz.L0
  have hι : 0 < W.ι i := by rw [TowerWithFamilies.ι]; positivity
  have g := sz.geom
  have C1 := ax.A1.2.1
  have C2 := ax.A1.2.2.1
  have H0 : 0 ≤ W.H c i := by rw [TowerWithFamilies.H]; positivity
  have hy := sz.y2
  have hω := h1 i hi π hπ.1 (by linarith [hπ.2]) x (by linarith) (by linarith) hx3
  have hres : K0 * W.T i ^ (-(4 * c.C₁ * c.C)) ≤ W.Res π := by
    have := sz.brumley_lower_bound_on_line ax K00 hb hπ hπ (t := 0) (by simp; positivity)
    simpa [TowerWithFamilies.Res] using this
  have hLT : W.𝓛 i ≤ W.T i := by
    rw [TowerWithFamilies.𝓛]; linarith [Real.log_le_sub_one_of_pos T0]
  have hre2 : W.T i ^ (-(2 : ℝ)) ≤ x.re ^ 2 := by
    have : (W.T i)⁻¹ ≤ x.re := by
      refine le_trans ?_ hx1
      rw [TowerWithFamilies.ι, one_div]; exact inv_anti₀ L0 hLT
    rw [Real.rpow_neg T0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hD : K0 * W.T i ^ (-(4 * c.C₁ * c.C + 2)) ≤ W.Res π * x.re ^ 2 := by
    rw [show -(4 * c.C₁ * c.C + 2) = -(4 * c.C₁ * c.C) + -2 by ring, Real.rpow_add T0, ← mul_assoc]
    exact mul_le_mul hres hre2 (by positivity) ((le_of_lt (by positivity)).trans hres)
  have hN : K1 * W.T i ^ (1 : ℝ) * W.T i ^ (c.C * x.re) * W.X i ^ (-(B.rank π : ℝ) * x.re) ≤
      K1 * W.T i ^ (c.C + 1) := by
    have e1 : W.T i ^ (c.C * x.re) ≤ W.T i ^ c.C :=
      Real.rpow_le_rpow_of_exponent_le T1' (by nlinarith)
    have e2 : W.X i ^ (-(B.rank π : ℝ) * x.re) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
      · rw [TowerWithFamilies.X]; exact one_le_pow₀ T1'
      · have : (0 : ℝ) ≤ B.rank π := Nat.cast_nonneg _
        nlinarith
    rw [Real.rpow_add T0, Real.rpow_one]
    have : 0 ≤ W.T i ^ (c.C * x.re) := by positivity
    calc K1 * W.T i * W.T i ^ (c.C * x.re) * W.X i ^ (-(B.rank π : ℝ) * x.re)
        ≤ K1 * W.T i * W.T i ^ (c.C * x.re) * 1 := by gcongr
      _ ≤ K1 * W.T i * W.T i ^ c.C * 1 := by gcongr
      _ = _ := by ring
  have hD0 : 0 < K0 * W.T i ^ (-(4 * c.C₁ * c.C + 2)) := by positivity
  refine hω.trans ?_
  calc _ ≤ K1 * W.T i ^ (c.C + 1) / (K0 * W.T i ^ (-(4 * c.C₁ * c.C + 2))) :=
        div_le_div₀ (by positivity) hN hD0 hD
    _ = _ := by
        rw [Real.rpow_neg T0.le]
        have e : W.T i ^ (4 * c.C₁ * c.C + c.C + 3) = W.T i ^ (c.C + 1) * W.T i ^ (4 * c.C₁ * c.C + 2) := by
          rw [← Real.rpow_add T0]; ring_nf
        rw [e]; field_simp


section prodF
variable {i : W.Fam} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

def rr (W : TowerWithFamilies B) (i : W.Fam) (S : Finset (Fin m)) {mt : Fin m → Option (Fin m)} {q : Fr mt} (a : OtherUnmatchedIndex q) : ℝ :=
  W.ι i + (if a.1.1 ∈ S then dl W i else 0)

lemma diff_eq (q : Fr mt) (t : OtherUnmatchedIndex q → ℝ) (x hh : ℝ) (a : OtherUnmatchedIndex q) :
    ((x : ℂ) + (hh : ℂ) * I) - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a.1 =
      ((x - rr W i S a : ℝ) : ℂ) + ((hh - t a : ℝ) : ℂ) * I := by
  have e : ArtinGalois.ContourResidueClaims.ext q t a.1 = t a := by simp [ArtinGalois.ContourResidueClaims.ext, dif_neg a.2]
  simp only [xs, e, rr]
  push_cast; ring

lemma prod_factor_le_singular_prod {Q θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (Q1 : 1 ≤ Q) (β' : B.Form) (z : ℂ) (q : Fr mt)
    (t : OtherUnmatchedIndex q → ℝ) (x hh : ℝ)
    (hne : ∀ a : OtherUnmatchedIndex q, x ≠ rr W i S a + z.re ∧ x ≠ rr W i S a - z.re ∧ t a ≠ hh + z.im) :
    ∏ a ∈ Finset.univ.erase q, MovedPairFactorBound Q β' z (kindOf W c i π mt a)
        (((x : ℂ) + (hh : ℂ) * I) - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a) ≤
      (2 * Q ^ 12) ^ Fintype.card (OtherUnmatchedIndex q) *
        (∏ a : OtherUnmatchedIndex q, (1 + |x - (rr W i S a + z.re)| ^ (-θ) + |x - (rr W i S a - z.re)| ^ (-θ))) *
        ∏ a : OtherUnmatchedIndex q, (1 + |t a - (hh + z.im)| ^ (-(1 - θ))) := by
  rw [Finset.prod_subtype (Finset.univ.erase q) (p := fun a => a ≠ q) (by simp)]
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => by unfold MovedPairFactorBound; split_ifs <;> positivity) fun a _ => ?_
  obtain ⟨n1, n2, n3⟩ := hne a
  rw [diff_eq q t x hh a]
  set u : ℂ := ((x - rr W i S a : ℝ) : ℂ) + ((hh - t a : ℝ) : ℂ) * I
  have r1 : (u - conj z).re = x - (rr W i S a + z.re) := by simp [u]; ring
  have r2 : (u + z).re = x - (rr W i S a - z.re) := by simp [u]; ring
  have r3 : |(u + z).im| = |t a - (hh + z.im)| := by
    rw [← abs_neg]; congr 1; simp [u]; ring
  have := Fa_le_mul_rpow h0 h1 Q1 β' z (kindOf W c i π mt a) u (by rw [r1]; exact sub_ne_zero.2 n1)
    (by rw [r2]; exact sub_ne_zero.2 n2) (by rw [← abs_ne_zero, r3, abs_ne_zero]; exact sub_ne_zero.2 n3)
  rw [r1, r2, r3] at this
  refine this.trans (le_of_eq ?_)
  ring

end prodF

end ArtinGaloisProofs.HorizontalEndsEstimate
