import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)

namespace ParametrixRecursionTerm
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exists_nat_exp_mul_pow_le {a κ Bi A0 B δ : ℝ} {r D : ℕ} (hκ : 0 < κ) (hB : 1 ≤ B) (hδ : 0 < δ) (hA : 0 < A0)
    (hr : a * κ + Real.log B + 1 < r * κ) :
    ∃ l : ℕ, D ≤ l ∧ ∀ σ : ℝ, ((l : ℝ) - D) * κ - Bi ≤ σ →
      0 ≤ σ ∧ A0 * Real.exp (a * σ) * Real.exp (-(r * σ)) * B ^ l ≤ δ := by
  have hLB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hs1 : 1 + Real.log B < ((r : ℝ) - a) * κ := by nlinarith
  have hs : 0 < (r : ℝ) - a := by
    by_contra h
    have h' : (r : ℝ) - a ≤ 0 := le_of_not_gt h
    nlinarith
  obtain ⟨l, hl⟩ := exists_nat_gt (max ((D : ℝ) + |Bi| / κ)
    (Real.log A0 + ((r : ℝ) - a) * (D * κ + |Bi|) - Real.log δ))
  have h1 : (D : ℝ) + |Bi| / κ < l := lt_of_le_of_lt (le_max_left _ _) hl
  have h2 : Real.log A0 + ((r : ℝ) - a) * (D * κ + |Bi|) - Real.log δ < l :=
    lt_of_le_of_lt (le_max_right _ _) hl
  have hq : 0 ≤ |Bi| / κ := div_nonneg (abs_nonneg Bi) hκ.le
  have hlD : |Bi| < ((l : ℝ) - D) * κ := (div_lt_iff₀ hκ).mp (by linarith)
  refine ⟨l, by exact_mod_cast (show (D : ℝ) ≤ l by linarith), ?_⟩
  intro σ hσ
  have hσ0 : 0 ≤ σ := by linarith [le_abs_self Bi]
  refine ⟨hσ0, ?_⟩
  have hBl : B ^ l = Real.exp (l * Real.log B) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hσ' : ((l : ℝ) - D) * κ - |Bi| ≤ σ := by linarith [le_abs_self Bi]
  have m1 := mul_le_mul_of_nonneg_left hσ' hs.le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have m2 := mul_nonneg hl0 (show 0 ≤ ((r : ℝ) - a) * κ - Real.log B - 1 by linarith)
  have hE : a * σ + -(r * σ) + l * Real.log B ≤ ((r : ℝ) - a) * (D * κ + |Bi|) - l := by
    nlinarith
  rw [hBl, mul_assoc A0, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  calc A0 * Real.exp (a * σ + -(r * σ) + l * Real.log B)
      ≤ A0 * Real.exp (((r : ℝ) - a) * (D * κ + |Bi|) - l) := by gcongr
    _ ≤ A0 * Real.exp (Real.log δ - Real.log A0) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le
    _ = δ := by rw [Real.exp_sub, Real.exp_log hδ, Real.exp_log hA]; field_simp

theorem abs_logDet_shift_le (hB : Bas) {j : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    |LogAbsDet (aSh j σ : G K n)| ≤ dK K * n * σ := by
  obtain ⟨-, -, -, -, hLa, -⟩ := hB K n
  simp only [aSh]
  rw [hLa]
  have h1 : 0 ≤ ∑ a : Fin n, (if a.val < j then (0 : ℝ) else σ) :=
    Finset.sum_nonneg fun a _ => by split_ifs <;> linarith
  have h2 : ∑ a : Fin n, (if a.val < j then (0 : ℝ) else σ) ≤ n * σ := by
    calc _ ≤ ∑ _a : Fin n, σ := Finset.sum_le_sum fun a _ => by split_ifs <;> linarith
      _ = n * σ := by simp
  have hd : (0 : ℝ) ≤ dK K := Nat.cast_nonneg _
  rw [abs_of_nonneg (mul_nonneg hd h1), mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hd

theorem weight_unipotent_mul_le_of_deep (hB : Bas) (hW : Wt1) {c : ℝ} {r j : ℕ} {x : RamanujanSelberg.Blk n j → AdeleRingProduct K} {y' y : G K n} {σ CW : ℝ}
    {Q2 Ω Ck : Set (G K n)} {c₀ : ℝ}
    (hS : ∀ σ ≥ (0 : ℝ), ∀ y ∈ Deep Ω Ck c₀ j σ, ∀ q ∈ Q2,
      omg (q * aSh j σ * y) ≤ CW * Real.exp (-σ) * omg y)
    (hq : adelicUnipotent x * y' ∈ Q2) (hσ : 0 ≤ σ) (hy : y ∈ Deep Ω Ck c₀ j σ) :
    heightWeight₂ c r (adelicUnipotent x * (y' * aSh j σ * y)) ≤
      Real.exp (c * LogAbsDet (y' * aSh j σ)) * (CW * Real.exp (-σ)) ^ r * heightWeight₂ c r y := by
  obtain ⟨-, hLm, -, -, -, -, -, -, -, hLu, -⟩ := hB K n
  obtain ⟨-, hom1, -⟩ := hW hB K n
  have e1 : adelicUnipotent x * (y' * aSh j σ * y) = adelicUnipotent x * y' * aSh j σ * y := by simp only [mul_assoc]
  have hL : LogAbsDet (adelicUnipotent x * (y' * aSh j σ * y)) = LogAbsDet (y' * aSh j σ) + LogAbsDet y := by
    rw [hLm (adelicUnipotent x), hLm (y' * aSh j σ) y, hLu]; ring
  have ho := hS σ hσ y hy _ hq
  rw [← e1] at ho
  have h0 : 0 ≤ omg (adelicUnipotent x * (y' * aSh j σ * y)) := by linarith [(hom1 (adelicUnipotent x * (y' * aSh j σ * y))).1]
  have hp := pow_le_pow_left₀ h0 ho r
  rw [mul_pow] at hp
  unfold heightWeight₂
  rw [hL, mul_add, Real.exp_add]
  calc Real.exp (c * LogAbsDet (y' * aSh j σ)) * Real.exp (c * LogAbsDet y) * omg (adelicUnipotent x * (y' * aSh j σ * y)) ^ r
      ≤ Real.exp (c * LogAbsDet (y' * aSh j σ)) * Real.exp (c * LogAbsDet y) *
          ((CW * Real.exp (-σ)) ^ r * omg y ^ r) := by gcongr
    _ = _ := by ring

theorem measurable_constantTerm_mul {j : ℕ} (M : ConstantTermMeasure K n j) {φ : Fa K n} (hφ : Measurable φ) (g : G K n) :
    Measurable fun y => M.ct φ (g * y) := by
  letI := M.ms
  haveI := M.prob
  unfold ConstantTermMeasure.ct
  have hF : Measurable fun p : G K n × M.Z => φ (adelicUnipotent (M.x p.2) * (g * p.1)) :=
    hφ.comp ((M.mx.comp measurable_snd).mul (measurable_const.mul measurable_fst))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := M.ν)).measurable

theorem integrable_constantTerm_integrand₃ {j : ℕ} (M : ConstantTermMeasure K n j) {φ : Fa K n} (hφ : Measurable φ) (w : G K n) {b : ℝ}
    (hb : ∀ z, ‖φ (adelicUnipotent (M.x z) * w)‖ ≤ b) :
    (letI := M.ms; Integrable (fun z => φ (adelicUnipotent (M.x z) * w)) M.ν) := by
  letI := M.ms
  haveI := M.prob
  exact Integrable.of_bound (hφ.comp (M.mx.mul_const w)).aestronglyMeasurable b (ae_of_all _ hb)

theorem norm_constantTerm_le₂ {j : ℕ} (M : ConstantTermMeasure K n j) (φ : Fa K n) (w : G K n) {b : ℝ}
    (hb : ∀ z, ‖φ (adelicUnipotent (M.x z) * w)‖ ≤ b) : ‖M.ct φ w‖ ≤ b := by
  letI := M.ms
  haveI := M.prob
  unfold ConstantTermMeasure.ct
  have := norm_integral_le_of_norm_le_const (μ := M.ν) (ae_of_all _ hb)
  simpa using this

end ParametrixRecursionTerm
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)

open scoped Pointwise in
theorem parametrixRecursionTerm_holds : ParametrixRecursionTermOfInputs := by
  intro hB hW hS hI K _ _ n v j hj0 hjn M Ω Ck c₀ c B hΩ hB1
  obtain ⟨hLc, hLm, -⟩ := hB K n
  obtain ⟨-, hom1, -, hw⟩ := hW hB K n
  obtain ⟨Q, κ, Bi, hQ, hκ, hId⟩ := hI hB K n v j
  obtain ⟨r₁, hr₁⟩ := exists_nat_gt (|c| * dK K * n + (Real.log B + 1) / κ)
  refine ⟨r₁, fun r hr D δ hδ => ?_⟩
  obtain ⟨hwm, hwpos, -⟩ := hw c r
  obtain ⟨CW, hCW1, hCW⟩ := hS hB hW K n Ω Ck (M.Q * Q) c₀ j hΩ (M.cpt.mul hQ) hj0 hjn
  obtain ⟨C₀, hC₀⟩ := hQ.exists_bound_of_continuousOn hLc.continuousOn
  have hrr : |c| * dK K * n * κ + Real.log B + 1 < r * κ := by
    have hr' : (r₁ : ℝ) ≤ r := by exact_mod_cast hr
    have h4 : (Real.log B + 1) / κ < r - |c| * dK K * n := by linarith
    have h3 := (div_lt_iff₀ hκ).mp h4
    rw [sub_mul] at h3
    linarith
  have hCW0 : 0 < CW := by linarith
  have hA0 : 0 < Real.exp (|c| * C₀) * CW ^ r := mul_pos (Real.exp_pos _) (pow_pos hCW0 _)
  obtain ⟨l, hDl, hl⟩ := ParametrixRecursionTerm.exists_nat_exp_mul_pow_le (Bi := Bi) (D := D) hκ hB1 hδ hA0 hrr
  refine ⟨l, l * κ + Bi, fun k hk => ?_⟩
  obtain ⟨q, σ, y', hy', hzed, hσ⟩ := hId (l - k)
  have hkl : k ≤ l := by omega
  have hcast : ((l - k : ℕ) : ℝ) = l - k := by rw [Nat.cast_sub hkl]
  rw [hcast] at hσ
  have hσ1 := (abs_le.mp hσ).1
  have hσ2 := (abs_le.mp hσ).2
  have hk' : (k : ℝ) ≤ D := by exact_mod_cast hk.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hσlow : ((l : ℝ) - D) * κ - Bi ≤ σ := by nlinarith
  obtain ⟨hσ0, hε⟩ := hl σ hσlow
  have hσT : σ ≤ l * κ + Bi := by nlinarith
  have hDeepLevelStatement : ∀ y ∈ Deep Ω Ck c₀ j (l * κ + Bi), y ∈ Deep Ω Ck c₀ j σ := by
    rintro y ⟨τ, hs, hg⟩
    exact ⟨τ, hs, fun a b ha hb => le_trans hσT (hg a b ha hb)⟩
  have hε0 : 0 ≤ Real.exp (c * LogAbsDet (y' * aSh j σ)) * (CW * Real.exp (-σ)) ^ r :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg hCW0.le (Real.exp_pos _).le) _)
  have hbz : ∀ (φ : Fa K n) b, InE (heightWeight₂ c r) φ b → ∀ y ∈ Deep Ω Ck c₀ j (l * κ + Bi), ∀ z,
      ‖φ (adelicUnipotent (M.x z) * (y' * aSh j σ * y))‖ ≤
        Real.exp (c * LogAbsDet (y' * aSh j σ)) * (CW * Real.exp (-σ)) ^ r * b * heightWeight₂ c r y := by
    intro φ b ⟨hφm, hφb⟩ y hy z
    have hb0 : 0 ≤ b := by
      by_contra h
      have := mul_neg_of_neg_of_pos (lt_of_not_ge h) (hwpos 1)
      linarith [norm_nonneg (φ 1), hφb 1]
    have hw' := ParametrixRecursionTerm.weight_unipotent_mul_le_of_deep (c := c) (r := r) hB hW hCW (Set.mul_mem_mul (M.mem z) hy') hσ0 (hDeepLevelStatement y hy)
    calc ‖φ (adelicUnipotent (M.x z) * (y' * aSh j σ * y))‖
        ≤ b * heightWeight₂ c r (adelicUnipotent (M.x z) * (y' * aSh j σ * y)) := hφb _
      _ ≤ b * (Real.exp (c * LogAbsDet (y' * aSh j σ)) * (CW * Real.exp (-σ)) ^ r * heightWeight₂ c r y) :=
          mul_le_mul_of_nonneg_left hw' hb0
      _ = _ := by ring
  refine ⟨fun φ y => M.ct φ (y' * aSh j σ * y),
    Real.exp (c * LogAbsDet (y' * aSh j σ)) * (CW * Real.exp (-σ)) ^ r, ⟨hε0, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro φ ⟨b, hφm, -⟩
    exact ParametrixRecursionTerm.measurable_constantTerm_mul M hφm _
  · intro φ b hφ y hy
    exact ParametrixRecursionTerm.norm_constantTerm_le₂ M φ _ (hbz φ b hφ y hy)
  · rintro φ ψ ⟨b1, hφ⟩ ⟨b2, hψ⟩ y hy
    show M.ct (φ + ψ) _ = M.ct φ _ + M.ct ψ _
    unfold ConstantTermMeasure.ct
    simp only [Pi.add_apply]
    exact integral_add (ParametrixRecursionTerm.integrable_constantTerm_integrand₃ M hφ.1 _ (hbz φ b1 hφ y hy)) (ParametrixRecursionTerm.integrable_constantTerm_integrand₃ M hψ.1 _ (hbz ψ b2 hψ y hy))
  · intro c' φ _ y _
    show M.ct (c' • φ) _ = c' * M.ct φ _
    unfold ConstantTermMeasure.ct
    simp only [Pi.smul_apply, smul_eq_mul]
    exact integral_const_mul c' _
  · have e2 : c * LogAbsDet (y' * aSh j σ) ≤ |c| * C₀ + |c| * dK K * n * σ := by
      rw [hLm, mul_add]
      have h1 : c * LogAbsDet y' ≤ |c| * C₀ := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC₀ y' hy') (abs_nonneg c)
      have h2 : c * LogAbsDet (aSh j σ : G K n) ≤ |c| * dK K * n * σ := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, mul_assoc, mul_assoc]
        have := ParametrixRecursionTerm.abs_logDet_shift_le hB (K := K) (n := n) (j := j) hσ0
        rw [mul_assoc] at this
        exact mul_le_mul_of_nonneg_left this (abs_nonneg c)
      linarith
    have hpow : (CW * Real.exp (-σ)) ^ r = CW ^ r * Real.exp (-(r * σ)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hBl : 0 ≤ B ^ l := pow_nonneg (by linarith) _
    calc Real.exp (c * LogAbsDet (y' * aSh j σ)) * (CW * Real.exp (-σ)) ^ r * B ^ l
        ≤ Real.exp (|c| * C₀ + |c| * dK K * n * σ) * (CW ^ r * Real.exp (-(r * σ))) * B ^ l := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr e2)
            (mul_nonneg (pow_nonneg hCW0.le _) (Real.exp_pos _).le)) hBl
      _ = Real.exp (|c| * C₀) * CW ^ r * Real.exp (|c| * dK K * n * σ) * Real.exp (-(r * σ)) * B ^ l := by
          rw [Real.exp_add]; ring
      _ ≤ δ := hε
  · intro φ hφ hlin y
    have hz : (diagonalUniformizerElement j v ^ k : G K n) * (diagonalUniformizerElement j v ^ l)⁻¹ = (diagonalUniformizerElement j v ^ (l - k))⁻¹ := by
      rw [pow_sub _ hkl, _root_.mul_inv_rev, inv_inv]
    show M.ct φ (y' * aSh j σ * y) = M.ct φ (diagonalUniformizerElement j v ^ k * (diagonalUniformizerElement j v ^ l)⁻¹ * y)
    rw [hz, hzed]
    unfold ConstantTermMeasure.ct
    rw [show rationalToAdelicGL₄ K _ (diagOnesScalar j q) * y' * aSh j σ * y = rationalToAdelicGL₄ K _ (diagOnesScalar j q) * (y' * aSh j σ * y) by
      simp only [mul_assoc]]
    exact (M.invZ φ hφ hlin q _).symm

end IsobaricSumTheory
end
end
