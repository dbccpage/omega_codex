import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ConvergentDenominators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ConvergentFractions

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PBAtEveryPrime p h} {n : ℕ}

theorem norm_beta_pow_smul_atEveryPrime (D : PBAtEveryPrime p h) (k : ℕ) (a : Fin h → ℤ_[p]) :
    ‖D.β ((p : ℤ_[p]) ^ k • a)‖ = ((p : ℝ)⁻¹) ^ k * ‖D.β a‖ := by
  rw [(D.β_smul _ a).1, norm_mul, D.norm_embedding_padicInt, norm_pow, PadicInt.norm_p]

theorem exists_Tn_pow_smul_atEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) (a : Fin h → ℤ_[p]) : ∃ k : ℕ, D.InLevelSublattice n ((p : ℤ_[p]) ^ k • a) := by
  have hom : 0 < expConvergenceRadius p := denominators_expConvergenceRadius_pos p
  have hr := D.r_pos n
  have hb : 0 ≤ ‖D.β a‖ := norm_nonneg _
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hom (by positivity : 0 < D.r n * ‖D.β a‖ + 1)) hp1
  refine ⟨k, ?_⟩
  show D.r n * ‖D.β ((p : ℤ_[p]) ^ k • a)‖ < expConvergenceRadius p
  rw [norm_beta_pow_smul_atEveryPrime, lt_div_iff₀ (by positivity)] at *
  have h1 : 0 ≤ ((p : ℝ)⁻¹) ^ k := pow_nonneg hp0 k
  nlinarith

theorem br_nsmul_atEveryPrime (N : ℕ) (a : Fin h → ℤ_[p]) : D.br (N • a) = D.br a ^ N := by
  induction N with
  | zero => rw [zero_smul, pow_zero, D.bracket_zero₂]
  | succ N ih => rw [succ_nsmul, D.bracket_add₃, ih, pow_succ]
variable (hG : spectralNormMultiplicativeAtEveryPrime D n)

theorem isIntegral_toLevelFractionField_bracket_atEveryPrime (a : Fin h → ℤ_[p]) : IsIntegral (convergentFractionSubfieldAtEveryPrime hG) (toLevelFractionFieldAtEveryPrime hG (D.br a)) := by
  obtain ⟨k, hk⟩ := exists_Tn_pow_smul_atEveryPrime D n a
  set N : ℕ := p ^ k with hN
  have hN0 : N ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have he : (p : ℤ_[p]) ^ k • a = N • a := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], hN]
    push_cast
    rfl
  have hO : D.IsConvergentOverSubfield n (D.br a ^ N) := by
    rw [← br_nsmul_atEveryPrime, ← he]
    exact (D.br_OP_and_ga_eq_one n hk).1
  refine ⟨X ^ N - C ⟨toLevelFractionFieldAtEveryPrime hG (D.br a ^ N), toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG hO⟩, monic_X_pow_sub_C _ hN0, ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]
  show toLevelFractionFieldAtEveryPrime hG (D.br a) ^ N - toLevelFractionFieldAtEveryPrime hG (D.br a ^ N) = 0
  rw [toLevelFractionField_pow_atEveryPrime hG (D.bracket_mem_levelRing n D.F a), sub_self]

def bkMAtEveryPrime : Subalgebra (convergentFractionSubfieldAtEveryPrime hG) (bkΦAtEveryPrime hG) where
  carrier := {x | ∃ G k, D.A n D.F G ∧ D.IsConvergentOverSubfield n k ∧ k ≠ 0 ∧ x = toLevelFractionFieldAtEveryPrime hG G / toLevelFractionFieldAtEveryPrime hG k}
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * c, b * d, levelRing_mul_atEveryPrime ha hc, convergent_mul_atEveryPrime hb hd, mul_ne_zero hb0 hd0, ?_⟩
    rw [toLevelFractionField_mul_atEveryPrime hG ha hc, toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb) (levelRing_of_convergent_atEveryPrime hd), div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, b * d, levelRing_add_atEveryPrime (levelRing_mul_atEveryPrime ha (levelRing_of_convergent_atEveryPrime hd)) (levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime hb) hc), convergent_mul_atEveryPrime hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    have hb1 : toLevelFractionFieldAtEveryPrime hG b ≠ 0 := fun h0 => hb0 ((toLevelFractionField_eq_zero_iff_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb)).1 h0)
    have hd1 : toLevelFractionFieldAtEveryPrime hG d ≠ 0 := fun h0 => hd0 ((toLevelFractionField_eq_zero_iff_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hd)).1 h0)
    rw [div_add_div _ _ hb1 hd1, toLevelFractionField_add_atEveryPrime hG (levelRing_mul_atEveryPrime ha (levelRing_of_convergent_atEveryPrime hd)) (levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime hb) hc),
      toLevelFractionField_mul_atEveryPrime hG ha (levelRing_of_convergent_atEveryPrime hd), toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb) hc, toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb) (levelRing_of_convergent_atEveryPrime hd)]
  algebraMap_mem' := by
    rintro ⟨x, a, b, ha, hb, hb0, rfl⟩
    exact ⟨a, b, levelRing_of_convergent_atEveryPrime ha, hb, hb0, rfl⟩

theorem isIntegral_convergentFractionSubfield_of_mem_atEveryPrime {x : bkΦAtEveryPrime hG} (hx : x ∈ bkMAtEveryPrime hG) : IsIntegral (convergentFractionSubfieldAtEveryPrime hG) x := by
  obtain ⟨G, k, hG', hk, hk0, rfl⟩ := hx
  obtain ⟨T, g, hGe, hg⟩ := hG'
  have hinv : IsIntegral (convergentFractionSubfieldAtEveryPrime hG) (toLevelFractionFieldAtEveryPrime hG k)⁻¹ := by
    have hm : (toLevelFractionFieldAtEveryPrime hG k)⁻¹ ∈ convergentFractionSubfieldAtEveryPrime hG := (convergentFractionSubfieldAtEveryPrime hG).inv_mem (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG hk)
    have := isIntegral_algebraMap (R := convergentFractionSubfieldAtEveryPrime hG) (A := bkΦAtEveryPrime hG) (x := ⟨_, hm⟩)
    exact this
  rw [div_eq_mul_inv]
  refine IsIntegral.mul ?_ hinv
  have hA : ∀ a ∈ T, D.A n D.F (ex (D.β a) (D.γ a) * g a) := fun a ha =>
    levelRing_mul_atEveryPrime (D.bracket_mem_levelRing n D.F a) (levelRing_of_convergent_atEveryPrime (hg a ha))
  rw [hGe, toLevelFractionField_sum_atEveryPrime hG T _ hA]
  refine IsIntegral.sum _ fun a ha => ?_
  rw [show ex (D.β a) (D.γ a) = D.br a from rfl, toLevelFractionField_mul_atEveryPrime hG (D.bracket_mem_levelRing n D.F a) (levelRing_of_convergent_atEveryPrime (hg a ha))]
  refine IsIntegral.mul (isIntegral_toLevelFractionField_bracket_atEveryPrime hG a) ?_
  have := isIntegral_algebraMap (R := convergentFractionSubfieldAtEveryPrime hG) (A := bkΦAtEveryPrime hG) (x := ⟨_, toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG (hg a ha)⟩)
  exact this

theorem exists_convergent_denominator_atEveryPrime (x : bkΦAtEveryPrime hG) : ∃ G k, D.A n D.F G ∧ D.IsConvergentOverSubfield n k ∧ k ≠ 0 ∧ x = toLevelFractionFieldAtEveryPrime hG G / toLevelFractionFieldAtEveryPrime hG k := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := exists_eq_toLevelFractionField_div_atEveryPrime hG x
  have hbM : toLevelFractionFieldAtEveryPrime hG b ∈ bkMAtEveryPrime hG := ⟨b, 1, hb, convergent_one_atEveryPrime, one_ne_zero, by rw [toFractionField_one_atEveryPrime, div_one]⟩
  have haM : toLevelFractionFieldAtEveryPrime hG a ∈ bkMAtEveryPrime hG := ⟨a, 1, ha, convergent_one_atEveryPrime, one_ne_zero, by rw [toFractionField_one_atEveryPrime, div_one]⟩
  have hinv : (toLevelFractionFieldAtEveryPrime hG b)⁻¹ ∈ bkMAtEveryPrime hG :=
    Subalgebra.inv_mem_of_algebraic (A := bkMAtEveryPrime hG) (x := ⟨_, hbM⟩) (isIntegral_convergentFractionSubfield_of_mem_atEveryPrime hG hbM).isAlgebraic
  have := (bkMAtEveryPrime hG).mul_mem haM hinv
  rw [← div_eq_mul_inv] at this
  exact this

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
