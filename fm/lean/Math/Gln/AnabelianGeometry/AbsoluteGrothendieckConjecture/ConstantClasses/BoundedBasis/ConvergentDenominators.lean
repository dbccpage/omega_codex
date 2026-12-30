import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ConvergentFractions

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ}

theorem norm_beta_pow_smul (D : PB p h) (k : ℕ) (a : Fin h → ℤ_[p]) :
    ‖D.β ((p : ℤ_[p]) ^ k • a)‖ = ((p : ℝ)⁻¹) ^ k * ‖D.β a‖ := by
  rw [(D.β_smul _ a).1, norm_mul, D.norm_embedding_padicInt, norm_pow, PadicInt.norm_p]

theorem denominators_expConvergenceRadius_pos (p : ℕ) [Fact p.Prime] : 0 < expConvergenceRadius p :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem exists_Tn_pow_smul (D : PB p h) (n : ℕ) (a : Fin h → ℤ_[p]) : ∃ k : ℕ, D.InLevelSublattice n ((p : ℤ_[p]) ^ k • a) := by
  have hom : 0 < expConvergenceRadius p := denominators_expConvergenceRadius_pos p
  have hr := D.r_pos n
  have hb : 0 ≤ ‖D.β a‖ := norm_nonneg _
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hom (by positivity : 0 < D.r n * ‖D.β a‖ + 1)) hp1
  refine ⟨k, ?_⟩
  show D.r n * ‖D.β ((p : ℤ_[p]) ^ k • a)‖ < expConvergenceRadius p
  rw [norm_beta_pow_smul, lt_div_iff₀ (by positivity)] at *
  have h1 : 0 ≤ ((p : ℝ)⁻¹) ^ k := pow_nonneg hp0 k
  nlinarith

theorem br_nsmul (N : ℕ) (a : Fin h → ℤ_[p]) : D.br (N • a) = D.br a ^ N := by
  induction N with
  | zero => rw [zero_smul, pow_zero, D.bracket_zero₂]
  | succ N ih => rw [succ_nsmul, D.bracket_add₃, ih, pow_succ]

variable (hG : spectralNormMultiplicative D n)

theorem isIntegral_toLevelFractionField_bracket (a : Fin h → ℤ_[p]) : IsIntegral (convergentFractionSubfield hG) (toLevelFractionField hG (D.br a)) := by
  obtain ⟨k, hk⟩ := exists_Tn_pow_smul D n a
  set N : ℕ := p ^ k with hN
  have hN0 : N ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have he : (p : ℤ_[p]) ^ k • a = N • a := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], hN]
    push_cast
    rfl
  have hO : D.IsConvergentOverSubfield n (D.br a ^ N) := by
    rw [← br_nsmul, ← he]
    exact (D.br_OP_and_ga_eq_one n hk).1
  refine ⟨X ^ N - C ⟨toLevelFractionField hG (D.br a ^ N), toLevelFractionField_mem_convergentFractionSubfield hG hO⟩, monic_X_pow_sub_C _ hN0, ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]
  show toLevelFractionField hG (D.br a) ^ N - toLevelFractionField hG (D.br a ^ N) = 0
  rw [toLevelFractionField_pow hG (D.bracket_mem_levelRing n D.F a), sub_self]

def bkM : Subalgebra (convergentFractionSubfield hG) (bkΦ hG) where
  carrier := {x | ∃ G k, D.A n D.F G ∧ D.IsConvergentOverSubfield n k ∧ k ≠ 0 ∧ x = toLevelFractionField hG G / toLevelFractionField hG k}
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * c, b * d, levelRing_mul ha hc, convergent_mul hb hd, mul_ne_zero hb0 hd0, ?_⟩
    rw [toLevelFractionField_mul hG ha hc, toLevelFractionField_mul hG (levelRing_of_convergent hb) (levelRing_of_convergent hd), div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, b * d, levelRing_add (levelRing_mul ha (levelRing_of_convergent hd)) (levelRing_mul (levelRing_of_convergent hb) hc), convergent_mul hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    have hb1 : toLevelFractionField hG b ≠ 0 := fun h0 => hb0 ((toLevelFractionField_eq_zero_iff hG (levelRing_of_convergent hb)).1 h0)
    have hd1 : toLevelFractionField hG d ≠ 0 := fun h0 => hd0 ((toLevelFractionField_eq_zero_iff hG (levelRing_of_convergent hd)).1 h0)
    rw [div_add_div _ _ hb1 hd1, toLevelFractionField_add hG (levelRing_mul ha (levelRing_of_convergent hd)) (levelRing_mul (levelRing_of_convergent hb) hc),
      toLevelFractionField_mul hG ha (levelRing_of_convergent hd), toLevelFractionField_mul hG (levelRing_of_convergent hb) hc, toLevelFractionField_mul hG (levelRing_of_convergent hb) (levelRing_of_convergent hd)]
  algebraMap_mem' := by
    rintro ⟨x, a, b, ha, hb, hb0, rfl⟩
    exact ⟨a, b, levelRing_of_convergent ha, hb, hb0, rfl⟩

theorem isIntegral_convergentFractionSubfield_of_mem {x : bkΦ hG} (hx : x ∈ bkM hG) : IsIntegral (convergentFractionSubfield hG) x := by
  obtain ⟨G, k, hG', hk, hk0, rfl⟩ := hx
  obtain ⟨T, g, hGe, hg⟩ := hG'
  have hinv : IsIntegral (convergentFractionSubfield hG) (toLevelFractionField hG k)⁻¹ := by
    have hm : (toLevelFractionField hG k)⁻¹ ∈ convergentFractionSubfield hG := (convergentFractionSubfield hG).inv_mem (toLevelFractionField_mem_convergentFractionSubfield hG hk)
    have := isIntegral_algebraMap (R := convergentFractionSubfield hG) (A := bkΦ hG) (x := ⟨_, hm⟩)
    exact this
  rw [div_eq_mul_inv]
  refine IsIntegral.mul ?_ hinv
  have hA : ∀ a ∈ T, D.A n D.F (ex (D.β a) (D.γ a) * g a) := fun a ha =>
    levelRing_mul (D.bracket_mem_levelRing n D.F a) (levelRing_of_convergent (hg a ha))
  rw [hGe, toLevelFractionField_sum hG T _ hA]
  refine IsIntegral.sum _ fun a ha => ?_
  rw [show ex (D.β a) (D.γ a) = D.br a from rfl, toLevelFractionField_mul hG (D.bracket_mem_levelRing n D.F a) (levelRing_of_convergent (hg a ha))]
  refine IsIntegral.mul (isIntegral_toLevelFractionField_bracket hG a) ?_
  have := isIntegral_algebraMap (R := convergentFractionSubfield hG) (A := bkΦ hG) (x := ⟨_, toLevelFractionField_mem_convergentFractionSubfield hG (hg a ha)⟩)
  exact this

theorem exists_convergent_denominator (x : bkΦ hG) : ∃ G k, D.A n D.F G ∧ D.IsConvergentOverSubfield n k ∧ k ≠ 0 ∧ x = toLevelFractionField hG G / toLevelFractionField hG k := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := exists_eq_toLevelFractionField_div hG x
  have hbM : toLevelFractionField hG b ∈ bkM hG := ⟨b, 1, hb, convergent_one, one_ne_zero, by rw [toFractionField_one, div_one]⟩
  have haM : toLevelFractionField hG a ∈ bkM hG := ⟨a, 1, ha, convergent_one, one_ne_zero, by rw [toFractionField_one, div_one]⟩
  have hinv : (toLevelFractionField hG b)⁻¹ ∈ bkM hG :=
    Subalgebra.inv_mem_of_algebraic (A := bkM hG) (x := ⟨_, hbM⟩) (isIntegral_convergentFractionSubfield_of_mem hG hbM).isAlgebraic
  have := (bkM hG).mul_mem haM hinv
  rw [← div_eq_mul_inv] at this
  exact this

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
