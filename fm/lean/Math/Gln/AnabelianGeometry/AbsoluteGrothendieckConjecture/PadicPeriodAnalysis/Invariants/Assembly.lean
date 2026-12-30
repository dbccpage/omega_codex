import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem OP_le_OP_top (S : W4Base p Cp G) (F : Subfield Cp) : S.PolydiscTateAlgebra F ≤ S.PolydiscTateAlgebra ⊤ := by
  intro k hk
  rw [W4Base.PolydiscTateAlgebra, Subring.mem_inf] at hk ⊢
  exact ⟨hk.1, fun _ => Subfield.mem_top _⟩

theorem norm_prime_pow_eq_rpow_neg (S : W4Base p Cp G) (b : ℕ) :
    ‖(p : Cp) ^ b‖ = (p : ℝ) ^ (-(b : ℝ)) := by
  rw [norm_pow, S.norm_p, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

theorem exists_eq_C_prime_pow_mul (S : W4Base p Cp G) (b : ℕ) (d : S.integralPowerSeries)
    (hd : ∀ I, ‖coeff I (d : MvPowerSeries (Fin S.g) Cp)‖ ≤ (p : ℝ) ^ (-(b : ℝ))) :
    ∃ h : S.integralPowerSeries, (d : MvPowerSeries (Fin S.g) Cp) =
      C ((p : Cp) ^ b) * (h : MvPowerSeries (Fin S.g) Cp) := by
  have hp0 : ((p : Cp) ^ b) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpn : 0 < ‖(p : Cp) ^ b‖ := norm_pos_iff.mpr hp0
  refine ⟨⟨C ((p : Cp) ^ b)⁻¹ * (d : MvPowerSeries (Fin S.g) Cp), ?_⟩, ?_⟩
  · intro I
    rw [coeff_C_mul, norm_mul, norm_inv, norm_prime_pow_eq_rpow_neg S b]
    have := hd I
    rw [← norm_prime_pow_eq_rpow_neg S b] at this ⊢
    rw [inv_mul_le_iff₀ hpn, mul_one]
    exact this
  · show (d : MvPowerSeries (Fin S.g) Cp) = C ((p : Cp) ^ b) * (C ((p : Cp) ^ b)⁻¹ * _)
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hp0, map_one, one_mul]

theorem invarianceOfSteps_thm : invarianceOfSteps := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S N hmono D exists_pow_mul_mem₂ hsn hkum hcomp htay H hH ε hε
  obtain ⟨m2, hm2, CF, b0, hcomp'⟩ := hcomp N hmono H hH
  set b : ℕ := ⌈b0⌉₊ with hbdef
  have hb : b0 ≤ (b : ℝ) := Nat.le_ceil b0
  obtain ⟨e, he⟩ := exists_pow_mul_mem₂ H hH ε hε (b : ℝ)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpe : (0 : ℝ) < ((p ^ e : ℕ) : ℝ)⁻¹ := by
    have : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos e
    positivity
  refine ⟨((p : ℝ)⁻¹) ^ (((p ^ e : ℕ) : ℝ)⁻¹), ?_, ?_⟩
  · exact Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1) hpe
  intro κ hκ hκ1 f ⟨f0, hf0⟩ hinv I hI
  obtain ⟨c, hc1, hc2, g, hg, hginv⟩ := he κ hκ hκ1 f f0 hf0 hinv
  have key : ∀ n (hn : D.n0 ≤ n), m2 ≤ n → ∃ k ∈ S.PolydiscTateAlgebra ⊤, k ≠ 0 ∧ ∃ u3 ∈ S.A m2 ⊤,
      S.snorm (S.mono 0 k * (D.j n hn g : S.Ainf) - u3) ≤ (p : ℝ) ^ (-2 : ℝ) * S.gauss k ∧
      S.snorm u3 ≤ CF * S.gauss k := by
    intro n hn hmn
    have hx : (D.j n hn g : S.Ainf) ∈ S.A n ⊤ := (D.j n hn g).2
    have hx1 : S.snorm (D.j n hn g : S.Ainf) ≤ 1 := D.j_norm n hn g
    have hσ : ∀ σ ∈ H, S.snorm (D.actA σ (D.j n hn g : S.Ainf) - (D.j n hn g : S.Ainf)) ≤
        (p : ℝ) ^ (-(b : ℝ)) := by
      intro σ hσH
      rw [D.j_equiv n hn σ g]
      obtain ⟨h, hh⟩ := exists_eq_C_prime_pow_mul S b (D.actR σ g - g) (by
        intro I'
        have := hginv σ hσH I'
        simpa using this)
      have hj := D.j_lin n hn ((p : Cp) ^ b) h (D.actR σ g - g)
        (by rw [norm_prime_pow_eq_rpow_neg S b]; exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by simp)) hh
      have hsub : (D.j n hn (D.actR σ g) : S.Ainf) - (D.j n hn g : S.Ainf) =
          (D.j n hn (D.actR σ g - g) : S.Ainf) := by
        rw [map_sub]; rfl
      rw [hsub, hj, ((hsn N n hn).2.2.1 _ (D.j n hn h).2 _), norm_prime_pow_eq_rpow_neg S b]
      have := D.j_norm n hn h
      have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(b : ℝ)) := by positivity
      calc (p : ℝ) ^ (-(b : ℝ)) * S.snorm (D.j n hn h : S.Ainf) ≤ (p : ℝ) ^ (-(b : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left this h0
        _ = _ := mul_one _
    obtain ⟨k, hk, hk0, u3, hu3, h1, h2⟩ := hcomp' b hb n (le_trans le_rfl hmn) _ hx hx1 hσ
    exact ⟨k, OP_le_OP_top S _ hk, hk0, u3, hu3, h1, h2⟩
  have hT := htay N hkum hsn e c hc1 hc2 f0 g hg m2 hm2 CF m2 key I hI
  have hf : coeff I (f : MvPowerSeries (Fin S.g) Cp) = κ * coeff I (f0 : MvPowerSeries (Fin S.g) Cp) := by
    rw [hf0, coeff_C_mul]
  rw [hf, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have ht0 : 0 ≤ ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ := norm_nonneg _
  have hne : (p ^ e : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  calc ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖
      = (‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ ^ (p ^ e : ℕ)) ^ (((p ^ e : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast ht0 hne).symm
    _ ≤ ((p : ℝ)⁻¹) ^ (((p ^ e : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) hpe.le

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
