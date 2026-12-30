import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.ShellFactorIntegrable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowBlockIntegralSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem blockUnipotent_zero₇ {A : Type} [CommRing A] {n i : ℕ} : uni (0 : Blk n i → A) = 1 := by
  apply Units.ext
  ext a b
  rw [uni_val]
  simp

theorem rp {q₀ : ℝ} (hq : 0 < q₀) (a : ℤ) (s : ℝ) : (q₀ ^ (-a)) ^ s = q₀ ^ (-(a : ℝ) * s) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hq.le]
  push_cast
  rfl

theorem half {q₀ : ℝ} (hq : 0 < q₀) (a : ℤ) : q₀ ^ (-a) = q₀ ^ (-(a : ℝ) / 2) * (q₀ ^ (-a)) ^ (((1 : ℕ) : ℝ) / 2) := by
  rw [rp hq, ← Real.rpow_add hq, ← Real.rpow_intCast]
  congr 1
  push_cast
  ring

def bb (v : Pl k) (m : ℕ) (R : ℝ) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (e' : ℤ) (x : Mx m (v.adicCompletion k)) : ℂ :=
  ex0 (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) x * restrictToDetValuation e' (TruncatedTraceCharacter₂ v m R) x

def GG (v : Pl k) (m : ℕ) (R : ℝ) (χ₀ : (v.adicCompletion k)ˣ → ℂ) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (e e₁ : ℤ) (p : v.adicCompletion k × Mx m (v.adicCompletion k)) : ℂ :=
  (((q v ^ (-(e₁ : ℝ) * m / 2) : ℝ) : ℂ) * ((q v ^ (-((e - e₁ : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (aa v R χ₀ e₁ p.1 * bb v m R f (e - e₁) p.2)

theorem F1 (Bs : AdeleComponentProperties k) (hq : 1 < q v) (m : ℕ) (R : ℝ) {χ₀ : (v.adicCompletion k)ˣ → ℂ} {f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ}
    (hf : ∀ (x : Blk (m + 1) 1 → v.adicCompletion k) τ g, f (uni x * blockScalarDiagonal 1 τ * g) = χ₀ τ * ((‖τ.val‖ ^ ((m : ℝ) / 2) : ℝ) : ℂ) * f g)
    (e e₁ : ℤ) (p : v.adicCompletion k × Mx m (v.adicCompletion k)) (hp : Valued.v p.1 = WithZero.exp (-e₁)) : FirstRowUnfoldedIntegrand v m R f e p = GG v m R χ₀ f e e₁ p := by
  obtain ⟨τ, x⟩ := p
  simp only at hp
  have q0 : 0 < q v := by linarith
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h, map_zero] at hp; exact WithZero.exp_ne_zero hp.symm
  have hτn : ‖τ‖ = q v ^ (-e₁) := ((Bs.nrm v τ).2.1 e₁).1 hp
  unfold FirstRowUnfoldedIntegrand GG aa bb
  simp only
  rw [if_pos hp]
  by_cases hu : IsUnit (of x)
  · have hiff : Valued.v (τ * (of x).det) = WithZero.exp (-e) ↔ Valued.v (of x).det = WithZero.exp (-(e - e₁)) := by
      rw [map_mul, hp, show -e = -e₁ + -(e - e₁) by ring, WithZero.exp_add]
      exact ⟨fun h => mul_left_cancel₀ WithZero.exp_ne_zero h, fun h => by rw [h]⟩
    by_cases hd : Valued.v (of x).det = WithZero.exp (-(e - e₁))
    · have hdn : ‖(of x).det‖ = q v ^ (-(e - e₁)) := ((Bs.nrm v _).2.1 _).1 hd
      rw [if_pos (hiff.2 hd), dif_pos ⟨hτ0, hu⟩]
      unfold restrictToDetValuation ex0 e0 NormalizedBlockRestriction
      rw [if_pos hd, dif_pos hu, dif_neg hτ0]
      have h1 := hf 0 (Units.mk0 τ hτ0) (lo (Nat.add_comm 1 m) hu.unit)
      rw [blockUnipotent_zero₇, one_mul] at h1
      rw [h1, mul_one, GeneralLinearGroup.val_det_apply]
      have h2 : (hu.unit : Matrix (Fin m) (Fin m) (v.adicCompletion k)) = of x := rfl
      rw [h2, Units.val_mk0, hτn, hdn, rp q0]
      have h3 := half q0 (e - e₁)
      have h4 : ((q v ^ (-(e - e₁)) : ℝ) : ℂ) = ((q v ^ (-((e - e₁ : ℤ) : ℝ) / 2) : ℝ) : ℂ) * (((q v ^ (-(e - e₁))) ^ (((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← h3]
      rw [h4, show -(e₁ : ℝ) * ((m : ℝ) / 2) = -(e₁ : ℝ) * m / 2 by ring]
      ring
    · rw [if_neg (fun h => hd (hiff.1 h))]
      unfold restrictToDetValuation
      rw [if_neg hd]; ring
  · have hd : (of x).det = 0 := by
      by_contra h
      exact hu ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    rw [hd, mul_zero, map_zero, if_neg (WithZero.exp_ne_zero).symm]
    unfold ex0
    rw [dif_neg hu]; ring

theorem F2 (m : ℕ) (R : ℝ) (χ₀ : (v.adicCompletion k)ˣ → ℂ) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ)
    (e e₁ : ℤ) (p : v.adicCompletion k × Mx m (v.adicCompletion k)) (hp : Valued.v p.1 ≠ WithZero.exp (-e₁)) : GG v m R χ₀ f e e₁ p = 0 := by
  unfold GG aa
  rw [if_neg hp]; ring

theorem aa0 (Bs : AdeleComponentProperties k) {R : ℝ} (χ₀ : (v.adicCompletion k)ˣ → ℂ) {e₁ : ℤ} (h : ¬ q v ^ (-e₁) ≤ R) : aa v R χ₀ e₁ = 0 := by
  funext τ
  unfold aa
  split_ifs with h1 h2
  · exact absurd (((Bs.nrm v τ).2.1 e₁).1 h1 ▸ h2) h
  · simp
  · rfl

theorem aaI (Bs : AdeleComponentProperties k) (μ : Measure (v.adicCompletion k)) (R : ℝ) (χ₀ : (v.adicCompletion k)ˣ → ℂ) (e₁ : ℤ) :
    ∫ τ, aa v R χ₀ e₁ τ ∂μ = if q v ^ (-e₁) ≤ R then ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)}, psi (ev v x) * e0 v χ₀ x ∂μ else 0 := by
  split_ifs with h
  · have hms : MeasurableSet {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)} := by
      have : {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)} = {x | ‖x‖ = q v ^ (-e₁)} := by
        ext x; exact (Bs.nrm v x).2.1 e₁
      rw [this]; exact measurableSet_eq_fun continuous_norm.measurable measurable_const
    rw [← integral_indicator hms]
    congr 1
    funext τ
    unfold aa Set.indicator
    simp only [Set.mem_setOf_eq]
    split_ifs with h1 h2
    · rfl
    · exact absurd (((Bs.nrm v τ).2.1 e₁).1 h1 ▸ h) h2
    · rfl
  · rw [aa0 Bs χ₀ h]; simp

end GeneralLinearForms.Proofs₂.RowBlockIntegralSecondPart
