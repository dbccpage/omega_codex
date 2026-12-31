import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem constantCoeff_powerSeriesFamilyIterate₂ (k : ℕ) (i : Fin S.g) : constantCoeff (S.powerSeriesFamilyIterate L.pp k i) = 0 := by
  induction k generalizing i with
  | zero => simp [W4Base.powerSeriesFamilyIterate]
  | succ k ih =>
    simp only [W4Base.powerSeriesFamilyIterate]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih (L.leafSeriesConstantCoeff i)

theorem hasSubst_pp : HasSubst L.pp := hasSubst_of_constantCoeff_zero L.leafSeriesConstantCoeff

theorem hasSubst_powerSeriesFamilyIterate₂ (k : ℕ) : HasSubst (S.powerSeriesFamilyIterate L.pp k) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_powerSeriesFamilyIterate₂ k)

theorem subst_isogenyIterate_succ (k : ℕ) (f : MvPowerSeries (Fin S.g) Cp) :
    subst (S.powerSeriesFamilyIterate L.pp (k + 1)) f = subst (S.powerSeriesFamilyIterate L.pp k) (subst L.pp f) := by
  rw [subst_comp_subst_apply hasSubst_pp (hasSubst_powerSeriesFamilyIterate₂ k)]
  rfl

theorem subst_isogenyIterate_zero (f : MvPowerSeries (Fin S.g) Cp) : subst (S.powerSeriesFamilyIterate L.pp 0) f = f := by
  have : S.powerSeriesFamilyIterate L.pp 0 = fun i => (X i : MvPowerSeries (Fin S.g) Cp) := rfl
  rw [this, subst_self]; rfl

theorem subst_isogenyIterate_mul (k : ℕ) (f h : MvPowerSeries (Fin S.g) Cp) :
    subst (S.powerSeriesFamilyIterate L.pp k) (f * h) = subst (S.powerSeriesFamilyIterate L.pp k) f * subst (S.powerSeriesFamilyIterate L.pp k) h :=
  subst_mul (hasSubst_powerSeriesFamilyIterate₂ k) f h

theorem subst_isogenyIterate_add (k : ℕ) (f h : MvPowerSeries (Fin S.g) Cp) :
    subst (S.powerSeriesFamilyIterate L.pp k) (f + h) = subst (S.powerSeriesFamilyIterate L.pp k) f + subst (S.powerSeriesFamilyIterate L.pp k) h :=
  subst_add (hasSubst_powerSeriesFamilyIterate₂ k) f h

theorem subst_isogenyIterate_C (k : ℕ) (c : Cp) :
    subst (S.powerSeriesFamilyIterate L.pp k) (C c : MvPowerSeries (Fin S.g) Cp) = C c := by
  rw [← coe_substAlgHom (hasSubst_powerSeriesFamilyIterate₂ k)]
  have : (C c : MvPowerSeries (Fin S.g) Cp) = algebraMap Cp _ c := rfl
  rw [this, AlgHom.commutes]

variable {Y : leafFunctionData S L}

theorem lat0_smul (k : ℕ) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) :
    ((p : ℚ_[p]) ^ k) • a ∈ S.lat 0 := by
  intro i
  have h1 : ‖((p : ℚ_[p]) ^ k)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Padic.norm_p_lt_one.le)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖(p : ℚ_[p]) ^ k‖ * ‖a i‖ ≤ 1 * ((p : ℝ) ^ (0 : ℕ)) :=
        mul_le_mul h1 (ha i) (norm_nonneg _) zero_le_one
    _ = (p : ℝ) ^ (0 : ℕ) := one_mul _

theorem subst_isogenyIterate_ua (k : ℕ) (a : padicRationalSpace p S.h) (ha : a ∈ S.lat 0) :
    subst (S.powerSeriesFamilyIterate L.pp k) (Y.ua a) = Y.ua (((p : ℚ_[p]) ^ k) • a) := by
  induction k generalizing a with
  | zero => rw [subst_isogenyIterate_zero]; simp
  | succ k ih =>
    have hp : ((p : ℚ_[p]) ^ 1) • a ∈ S.lat 0 := lat0_smul 1 ha
    rw [pow_one] at hp
    rw [subst_isogenyIterate_succ, Y.unit_subst_mulP a ha, ih _ hp, smul_smul, pow_succ]

theorem subst_isogenyIterate_C_mul (k : ℕ) (c : Cp) (f : MvPowerSeries (Fin S.g) Cp) :
    subst (S.powerSeriesFamilyIterate L.pp k) (C c * f) = C c * subst (S.powerSeriesFamilyIterate L.pp k) f := by
  rw [subst_isogenyIterate_mul, subst_isogenyIterate_C]

theorem vectorFieldDerivation_subst_isogenyIterate (k : ℕ) (f : MvPowerSeries (Fin S.g) Cp) :
    vectorFieldDerivation Y.gc (subst (S.powerSeriesFamilyIterate L.pp k) f) =
      C ((p : Cp) ^ k) * subst (S.powerSeriesFamilyIterate L.pp k) (vectorFieldDerivation Y.gc f) := by
  induction k generalizing f with
  | zero => simp [subst_isogenyIterate_zero]
  | succ k ih =>
    rw [subst_isogenyIterate_succ, ih, Y.dprime_mulP_pullback, subst_isogenyIterate_C_mul, ← mul_assoc, ← map_mul, ← pow_succ,
      subst_isogenyIterate_succ]

theorem ds_subst_isogenyIterate (k : ℕ) (f : MvPowerSeries (Fin S.g) Cp) :
    Y.ds (subst (S.powerSeriesFamilyIterate L.pp k) f) =
      C ((p : Cp) ^ k) * subst (S.powerSeriesFamilyIterate L.pp k) (Y.ds f) := by
  rw [Y.derivationEq, Y.derivationEq, vectorFieldDerivation_subst_isogenyIterate, subst_isogenyIterate_C_mul]
  ring

theorem act_subst_isogenyIterate (k : ℕ) (σ : G) (f : MvPowerSeries (Fin S.g) Cp) :
    Y.act σ (subst (S.powerSeriesFamilyIterate L.pp k) f) = subst (S.powerSeriesFamilyIterate L.pp k) (Y.act σ f) := by
  induction k generalizing f with
  | zero => simp [subst_isogenyIterate_zero]
  | succ k ih => rw [subst_isogenyIterate_succ, ih, Y.mulP_act, subst_isogenyIterate_succ]

instance neZero_prime_pow₃ (j : ℕ) : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

def representativeCarry (h j : ℕ) (κ ν : Fin h → Fin (p ^ j)) : padicRationalSpace p h :=
  fun i => ((((κ i : ℕ) + (ν i : ℕ)) / p ^ j : ℕ) : ℚ_[p])

theorem natCast_vector_mem_lat_zero (v : Fin S.h → ℕ) :
    ((fun i => ((v i : ℕ) : ℚ_[p])) : padicRationalSpace p S.h) ∈ S.lat 0 := by
  intro i
  have h1 := Padic.norm_int_le_one (p := p) (v i : ℤ)
  simp only [Int.cast_natCast] at h1
  simpa using h1

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
