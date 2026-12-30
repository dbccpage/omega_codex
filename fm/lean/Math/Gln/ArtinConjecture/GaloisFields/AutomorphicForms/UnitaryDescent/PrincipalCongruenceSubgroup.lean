import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.UnramifiedAboveP
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
set_option autoImplicit false
open scoped Classical NumberField
open NumberField

namespace ArtinGaloisProofs.UnitaryDescentSetup

theorem le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le'
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

section tors
variable {k : Type} [Field k] [NumberField k] {w : AdelicSymplecticBasics.Pl k}

theorem unif_lt_one : ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif]
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem unif_pos : 0 < ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w)‖ :=
  norm_pos_iff.2 (Units.ne_zero _)

theorem le_unif {x : AdelicSymplecticBasics.Fv k w} (hx : ‖x‖ < 1) : ‖x‖ ≤ ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w)‖ := by
  rw [Valued.toNormedField.norm_le_iff, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif]
  rw [Valued.toNormedField.norm_lt_one_iff] at hx
  exact le_exp_neg_one hx

theorem v_nat (m : ℕ) : Valued.v ((m : AdelicSymplecticBasics.Fv k w)) = w.intValuation (m : 𝓞 k) := by
  have := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := k) w (m : 𝓞 k)
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at this
  rw [← this]
  congr 1
  first | norm_cast | simp | (exact (map_natCast (algebraMap (𝓞 k) (AdelicSymplecticBasics.Fv k w)) m).symm)

theorem unif_le_p {p : ℕ} (hp0 : p ≠ 0) (hpw2 : (p : 𝓞 k) ∉ w.asIdeal ^ 2) :
    ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w)‖ ≤ ‖((p : AdelicSymplecticBasics.Fv k w))‖ := by
  rw [Valued.toNormedField.norm_le_iff, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, v_nat]
  have h2 : ¬ w.intValuation (p : 𝓞 k) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := fun h =>
    hpw2 ((IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ _).1 h)
  push_neg at h2
  have h0 : w.intValuation (p : 𝓞 k) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h2)
  rw [← WithZero.exp_log h0] at h2 ⊢
  rw [WithZero.exp_lt_exp] at h2
  rw [WithZero.exp_le_exp]; push_cast at h2; omega

theorem norm_l {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : l ≠ p) (hpw : (p : 𝓞 k) ∈ w.asIdeal) :
    ‖((l : AdelicSymplecticBasics.Fv k w))‖ = 1 := by
  have hv : Valued.v ((l : AdelicSymplecticBasics.Fv k w)) = 1 := by
    rw [v_nat]
    have hnot : (l : 𝓞 k) ∉ w.asIdeal := by
      intro hlw
      have hcop : Nat.Coprime l p := (Nat.coprime_primes hl hp).2 hne
      have hg := Nat.gcd_eq_gcd_ab l p
      rw [hcop.gcd_eq_one] at hg
      have h1' : (1 : 𝓞 k) = (l : 𝓞 k) * (Nat.gcdA l p : 𝓞 k) + (p : 𝓞 k) * (Nat.gcdB l p : 𝓞 k) := by
        have := congrArg (Int.cast : ℤ → 𝓞 k) hg
        push_cast at this
        exact this
      apply w.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, h1']
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hlw) (w.asIdeal.mul_mem_right _ hpw)
    have := (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := k) (v := w)).2 hnot
    rwa [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at this
  apply le_antisymm
  · exact (Valued.toNormedField.norm_le_one_iff).2 hv.le
  · by_contra h
    push_neg at h
    rw [Valued.toNormedField.norm_lt_one_iff, hv] at h
    exact lt_irrefl _ h


variable {N : ℕ}

theorem int_integralGLSubgroup {g : AutomorphicComparison.GLv (Fin N) w} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (i j : Fin N) :
    ‖(g : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) i j‖ ≤ 1 :=
  (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hg).1 i j

theorem q_le_one : (SymplecticTransfer.qv w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le

def H1 (w : AdelicSymplecticBasics.Pl k) (N : ℕ) : Subgroup (AutomorphicComparison.GLv (Fin N) w) where
  carrier := {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧
    ∀ i j, ‖((g : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹}
  one_mem' := ⟨one_mem _, fun i j => by simp; exact le_trans zero_le_one (SymplecticTransfer.one_lt_residueCard₇ w).le⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun i j => ?_⟩
    have e : ((a * b : AutomorphicComparison.GLv (Fin N) w) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1 =
        ((a : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1) * ((b : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1) +
        ((a : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1) + ((b : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
    have hq := q_le_one (w := w)
    have hq0 : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (le_trans zero_le_one (SymplecticTransfer.one_lt_residueCard₇ w).le)
    have hs : ‖∑ l, ((a : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1) i l *
        ((b : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1) l j‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hq0
      intro l _
      rw [norm_mul]
      calc _ ≤ (SymplecticTransfer.qv w)⁻¹ * (SymplecticTransfer.qv w)⁻¹ := mul_le_mul (ha' i l) (hb' l j) (norm_nonneg _) hq0
        _ ≤ (SymplecticTransfer.qv w)⁻¹ * 1 := mul_le_mul_of_nonneg_left hq hq0
        _ = _ := mul_one _
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs (ha' i j))) (hb' i j))
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, fun i j => ?_⟩
    have e : ((a⁻¹ : AutomorphicComparison.GLv (Fin N) w) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1 =
        -(((a⁻¹ : AutomorphicComparison.GLv (Fin N) w) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) *
          ((a : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    have hq0 : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (le_trans zero_le_one (SymplecticTransfer.one_lt_residueCard₇ w).le)
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hq0
    intro l _
    rw [norm_mul]
    calc _ ≤ 1 * (SymplecticTransfer.qv w)⁻¹ := mul_le_mul (int_integralGLSubgroup (inv_mem ha) i l) (ha' l j) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem Km_one_le_H1 : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1 ≤ H1 w N :=
  (Subgroup.closure_le _).2 fun x hx => ⟨hx.1, fun i j => by simpa using hx.2 i j⟩

end tors
end ArtinGaloisProofs.UnitaryDescentSetup
