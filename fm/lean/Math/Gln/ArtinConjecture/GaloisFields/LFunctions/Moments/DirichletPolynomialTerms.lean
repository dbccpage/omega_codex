import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_moments
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] [IsCMField k]

theorem two_le_q (w : RamanujanSelberg.Pl k) : (2 : ℝ) ≤ RamanujanSelberg.q w := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  show ((2 : ℕ) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
  exact_mod_cast (show 2 ≤ Ideal.absNorm w.asIdeal by omega)

theorem q_pos (w : RamanujanSelberg.Pl k) : (0 : ℝ) < RamanujanSelberg.q w := lt_of_lt_of_le two_pos (two_le_q w)

theorem T_pos (Tw : Tower k) (e : ℕ) : 0 < Tw.T e := Finset.prod_pos fun w _ => pow_pos (q_pos w) e

theorem finite_primePowerPairs_le (Tw : Tower k) (Y : ℝ) : {p : PS Tw | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y}.Finite := by
  have h : {w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} | RamanujanSelberg.q w.1 ≤ Y}.Finite := by
    refine ((Ideal.finite_setOfPred_absNorm_le ⌊Y⌋₊).preimage (f := fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => w.1.asIdeal)
      (fun a _ b _ e => Subtype.ext (HeightOneSpectrum.ext e))).subset fun w hw => ?_
    exact Nat.le_floor hw
  refine (h.prod (Set.finite_Iic ⌈Y⌉₊)).subset fun p hp => ⟨?_, ?_⟩
  · exact (le_self_pow₀ (by linarith [two_le_q p.1.1]) hp.1.ne').trans hp.2
  · refine Set.mem_Iic.2 (Nat.cast_le.1 ((?_ : (p.2 : ℝ) ≤ Y).trans (Nat.le_ceil Y)))
    calc (p.2 : ℝ) ≤ ((2 ^ p.2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      _ = (2 : ℝ) ^ p.2 := by push_cast; rfl
      _ ≤ RamanujanSelberg.q p.1.1 ^ p.2 := pow_le_pow_left₀ (by norm_num) (two_le_q _) _
      _ ≤ Y := hp.2

def bb (Tw : Tower k) (Δ : Dat k) (u : ℂ) (p : PS Tw) : ℂ :=
  Δ p.1.1 p.2 / ((p.2 : ℂ) * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (p.2 * (1 / 2 + u)))

theorem norm_polynomialWeight_eq (Tw : Tower k) (Δ : Dat k) (u : ℂ) (p : PS Tw) :
    ‖bb Tw Δ u p‖ = ‖Δ p.1.1 p.2‖ / ((p.2 : ℝ) * RamanujanSelberg.q p.1.1 ^ ((p.2 : ℝ) * (1 / 2 + u.re))) := by
  rw [bb, norm_div, norm_mul, norm_natCast, norm_cpow_eq_rpow_re_of_pos (q_pos _)]
  simp

theorem norm_polynomialWeight_antitone (Tw : Tower k) (Δ : Dat k) {u v : ℂ} (huv : u.re ≤ v.re) (p : PS Tw) :
    ‖bb Tw Δ v p‖ ≤ ‖bb Tw Δ u p‖ := by
  rw [norm_polynomialWeight_eq, norm_polynomialWeight_eq]
  rcases Nat.eq_zero_or_pos p.2 with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ RamanujanSelberg.q p.1.1 := by linarith [two_le_q p.1.1]
    have := q_pos p.1.1
    gcongr

theorem coeff_mul_cpow_eq_polynomialWeight_mul_sub (Tw : Tower k) (Δ : Dat k) (t t' : Tw.Dat) (u : ℂ) (p : PS Tw) :
    co Tw Δ t t' p.1 p.2 * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(p.2 * u)) =
      bb Tw Δ u p * (ps (t p.1) p.2 - ps (t' p.1) p.2) := by
  have hq : ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (q_pos p.1.1).ne'
  have e : ((RamanujanSelberg.q p.1.1 ^ ((p.2 : ℝ) / 2) : ℝ) : ℂ) = ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ ((p.2 : ℂ) / 2) := by
    rw [Complex.ofReal_cpow (q_pos _).le]; simp
  rw [co, bb, e, show (p.2 : ℂ) * (1 / 2 + u) = (p.2 : ℂ) / 2 + p.2 * u by ring, cpow_add _ _ hq, cpow_neg]
  field_simp

end ArtinGaloisProofs.e_moments
