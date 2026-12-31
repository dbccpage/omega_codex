import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.LocalNormBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

def Lzf (Sd : Finset (RamanujanSelberg.Pl k)) (e n r L₀ : ℕ) (t : ValuationSlice k) : ℕ :=
  L₀ ^ (2 * r) * ∏ v ∈ t.support, (Ideal.absNorm v.1.asIdeal) ^ (SliceDeterminantExponent Sd e n r t v).toNat

theorem dd_nonpos_of_two_mul_le (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (hr : 2 * r ≤ 2 * n + 1) (u : RamanujanSelberg.Pl k) : dd Sd e n r u ≤ 0 := by
  unfold dd; split_ifs
  · have : (r : ℤ) - ((2 * n + 1 - r : ℕ) : ℤ) ≤ 0 := by omega
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this
  · exact le_refl 0

theorem absNorm_vOf (u : RamanujanSelberg.Pl k) : Ideal.absNorm (vOf u).1.asIdeal = Ideal.absNorm u.asIdeal := by
  rw [vOf_val']
  rcases eq_representativePlace_or_conj u with h | h
  · rw [← h]
  · conv_rhs => rw [h]
    rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

theorem norm_denominator_mul_le_one (Sd : Finset (RamanujanSelberg.Pl k)) (e n r L₀ : ℕ) (hr : 2 * r ≤ 2 * n + 1) (t : ValuationSlice k) (u : RamanujanSelberg.Pl k)
    (y : u.adicCompletion k) (hy : ‖((L₀ ^ (2 * r) : ℕ) : u.adicCompletion k) * y‖ ≤ RamanujanSelberg.q u ^ SliceDeterminantExponent Sd e n r t (vOf u)) :
    ‖((Lzf Sd e n r L₀ t : ℕ) : u.adicCompletion k) * y‖ ≤ 1 := by
  unfold Lzf
  rw [Nat.cast_mul, mul_comm ((L₀ ^ (2 * r) : ℕ) : u.adicCompletion k), mul_assoc, norm_mul, Nat.cast_prod, norm_prod]
  have hq := q_pos' u
  have hle : ∀ v ∈ t.support, ‖(((Ideal.absNorm v.1.asIdeal) ^ (SliceDeterminantExponent Sd e n r t v).toNat : ℕ) : u.adicCompletion k)‖ ≤ 1 :=
    fun v _ => Valued.toNormedField.norm_le_one_iff.2 (nat_le_one u _)
  by_cases hv : vOf u ∈ t.support
  · have hfac : ‖(((Ideal.absNorm (vOf u).1.asIdeal) ^ (SliceDeterminantExponent Sd e n r t (vOf u)).toNat : ℕ) : u.adicCompletion k)‖ ≤
        (RamanujanSelberg.q u)⁻¹ ^ (SliceDeterminantExponent Sd e n r t (vOf u)).toNat := by
      rw [Nat.cast_pow, norm_pow, absNorm_vOf]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact ArtinGaloisProofs.SliceMinorEstimates.norm_level_le_inv_q u (by exact_mod_cast Ideal.absNorm_mem u.asIdeal)
    have hprod : ∏ v ∈ t.support, ‖(((Ideal.absNorm v.1.asIdeal) ^ (SliceDeterminantExponent Sd e n r t v).toNat : ℕ) : u.adicCompletion k)‖ ≤
        (RamanujanSelberg.q u)⁻¹ ^ (SliceDeterminantExponent Sd e n r t (vOf u)).toNat := by
      rw [← Finset.mul_prod_erase _ _ hv]
      calc _ ≤ (RamanujanSelberg.q u)⁻¹ ^ (SliceDeterminantExponent Sd e n r t (vOf u)).toNat * 1 :=
            mul_le_mul hfac (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v hv' => hle v (Finset.mem_of_mem_erase hv'))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (inv_nonneg.2 hq.le) _)
        _ = _ := mul_one _
    calc _ ≤ (RamanujanSelberg.q u)⁻¹ ^ (SliceDeterminantExponent Sd e n r t (vOf u)).toNat * RamanujanSelberg.q u ^ SliceDeterminantExponent Sd e n r t (vOf u) :=
          mul_le_mul hprod hy (norm_nonneg _) (pow_nonneg (inv_nonneg.2 hq.le) _)
      _ ≤ 1 := by
          rw [inv_pow, ← zpow_natCast, inv_mul_le_iff₀ (zpow_pos hq _), mul_one]
          exact zpow_le_zpow_right₀ (q_one' u) (Int.self_le_toNat _)
  · have ht0 : t (vOf u) = 0 := Finsupp.notMem_support_iff.1 hv
    have hX : SliceDeterminantExponent Sd e n r t (vOf u) ≤ 0 := by
      unfold SliceDeterminantExponent
      rw [ht0, mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (CompatibilityTheory.add_nonpos (dd_nonpos_of_two_mul_le Sd e n r hr _) (dd_nonpos_of_two_mul_le Sd e n r hr _))
    calc _ ≤ 1 * 1 := mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hle)
          (hy.trans (zpow_le_one_of_nonpos₀ (q_one' u) hX)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end ArtinGaloisProofs.SliceLevelBound
