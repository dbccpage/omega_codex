import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.LinearIndependence
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LogarithmicDerivation

abbrev PS (O : Type) [CommRing O] (d : ℕ) : Type := MvPowerSeries (Fin d) O
abbrev PowerSeriesFractionField (O : Type) [CommRing O] [IsDomain O] (d : ℕ) : Type := FractionRing (PS O d)

def dn {O : Type} [CommRing O] [IsDomain O] {d : ℕ} (l : Fin d) : PS O d →+* TrivSqZeroExt (PowerSeriesFractionField O d) (PowerSeriesFractionField O d) where
  toFun a := TrivSqZeroExt.inl (algebraMap (PS O d) (PowerSeriesFractionField O d) a) +
    TrivSqZeroExt.inr (algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, Algebra.smul_def (R := PS O d) (A := PowerSeriesFractionField O d)]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [Algebra.smul_def (R := PS O d) (A := PowerSeriesFractionField O d)]

theorem dn_fst {O : Type} [CommRing O] [IsDomain O] {d : ℕ} (l : Fin d) (a : PS O d) :
    (dn l a).fst = algebraMap (PS O d) (PowerSeriesFractionField O d) a := by simp [dn]

theorem dn_snd {O : Type} [CommRing O] [IsDomain O] {d : ℕ} (l : Fin d) (a : PS O d) :
    (dn l a).snd = algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l a) := by simp [dn, Algebra.smul_def (R := PS O d) (A := PowerSeriesFractionField O d)]

theorem ev_id {O : Type} [CommRing O] [IsDomain O] {d N : ℕ} (c : Fin N → PS O d) (l : Fin d) (i : Fin N)
    (z : PowerSeriesFractionField O d) (hz : algebraMap (PS O d) (PowerSeriesFractionField O d) (c i) * z = 1) :
    ∑ k : Fin N, z ^ ((k : ℕ) + 1) * algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l
      ((∏ j, (1 - Polynomial.C (c j) * Polynomial.X)).coeff ((k : ℕ) + 1))) =
      -(z * algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l (c i))) *
        ∏ j ∈ Finset.univ.erase i, (1 - algebraMap (PS O d) (PowerSeriesFractionField O d) (c j) * z) := by
  set F := ∏ j, (1 - Polynomial.C (c j) * Polynomial.X) with hF
  have hdeg : F.natDegree < N + 1 := by
    have : F.natDegree ≤ N := by
      rw [hF]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    omega
  have e1 := Polynomial.eval₂_eq_sum_range' (dn l) hdeg (TrivSqZeroExt.inl z)
  have e2 : Polynomial.eval₂ (dn l) (TrivSqZeroExt.inl z) F =
      ∏ j, (1 - dn l (c j) * TrivSqZeroExt.inl z) := by
    simp [hF, Polynomial.eval₂_finsetProd]
  have h0 : F.coeff 0 = 1 := by
    simp [hF, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have s1 := congrArg TrivSqZeroExt.snd e1
  rw [e2, TrivSqZeroExt.snd_sum, Finset.sum_range_succ', h0] at s1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at s1
  have hfst : ∀ (a : PS O d), (dn l a * TrivSqZeroExt.inl z).fst = algebraMap (PS O d) (PowerSeriesFractionField O d) a * z := by
    intro a; simp [dn_fst]
  have hsnd : ∀ (a : PS O d) (n : ℕ), (dn l a * TrivSqZeroExt.inl z ^ n).snd =
      z ^ n * algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l a) := by
    intro a n; rw [TrivSqZeroExt.inl_pow]; simp [dn_snd, dn_fst]; ring
  have hprod : (∏ j ∈ Finset.univ.erase i, (1 - dn l (c j) * TrivSqZeroExt.inl z)).fst =
      ∏ j ∈ Finset.univ.erase i, (1 - algebraMap (PS O d) (PowerSeriesFractionField O d) (c j) * z) := by
    rw [← TrivSqZeroExt.fstHom_apply (S := PowerSeriesFractionField O d), map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [dn_fst]
  rw [TrivSqZeroExt.snd_mul, hprod] at s1
  simp only [hsnd, map_one, pow_zero, mul_one, TrivSqZeroExt.snd_one, add_zero] at s1
  have hfi : (1 - dn l (c i) * TrivSqZeroExt.inl z).fst = 0 := by
    rw [TrivSqZeroExt.fst_sub, hfst, hz]; simp
  have hsi : (1 - dn l (c i) * TrivSqZeroExt.inl z).snd =
      -(z * algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l (c i))) := by
    have := hsnd (c i) 1
    rw [pow_one] at this
    rw [TrivSqZeroExt.snd_sub, this]; simp
  rw [hfi, hsi, zero_smul, zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at s1
  rw [← Finset.sum_range (fun k => z ^ (k + 1) * algebraMap (PS O d) (PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l (F.coeff (k + 1))))]
  rw [← s1]

end ArtinGaloisProofs.LogarithmicDerivation
