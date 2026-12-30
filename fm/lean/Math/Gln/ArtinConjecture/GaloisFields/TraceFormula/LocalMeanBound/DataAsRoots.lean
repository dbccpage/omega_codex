import Gln.ArtinConjecture.GaloisFields.MeasureTheory.LocalMean.PairsAbovePlace
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeanBound.PowerSumRootBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalTraceVariables
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers

theorem roots_card {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) :
    (roots f w).card ≤ f.n := by
  unfold roots
  split_ifs with h h'
  · exact h.choose_spec.1.le
  · refine (Polynomial.card_roots' _).trans ?_
    rw [LinearMap.charpoly_natDegree]
    exact (Submodule.finrank_le _).trans (by simp)
  · simp

theorem sqrt_pow' (q : ℝ) (hq : 0 ≤ q) (m : ℕ) : Real.sqrt (q ^ m) = Real.sqrt q ^ m := by
  rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hq m) (pow_nonneg (Real.sqrt_nonneg q) m), ← mul_pow,
    Real.mul_self_sqrt hq]

theorem dat_form {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (p : (places k).P) :
    normalizedPowerSumDatum f p = (((roots f (wOf p)).map (· / (Real.sqrt ((places k).q (pl p)) : ℂ))).map
      (· ^ deg p)).sum / (Real.sqrt (deg p : ℕ) : ℂ) := by
  have hq := ArtinGaloisProofs.g1true.absNorm_wOf p
  have hd : deg p ≠ 0 := p.1.2.2.ne_zero
  have hA : Ideal.absNorm (wOf p).asIdeal = (places k).q (pl p) :=
    Nat.pow_left_injective hd (hq.symm.trans (show nm p = (places k).q (pl p) ^ deg p from rfl))
  unfold normalizedPowerSumDatum
  rw [hA, Multiset.map_map]
  have hsq : Real.sqrt ((deg p : ℝ) * (((places k).q (pl p) : ℕ) : ℝ) ^ deg p) =
      Real.sqrt (deg p : ℕ) * Real.sqrt ((places k).q (pl p) : ℕ) ^ deg p := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), sqrt_pow' _ (Nat.cast_nonneg _)]
  rw [hsq]
  push_cast
  simp only [Function.comp_def, div_eq_mul_inv, mul_inv, mul_pow]
  rw [Multiset.sum_map_mul_right]
  ring

theorem local_data_as_roots : DatumIsPowerSumOfRoots := by
  intro hB hPl k _ _ k' L K _ _ hS T gc hbase R π hπ v
  obtain ⟨K₁, hK⟩ := (hB k k' L K hS T gc hbase).1 R
  have hq2 : 2 ≤ (base T).q v := (hPl k).1 v
  have hq0 : (0 : ℝ) < (base T).q v := by exact_mod_cast (by omega : 0 < (base T).q v)
  set r : PlaceSide ((base T).split v) → Multiset ℂ := fun s =>
    (roots π.out.1 (wOf (mkP v s 1))).map (· / (Real.sqrt ((base T).q v) : ℂ)) with hr
  have hform : ∀ (p : (base T).P) (h : pl p = v), (base T).dat π p =
      ((r ⟨p.1.2.1, fun hs => h ▸ p.2 hs⟩).map (· ^ deg p)).sum / (Real.sqrt (deg p : ℕ) : ℂ) := by
    intro p h
    subst h
    show normalizedPowerSumDatum π.out.1 p = _
    rw [dat_form π.out.1 p]
    rfl
  refine ⟨r, fun s => ?_, fun s β hβ => ?_, hform⟩
  · exact (Multiset.card_map _ _).le.trans (roots_card _ _)
  · refine root_le (r s) K₁ _ (Real.rpow_pos_of_pos hq0 _) (fun m hm => ?_) β hβ
    have hp : (base T).dat π (mkP v s ⟨m, hm⟩) = ((r s).map (· ^ m)).sum / (Real.sqrt (m : ℕ) : ℂ) :=
      hform (mkP v s ⟨m, hm⟩) rfl
    have hb := hK π (mkP v s ⟨m, hm⟩) hπ
    have hsm : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    have hS : ((r s).map (· ^ m)).sum = (base T).dat π (mkP v s ⟨m, hm⟩) * (Real.sqrt (m : ℕ) : ℂ) := by
      rw [hp, div_mul_cancel₀]
      exact_mod_cast hsm.ne'
    have hnm : ((nm (mkP v s ⟨m, hm⟩) : ℕ) : ℝ) ^ (-th R) = (((base T).q v : ℝ) ^ (-th R)) ^ m := by
      rw [show nm (mkP v s ⟨m, hm⟩) = (base T).q v ^ m from rfl, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hq0.le, mul_comm, Real.rpow_mul hq0.le, Real.rpow_natCast]
    rw [hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnm] at hb
    calc _ ≤ K₁ * (((base T).q v : ℝ) ^ (-th R)) ^ m * Real.sqrt m :=
          mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
      _ = _ := by ring
end ArtinGaloisProofs.LocalTraceVariables
