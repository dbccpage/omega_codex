import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.LandauSummability
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InverseRootBound
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open NumberField Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4b
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem card_roots {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) :
    Multiset.card (roots f w) ≤ f.n := by
  unfold roots
  split_ifs with h h'
  · exact h.choose_spec.1.le
  · refine (Polynomial.card_roots' _).trans ?_
    rw [LinearMap.charpoly_natDegree]
    exact (Submodule.finrank_le _).trans (by simp)
  · simp

theorem norm_ps_le (s : Multiset ℂ) (m : ℕ) (B : ℝ) (hB : ∀ z ∈ s, ‖z‖ ≤ B) :
    ‖(s.map (· ^ m)).sum‖ ≤ Multiset.card s * B ^ m := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ‖a‖ ≤ B := hB a (Multiset.mem_cons_self a s)
    have ih' := ih fun z hz => hB z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    calc ‖a ^ m + (s.map (· ^ m)).sum‖ ≤ ‖a‖ ^ m + Multiset.card s * B ^ m :=
          (norm_add_le _ _).trans (by rw [norm_pow]; linarith)
      _ ≤ B ^ m + Multiset.card s * B ^ m := by gcongr
      _ = _ := by push_cast; ring

theorem cast_primePowerNorm_eq_absNorm_pow {k : Fld} [NumberField k] [IsCMField k] (p : (places k).P) :
    (nm p : ℝ) = (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p := by
  rw [ArtinGaloisProofs.g1true.absNorm_wOf]; push_cast; rfl

theorem norm_formCoefficient_le_of_isNormalizedForm (hMS : MSd) {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (hf : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f)
    (p : (places k).P) : ‖normalizedPowerSumDatum f p‖ ≤ f.n * (nm p : ℝ) ^ (-(1 / ((f.n : ℝ) ^ 2 + 1))) := by
  set N : ℝ := (Ideal.absNorm (wOf p).asIdeal : ℝ) with hN
  have hN1 : 1 ≤ N := by
    have := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm (wOf p); rw [hN]; exact_mod_cast (by omega : 1 ≤ Ideal.absNorm (wOf p).asIdeal)
  have hm : 1 ≤ deg p := p.1.2.2.pos
  set θ : ℝ := 1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1) with hθ
  set X : ℝ := N ^ deg p with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hN1
  have hX0 : 0 < X := by linarith
  have hnum : ‖((roots f (wOf p)).map (· ^ deg p)).sum‖ ≤ f.n * X ^ θ := by
    refine (norm_ps_le _ _ (N ^ θ) fun z hz => hMS k f hf (wOf p) z hz).trans ?_
    rw [hX, ← Real.rpow_pow_comm (by linarith)]
    gcongr
    · exact_mod_cast card_roots f (wOf p)
  have hm' : (1 : ℝ) ≤ deg p := by exact_mod_cast hm
  have hden : Real.sqrt X ≤ Real.sqrt (deg p * X) := Real.sqrt_le_sqrt (by nlinarith)
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  unfold normalizedPowerSumDatum
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), cast_primePowerNorm_eq_absNorm_pow, ← hN, ← hX]
  have hnn : (0 : ℝ) ≤ f.n * X ^ θ := by positivity
  calc _ ≤ f.n * X ^ θ / Real.sqrt (deg p * X) := by
        exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ ≤ f.n * X ^ θ / Real.sqrt X := div_le_div_of_nonneg_left hnn hsq hden
    _ = f.n * X ^ (-(1 / ((f.n : ℝ) ^ 2 + 1))) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hX0, hθ]
        congr 2; ring

end ArtinGaloisProofs.a4b
