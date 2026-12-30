import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.Admissibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
open PadicHodge PadicHodge.W
noncomputable section
namespace ArtinAllFieldsProofs.BmaxCoefficientTensor
variable {p : ℕ} [Fact p.Prime] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

def oE : OE E →+* E := (OE E).val.toRingHom.codRestrict E fun a => a.2.1
def algebraIntegersCoefficientField : Algebra (OE E) E := (oE E).toAlgebra
attribute [local instance] algebraIntegersCoefficientField

theorem coe_algebraMap_integers (a : OE E) : ((algebraMap (OE E) E a : E) : Qp p) = (a : Qp p) := rfl

instance isScalarTower_integers : IsScalarTower ℤ_[p] (OE E) E := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
  rw [coe_algebraMap_integers]
  rfl)

theorem algebraMap_padicInt_injective₂ : Function.Injective (algebraMap ℤ_[p] E) := by
  intro a b h
  have h2 := congrArg (fun x : E => (x : Qp p)) h
  have i1 : Function.Injective (algebraMap ℤ_[p] (Qp p)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (Qp p)]
    exact (algebraMap ℚ_[p] (Qp p)).injective.comp Subtype.val_injective
  exact i1 h2

theorem algebraMap_integers_injective₅ : Function.Injective (algebraMap (OE E) E) := fun a b h =>
  Subtype.ext (by simpa [coe_algebraMap_integers] using congrArg (fun x : E => (x : Qp p)) h)

instance isLocalization_integers : IsLocalization (Algebra.algebraMapSubmonoid (OE E) (nonZeroDivisors ℤ_[p])) E where
  map_units y := by
    obtain ⟨_, ⟨z, hz, rfl⟩⟩ := y
    rw [← IsScalarTower.algebraMap_apply]
    refine IsUnit.mk0 _ fun h => ?_
    exact nonZeroDivisors.ne_zero hz (algebraMap_padicInt_injective₂ E (by rw [h, map_zero]))
  surj e := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (norm_p_lt (p := p))).const_mul ‖((e : E) : Qp p)‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
    have hmem : ((e : E) : Qp p) * (p : Qp p) ^ n ∈ OE E :=
      ⟨mul_mem e.2 (pow_mem (natCast_mem _ _) _), by rwa [norm_mul, norm_pow, npQ]⟩
    refine ⟨(⟨_, hmem⟩, ⟨algebraMap ℤ_[p] (OE E) ((p : ℤ_[p]) ^ n), (p : ℤ_[p]) ^ n,
      pow_mem (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) n, rfl⟩), ?_⟩
    apply Subtype.ext
    simp [coe_algebraMap_integers]
  exists_of_eq h := ⟨1, by simpa using algebraMap_integers_injective₅ E h⟩

theorem norm_algebraMap_integers (a : OE E) :
    Algebra.norm ℚ_[p] (algebraMap (OE E) E a) = algebraMap ℤ_[p] ℚ_[p] (Algebra.norm ℤ_[p] a) :=
  Algebra.norm_localization ℤ_[p] (nonZeroDivisors ℤ_[p]) a

theorem finrank_eq_finrank_integers : Module.finrank ℚ_[p] E = Module.finrank ℤ_[p] (OE E) := by
  let b := Module.Free.chooseBasis ℤ_[p] (OE E)
  rw [Module.finrank_eq_card_basis (b.localizationLocalization ℚ_[p] (nonZeroDivisors ℤ_[p]) E),
    Module.finrank_eq_card_basis b]

theorem chi_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) E) : PeriodModulesAndTowers.FontainePeriodRegularity.chi ℚ_[p] M = Algebra.norm ℚ_[p] M.det := by
  rw [PeriodModulesAndTowers.FontainePeriodRegularity.chi, LinearMap.det_restrictScalars, LinearMap.det_toLin']

theorem norm_det_eta {N : ℕ} (M : Matrix (Fin N) (Fin N) E) (r : Matrix (Fin N) (Fin N) (OE E)) (k : ℕ)
    (hM : ∀ i j, ((M i j : E) : Qp p) = ((p : Qp p) ^ k)⁻¹ * (r i j : Qp p))
    (η : ℤ_[p]ˣ) (hη : ((η : ℤ_[p]) : ℚ_[p]) * PeriodModulesAndTowers.FontainePeriodRegularity.chi ℚ_[p] M = 1) :
    Algebra.norm ℤ_[p] r.det * η = (p : ℤ_[p]) ^ (Module.finrank ℤ_[p] (OE E) * (k * N)) := by
  set q : ℚ_[p] := ((p : ℚ_[p]) ^ k)⁻¹ with hqd
  set e := Module.finrank ℤ_[p] (OE E)
  have hMe : M = algebraMap ℚ_[p] E q • r.map (algebraMap (OE E) E) := by
    ext i j
    rw [hM, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, IntermediateField.coe_mul, coe_algebraMap_integers]
    congr 1
    rw [hqd, map_inv₀, map_pow, map_natCast]
    rfl
  have hdet : M.det = algebraMap ℚ_[p] E q ^ N * algebraMap (OE E) E r.det := by
    rw [hMe, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
    rfl
  rw [chi_eq, hdet, map_mul, map_pow, Algebra.norm_algebraMap, norm_algebraMap_integers, finrank_eq_finrank_integers] at hη
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hq : (q ^ e) ^ N * (p : ℚ_[p]) ^ (e * (k * N)) = 1 := by
    rw [show (p : ℚ_[p]) ^ (e * (k * N)) = (((p : ℚ_[p]) ^ k) ^ e) ^ N by ring, ← mul_pow, ← mul_pow, hqd,
      inv_mul_cancel₀ hpk, one_pow, one_pow]
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [map_mul, map_pow, map_natCast]
  have hη' : algebraMap ℤ_[p] ℚ_[p] (η : ℤ_[p]) * ((q ^ e) ^ N * algebraMap ℤ_[p] ℚ_[p] (Algebra.norm ℤ_[p] r.det)) = 1 :=
    hη
  linear_combination (-(algebraMap ℤ_[p] ℚ_[p] (Algebra.norm ℤ_[p] r.det) * algebraMap ℤ_[p] ℚ_[p] (η : ℤ_[p]))) * hq +
    (p : ℚ_[p]) ^ (e * (k * N)) * hη'

end ArtinAllFieldsProofs.BmaxCoefficientTensor
