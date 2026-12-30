import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
open scoped NumberField Pointwise Classical WithZeroTopology Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.E.F
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
abbrev PlaceCompletion₅ (v : HeightOneSpectrum (𝓞 K)) : Type := v.adicCompletion K
lemma val_alg (v : HeightOneSpectrum (𝓞 K)) (a : K) :
    Valued.v (algebraMap K (PlaceCompletion₅ v) a) = v.valuation K a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
lemma cont_val (v : HeightOneSpectrum (𝓞 K)) : Continuous (Valued.v : PlaceCompletion₅ v → ℤᵐ⁰) :=
  Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective K)
variable {v : HeightOneSpectrum (𝓞 K)}
def od (a : (PlaceCompletion₅ v)ˣ) : ℤ := -log (Valued.v (a : PlaceCompletion₅ v))
lemma v_ne (a : (PlaceCompletion₅ v)ˣ) : Valued.v (a : PlaceCompletion₅ v) ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
lemma valued_eq_exp_neg_ord₂ (a : (PlaceCompletion₅ v)ˣ) : Valued.v (a : PlaceCompletion₅ v) = exp (-od a) := by rw [od, neg_neg, exp_log (v_ne a)]
lemma ord_units_mul₂ (a b : (PlaceCompletion₅ v)ˣ) : od (a * b) = od a + od b := by
  simp only [od, Units.val_mul, map_mul, log_mul (v_ne a) (v_ne b)]; ring
lemma ord_units_zpow (a : (PlaceCompletion₅ v)ˣ) (n : ℤ) : od (a ^ n) = n * od a := by
  simp [od, log_zpow]
lemma ord_eq_iff_valued_eq {a : (PlaceCompletion₅ v)ˣ} {n : ℤ} : od a = n ↔ Valued.v (a : PlaceCompletion₅ v) = exp (-n) := by
  rw [valued_eq_exp_neg_ord₂, exp_inj, neg_inj]
lemma ex_pi (v : HeightOneSpectrum (𝓞 K)) : ∃ π : (PlaceCompletion₅ v)ˣ, od π = 1 := by
  obtain ⟨p, hp⟩ := exists_unif v
  exact ⟨Units.mk0 p (by rintro rfl; exact exp_ne_zero (hp.symm.trans (map_zero _))), ord_eq_iff_valued_eq.2 hp⟩
def LocalUnits₂ (v : HeightOneSpectrum (𝓞 K)) : Subgroup (PlaceCompletion₅ v)ˣ where
  carrier := {a | od a = 0}
  one_mem' := by simp [od]
  mul_mem' {a b} ha hb := by simp_all [ord_units_mul₂]
  inv_mem' {a} ha := by rw [Set.mem_setOf_eq, ← zpow_neg_one, ord_units_zpow, ha, mul_zero]
lemma mem_localUnits_iff_ord {a : (PlaceCompletion₅ v)ˣ} : a ∈ LocalUnits₂ v ↔ od a = 0 := Iff.rfl
lemma mem_localUnits_iff_valued {a : (PlaceCompletion₅ v)ˣ} : a ∈ LocalUnits₂ v ↔ Valued.v (a : PlaceCompletion₅ v) = 1 := by rw [mem_localUnits_iff_ord, ord_eq_iff_valued_eq]; rfl
lemma isOpen_localUnits (v : HeightOneSpectrum (𝓞 K)) : IsOpen (LocalUnits₂ v : Set (PlaceCompletion₅ v)ˣ) := by
  have : (LocalUnits₂ v : Set (PlaceCompletion₅ v)ˣ) = (fun a : (PlaceCompletion₅ v)ˣ => Valued.v (a : PlaceCompletion₅ v)) ⁻¹' {1} := Set.ext fun _ => mem_localUnits_iff_valued
  rw [this]
  exact (WithZeroTopology.isOpen_iff.2 (.inl (by simp))).preimage ((cont_val v).comp Units.continuous_val)
end WeilDeligneTheory.E.F
