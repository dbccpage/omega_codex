import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem cyc_fix (C : CycExt k k' d s σ η) (a : k) : σ (incl C.le a) = incl C.le a := by
  apply Subtype.ext
  rw [C.res]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 C.mem _ a.2
theorem cyc_comp (C : CycExt k k' d s σ η) : σ.toRingHom.comp (incl C.le) = incl C.le := RingHom.ext (cyc_fix C)
theorem placeUnder_below_generator (C : CycExt k k' d s σ η) (w : AutomorphicTensorProduct.Pl k') : und C.le (below σ.toRingHom w) = und C.le w := by
  show below (incl C.le) (below σ.toRingHom w) = below (incl C.le) w
  rw [← below_comp, cyc_comp C]
theorem below_mem_placesOver (C : CycExt k k' d s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : w ∈ ov C.le v) :
    below σ.toRingHom w ∈ ov C.le v := mem_placesOver₆.2 ((placeUnder_below_generator C w).trans (mem_placesOver₆.1 hw))
theorem below_eq_self_of_placesOver_eq_singleton (C : CycExt k k' d s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : ov C.le v = {w}) :
    below σ.toRingHom w = w := by
  have := below_mem_placesOver C (hv ▸ Finset.mem_singleton_self w : w ∈ ov C.le v)
  rwa [hv, Finset.mem_singleton] at this
section places
variable (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
include P C hd
theorem splitIn_iff (v : AutomorphicTensorProduct.Pl k) : SplitIn C.le v ↔ lch η v = 1 := (P k k' d s σ η C hd v).2.1
theorem not_splitIn_iff_placesOver_eq_singleton (v : AutomorphicTensorProduct.Pl k) : ¬ SplitIn C.le v ↔ ∃ w, ov C.le v = {w} := (P k k' d s σ η C hd v).2.2.1
theorem localCharacter_pow_degree_eq_one (v : AutomorphicTensorProduct.Pl k) : lch η v ^ d = 1 := (P k k' d s σ η C hd v).2.2.2.2.1
theorem orderOf_localCharacter_of_not_split {v : AutomorphicTensorProduct.Pl k} (hv : ¬ SplitIn C.le v) : orderOf (lch η v) = d := by
  have : Fact d.Prime := ⟨hd⟩
  exact orderOf_eq_prime (localCharacter_pow_degree_eq_one P C hd v) fun e => hv ((splitIn_iff P C hd v).2 e)
theorem characterCompNorm_eq_one_iff {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) {χ : Chr (ptV k v)} (hχ : Continuous χ) :
    cN C.le w χ = 1 ↔ ∃ i : ℕ, χ = lch η v ^ i := ((P k k' d s σ η C hd v).2.2.2.2.2.1 w hw).2.1 χ hχ
theorem characterCompNorm_eq_iff {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) {χ χ' : Chr (ptV k v)} (hχ : Continuous χ)
    (hχ' : Continuous χ') : cN C.le w χ = cN C.le w χ' ↔ ∃ j : ℕ, χ' = χ * lch η v ^ j := by
  have hc : Continuous (χ⁻¹ * χ') := (hχ.inv.mul hχ' :)
  have e := characterCompNorm_eq_one_iff P C hd hw hc
  rw [compNorm_mul₂, characterCompNorm_inv] at e
  have key : cN C.le w χ = cN C.le w χ' ↔ (cN C.le w χ)⁻¹ * cN C.le w χ' = 1 := by
    constructor
    · intro e; rw [e]; ext b; simp
    · intro e; ext b
      have := DFunLike.congr_fun e b
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
      exact congrArg Units.val (inv_mul_eq_one.1 this)
  refine key.trans (e.trans (exists_congr fun j => ?_))
  exact inv_mul_eq_iff_eq_mul (G := Chr (ptV k v))
theorem fd_split {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) (hv : SplitIn C.le v) : fd C.le w = 1 :=
  (((P k k' d s σ η C hd v).2.2.2.2.2.1 w hw).2.2.2 hv).1
theorem exists_isSplitCompletionIso_of_splitIn {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) (hv : SplitIn C.le v) :
    ∃ e, IsSplitCompletionIso (incl C.le) v w e := (((P k k' d s σ η C hd v).2.2.2.2.2.1 w hw).2.2.2 hv).2
end places
end BaseChangeAndInduction
