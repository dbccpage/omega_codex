import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealNorm
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayClassGroup
import Gln.ForMathlib.NumberTheory.NumberField.NormCongruence

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem isTotallyPositive_norm (x : L) (hx0 : x ≠ 0) (hx : IsTotallyPositive x) : IsTotallyPositive (Algebra.norm K x) :=
  fun φ => map_norm_pos φ x hx0 fun ψ _ => hx ψ

theorem mem_rayElements_of_coe_eq_norm {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (a : 𝓞 L) (ha0 : a ≠ 0) (ha : a - 1 ∈ extendIdeal L m)
    (hp : IsTotallyPositive (a : L)) (u : Kˣ) (hu : (u : K) = Algebra.norm K (a : L)) : u ∈ rayElements m := by
  obtain ⟨c, hc, hc1⟩ := exists_coe_eq_norm_and_sub_one_mem m hm a ha
  refine Subgroup.subset_closure ⟨?_, hu ▸ isTotallyPositive_norm _ (RingOfIntegers.coe_ne_zero_iff.2 ha0) hp⟩
  rw [hu, ← hc]
  exact (congOneMod_coe_iff m hm c).2 hc1

theorem normUnits_mem_rayElements (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : Lˣ) (hx : x ∈ rayElements (extendIdeal L m)) : normUnits K L x ∈ rayElements m := by
  obtain ⟨b, a, ⟨hb0, hb⟩, ⟨ha0, ha⟩, hba⟩ := exists_mul_eq_of_mem_rayElements (extendIdeal_ne_bot m hm) hx
  let b' := Units.mk0 (b : L) (RingOfIntegers.coe_ne_zero_iff.2 hb0)
  refine (mul_mem_cancel_left (mem_rayElements_of_coe_eq_norm hm b hb0 hb.1 hb.2 (normUnits K L b') rfl)).1 ?_
  rw [← map_mul]
  exact mem_rayElements_of_coe_eq_norm hm a ha0 ha.1 ha.2 _ (congrArg (Algebra.norm K) hba)

theorem norm_int_pos_of_isTotallyPositive (a : 𝓞 K) (ha : a ≠ 0) (hpos : IsTotallyPositive (a : K)) : 0 < Algebra.norm ℤ a := by
  have h := isTotallyPositive_norm (K := ℚ) _ (RingOfIntegers.coe_ne_zero_iff.2 ha) hpos (Rat.castHom ℝ)
  rw [eq_ratCast, Rat.cast_pos, ← Algebra.coe_norm_int] at h
  exact_mod_cast h

theorem map_idealNorm_rayIdeals_le (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : (rayIdeals (extendIdeal L m)).map (idealNorm K L) ≤ rayIdeals m := by
  rintro d ⟨e, he, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_rayIdeals _ (extendIdeal_ne_bot m hm) e).1 he
  exact (mem_rayIdeals m hm _).2 ⟨normUnits K L x, normUnits_mem_rayElements m hm x hx, idealNorm_principalIdeal _ x.ne_zero⟩

theorem relIndex_normGroup_le_and_ne_zero (m m' : Ideal (𝓞 K)) (hm' : m' ≠ ⊥) (h : m ∣ m') :
    (normGroup L m).relIndex (coprimeIdeals m) ≤ (normGroup L m').relIndex (coprimeIdeals m') ∧ (normGroup L m').relIndex (coprimeIdeals m') ≠ 0 := by
  have hm : m ≠ ⊥ := ne_zero_of_dvd_ne_zero hm' h
  have h0 : (normGroup L m').relIndex (coprimeIdeals m') ≠ 0 := fun h1 =>
    relIndex_rayIdeals_ne_zero m' hm' (Subgroup.relIndex_eq_zero_of_le_left le_sup_left h1)
  refine ⟨?_, h0⟩
  have hsup : coprimeIdeals m' ⊔ normGroup L m = coprimeIdeals m := by
    refine le_antisymm (sup_le (coprimeIdeals_anti m m' h) (normGroup_le_coprimeIdeals m)) ((coprimeIdeals_le_inf_sup_rayIdeals m m' hm hm').trans ?_)
    exact sup_le_sup inf_le_right le_sup_left
  calc (normGroup L m).relIndex (coprimeIdeals m) = (normGroup L m).relIndex (coprimeIdeals m' ⊔ normGroup L m) := by rw [hsup]
    _ = (normGroup L m).relIndex (coprimeIdeals m') := Subgroup.relIndex_sup_right _ _
    _ ≤ (normGroup L m').relIndex (coprimeIdeals m') := Subgroup.relIndex_le_of_le_left (normGroup_anti m m' h) h0

theorem isRayCharacter_normPullback (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (h : IsRayCharacter m χ) : IsRayCharacter (extendIdeal L m) (normPullback L χ) := by
  intro d hd
  have hl : idealLift (normPullback L χ) = (idealLift χ).comp (idealNorm K L) := IdealGroup.hom_ext fun w => by
    rw [MonoidHom.comp_apply, idealNorm_ofPrime, idealLift_ofPrime, map_pow, idealLift_ofPrime]
    rfl
  rw [MonoidHom.mem_ker, hl]
  exact h (map_idealNorm_rayIdeals_le m hm (Subgroup.mem_map_of_mem _ hd))

end ClassFieldTheory
