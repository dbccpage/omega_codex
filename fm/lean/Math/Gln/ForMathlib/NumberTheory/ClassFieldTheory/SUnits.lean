import Gln.ForMathlib.GroupTheory.RelIndex
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayGroups
import Gln.ForMathlib.NumberTheory.NumberField.Ideals

noncomputable section
namespace ClassFieldTheory
open NumberField IsDedekindDomain AlgebraicNumberTheory GroupIndex
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

abbrev unitsAlgebraMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Rˣ →* Sˣ :=
  Units.map (algebraMap R S : R →* S)

theorem fg_units_ringOfIntegers : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance

theorem exists_unit_coe_eq_of_valuation_eq_one (x : Kˣ) (h : ∀ v : NonzeroPrime K, v.valuation K (x : K) = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = x :=
  (principalIdeal_eq_one_iff _ x.ne_zero).1 (idealGroup_ext fun v => ((valuation_eq_one_iff_ord_principalIdeal_eq_zero v x.ne_zero).1 (h v)).trans rfl)

theorem valuation_unitsAlgebraMap (u : (𝓞 K)ˣ) (v : NonzeroPrime K) : v.valuation K ((unitsAlgebraMap (𝓞 K) K u : Kˣ) : K) = 1 :=
  (v.valuationOfNeZero_eq _).symm.trans (congrArg _ (v.valuation_of_unit_eq u))

theorem sUnits_inf_coprimeElements (m : Ideal (𝓞 K)) :
    sUnits m ⊓ coprimeElements m = (unitsAlgebraMap (𝓞 K) K).range := by
  refine le_antisymm (fun x hx => ?_) ?_
  · exact (exists_unit_coe_eq_of_valuation_eq_one x fun v => (em _).elim ((mem_coprimeElements m x).1 hx.2 v)
      (hx.1 v)).imp fun _ => Units.ext
  · rintro _ ⟨u, rfl⟩
    exact ⟨fun v _ => valuation_unitsAlgebraMap u v, fun v _ => valuation_unitsAlgebraMap u v⟩

lemma exists_log_valuation_eq_neg_classNumber (v : NonzeroPrime K) : ∃ (h : ℕ) (a : Kˣ), h = classNumber K ∧
    WithZero.log (v.valuation K (a : K)) = -(h : ℤ) ∧
    ∀ u : NonzeroPrime K, u ≠ v → v.asIdeal ≠ u.asIdeal ∧ u.valuation K (a : K) = 1 := by
  obtain ⟨a, ha⟩ := exists_pow_classNumber_eq_span v.asIdeal
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero (classNumber K) v.ne_bot (ha.trans (Ideal.span_singleton_eq_bot.2 rfl))
  have ha0' : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha0
  refine ⟨_, Units.mk0 _ ha0', rfl, ?_, fun u hu => ⟨fun h => hu (HeightOneSpectrum.ext h.symm), ?_⟩⟩
  · rw [Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap,
      v.intValuation_eq_exp_neg_multiplicity ha0, ← ha,
      multiplicity_pow_self_of_prime v.prime, WithZero.log_exp]
  · rw [Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hau
    have hle : v.asIdeal ^ classNumber K ≤ u.asIdeal := by
      rw [ha, Ideal.span_singleton_le_iff_mem]; exact hau
    exact hu (HeightOneSpectrum.ext ((v.isMaximal.eq_of_le u.isPrime.ne_top
      (u.isPrime.le_of_pow_le hle)).symm))

theorem fg_sUnits (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : Group.FG (sUnits m) := by
  have : Finite {v : NonzeroPrime K // v.asIdeal ∣ m} := (Ideal.finite_factors hm).to_subtype
  let f : sUnits m →* ({v : NonzeroPrime K // v.asIdeal ∣ m} → Multiplicative ℤ) :=
    MonoidHom.pi fun v => (ordHom v.1).comp ((principalIdealHom K).comp (sUnits m).subtype)
  have := fg_units_ringOfIntegers (K := K)
  refine fg_of_ker_fg_of_range_fg f ?_ (subgroup_fg_of_commGroup_fg _)
  let j : (𝓞 K)ˣ →* sUnits m := (unitsAlgebraMap (𝓞 K) K).codRestrict _ fun u => (mem_sUnits m _).2 fun v _ => valuation_unitsAlgebraMap u v
  have hj : j.range = f.ker := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      refine funext fun v => ?_
      exact congrArg Multiplicative.ofAdd ((valuation_eq_one_iff_ord_principalIdeal_eq_zero v.1 (Units.ne_zero _)).1 (valuation_unitsAlgebraMap u v.1))
    · intro hx
      exact ((sUnits_inf_coprimeElements m).le ⟨x.2, (mem_coprimeElements m _).2 fun v hv =>
        (valuation_eq_one_iff_ord_principalIdeal_eq_zero v (Units.ne_zero _)).2
          (congrArg Multiplicative.toAdd (congrFun hx ⟨v, hv⟩))⟩).imp fun _ => Subtype.ext
  rw [← hj, ← Group.fg_iff_subgroup_fg]
  infer_instance

end ClassFieldTheory
