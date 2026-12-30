import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayGroups
import Gln.ForMathlib.NumberTheory.NumberField.PrimesAbove

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K L) in
def idealNorm : IdealGroup L →* IdealGroup K := idealLift fun w : NonzeroPrime L => ofPrime (w.under (𝓞 K)) ^ (w.asIdeal.inertiaDeg (𝓞 K))

variable (L) in
def normGroup (m : Ideal (𝓞 K)) : Subgroup (IdealGroup K) := rayIdeals m ⊔ (coprimeIdeals (extendIdeal L m)).map (idealNorm K L)

variable (L) in
def normPullback (χ : NonzeroPrime K → ℂˣ) (w : NonzeroPrime L) : ℂˣ := χ (w.under (𝓞 K)) ^ (w.asIdeal.inertiaDeg (𝓞 K))

def galUnits (σ : Gal(L/K)) : Lˣ →* Lˣ := Units.map (σ : L →* L)

variable (K L) in
def normUnits : Lˣ →* Kˣ := Units.map (Algebra.norm K : L →* K)

theorem idealNorm_ofPrime (w : NonzeroPrime L) : idealNorm K L (ofPrime w) = ofPrime (w.under (𝓞 K)) ^ (w.asIdeal.inertiaDeg (𝓞 K)) :=
  idealLift_ofPrime _ w

theorem idealNorm_ofIdeal {I : Ideal (𝓞 L)} (hI : I ≠ 0) :
    idealNorm K L (ofIdeal I) = ofIdeal (Ideal.relNorm (𝓞 K) I) := by
  rw [← idealOfExponents_idealExponents hI]
  generalize idealExponents I = n
  clear hI
  induction n using Finsupp.induction_linear with
  | zero =>
    rw [show idealOfExponents (0 : NonzeroPrime L →₀ ℕ) = 1 from rfl, map_one, ofIdeal_one, ofIdeal_one, map_one]
  | add a b ha hb =>
    have ne (n : NonzeroPrime L →₀ ℕ) : Ideal.relNorm (𝓞 K) (idealOfExponents n) ≠ 0 :=
      fun h => idealOfExponents_ne_zero n (Ideal.relNorm_eq_bot_iff.1 h)
    rw [idealOfExponents_add, ofIdeal_mul (idealOfExponents_ne_zero a) (idealOfExponents_ne_zero b), map_mul, map_mul, ofIdeal_mul (ne a) (ne b), ha, hb]
  | single w k =>
    rw [idealOfExponents_single, map_pow, Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal, ← pow_mul,
      ← idealOfExponents_single, ← idealOfExponents_single, ofIdeal, ofIdeal, idealExponents_idealOfExponents, idealExponents_idealOfExponents, ofExponents_single, ofExponents_single, map_pow, idealNorm_ofPrime,
      ← pow_mul]

theorem idealNorm_principalIdeal (x : L) (hx : x ≠ 0) : idealNorm K L (principalIdeal x) = principalIdeal (Algebra.norm K x) := by
  have key (a : 𝓞 L) (ha : a ≠ 0) :
      idealNorm K L (principalIdeal (a : L)) = principalIdeal (Algebra.norm K (a : L)) := by
    have hn : Algebra.intNorm (𝓞 K) (𝓞 L) a ≠ 0 := Algebra.intNorm_ne_zero.2 ha
    rw [← ofIdeal_span_singleton ha, idealNorm_ofIdeal (Ideal.span_singleton_eq_bot.not.2 ha), Ideal.relNorm_singleton, ofIdeal_span_singleton hn]
    exact congrArg principalIdeal (Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := L) (B := 𝓞 L) a)
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_coe_div_coe x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  rw [principalIdeal_coe_div_coe ha hb, map_div, key a ha, key b hb, div_eq_iff_eq_mul',
    ← principalIdeal_mul _ _ (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 hb)) (Algebra.norm_ne_zero_iff.2 hx),
    ← map_mul, mul_div_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.2 hb)]

theorem idealNorm_mem_coprimeIdeals (m : Ideal (𝓞 K)) (d : IdealGroup L) (hd : d ∈ coprimeIdeals (extendIdeal L m)) : idealNorm K L d ∈ coprimeIdeals m := by
  refine (Subgroup.closure_le ((coprimeIdeals m).comap (idealNorm K L))).2 ?_ hd
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, idealNorm_ofPrime]
  exact pow_mem (ofPrime_mem_coprimeIdeals m _ fun h => hw ((dvd_extendIdeal_iff m w).2 h)) _

theorem idealNorm_idealNorm {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (d : IdealGroup M) : idealNorm K L (idealNorm L M d) = idealNorm K M d := by
  refine DFunLike.congr_fun (IdealGroup.hom_ext (f := (idealNorm K L).comp (idealNorm L M)) (g := idealNorm K M) fun w => ?_) d
  rw [MonoidHom.comp_apply, idealNorm_ofPrime, map_pow, idealNorm_ofPrime, idealNorm_ofPrime, ← pow_mul, under_under_eq,
    Ideal.inertiaDeg_tower (R := 𝓞 K) (w.under (𝓞 L)).asIdeal w.asIdeal]

theorem dropPrimes_idealNorm (m : Ideal (𝓞 K)) (d : IdealGroup L) :
    dropPrimes m (idealNorm K L d) = idealNorm K L (dropPrimes (extendIdeal L m) d) := by
  have : (dropPrimes m).comp (idealNorm K L) = (idealNorm K L).comp (dropPrimes (extendIdeal L m)) := by
    apply IdealGroup.hom_ext
    intro w
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, dropPrimes_ofPrime, idealNorm_ofPrime, map_pow, dropPrimes_ofPrime, dvd_extendIdeal_iff]
    split_ifs
    · simp
    · exact (idealNorm_ofPrime w).symm
  exact DFunLike.congr_fun this d

theorem normGroup_le_coprimeIdeals (m : Ideal (𝓞 K)) : normGroup L m ≤ coprimeIdeals m := by
  refine sup_le (rayIdeals_le_coprimeIdeals m) ?_
  rintro d ⟨e, he, rfl⟩
  exact idealNorm_mem_coprimeIdeals m e he

theorem normGroup_anti (m m' : Ideal (𝓞 K)) (h : m ∣ m') : normGroup L m' ≤ normGroup L m :=
  sup_le_sup (rayIdeals_anti m m' h)
    (Subgroup.map_mono (coprimeIdeals_anti _ _ (Ideal.dvd_iff_le.2 (Ideal.map_mono (Ideal.le_of_dvd h)))))

end ClassFieldTheory
