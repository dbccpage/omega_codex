import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealGroup

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

def toFractionalIdeal : IdealGroup K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  idealLift fun v => FractionalIdeal.mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

theorem coe_toFractionalIdeal (d : IdealGroup K) : ((toFractionalIdeal d : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
    = (Multiplicative.toAdd d).prod fun v n => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n := by
  simp [toFractionalIdeal, idealLift, Finsupp.prod, Units.coe_prod]

theorem coe_toFractionalIdeal_ofExponents (n : NonzeroPrime K →₀ ℕ) :
    ((toFractionalIdeal (ofExponents n) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = idealOfExponents n := by
  induction n using Finsupp.induction_linear with
  | zero => simp [ofExponents_zero, idealOfExponents]
  | add a b ha hb => rw [ofExponents_add, map_mul, Units.val_mul, ha, hb, idealOfExponents_add, FractionalIdeal.coeIdeal_mul]
  | single v k =>
    rw [ofExponents_single, map_pow, toFractionalIdeal, idealLift_ofPrime, idealOfExponents_single, Units.val_pow_eq_pow_val,
      FractionalIdeal.coeIdeal_pow]
    rfl

theorem coe_toFractionalIdeal_ofIdeal {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    ((toFractionalIdeal (ofIdeal I) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = I := by
  rw [ofIdeal, coe_toFractionalIdeal_ofExponents, idealOfExponents_idealExponents hI]

theorem coe_toFractionalIdeal_principalIdeal {x : K} (hx : x ≠ 0) :
    ((toFractionalIdeal (principalIdeal x) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
      = FractionalIdeal.spanSingleton _ x := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_coe_div_coe x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  rw [principalIdeal_coe_div_coe ha hb, map_div, Units.val_div_eq_div_val, ← ofIdeal_span_singleton ha, ← ofIdeal_span_singleton hb,
    coe_toFractionalIdeal_ofIdeal (Ideal.span_singleton_eq_bot.not.2 ha), coe_toFractionalIdeal_ofIdeal (Ideal.span_singleton_eq_bot.not.2 hb), FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.div_spanSingleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_eq_div]

theorem toFractionalIdeal_bijective : Function.Bijective (toFractionalIdeal : IdealGroup K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
  constructor
  · intro d e h
    refine idealGroup_ext fun v => ?_
    have h' := congrArg (fun u : (FractionalIdeal (𝓞 K)⁰ K)ˣ =>
      FractionalIdeal.count K v (u : FractionalIdeal (𝓞 K)⁰ K)) h
    simp only [coe_toFractionalIdeal, FractionalIdeal.count_finsuppProd] at h'
    exact h'
  · intro u
    obtain ⟨a, J, ha, h⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
      (u : FractionalIdeal (𝓞 K)⁰ K)
    have hJ : J ≠ 0 := by rintro rfl; exact u.ne_zero (by simp at h)
    refine ⟨principalIdeal ((a : K)⁻¹) * ofIdeal J, Units.ext ?_⟩
    rw [map_mul, Units.val_mul, coe_toFractionalIdeal_principalIdeal (inv_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 ha)), coe_toFractionalIdeal_ofIdeal hJ]
    exact h.symm

theorem exists_mulEquiv_fractionalIdeal : ∃ e : IdealGroup K ≃* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ,
    (∀ v : NonzeroPrime K, ((e (ofPrime v) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = v.asIdeal) ∧
    (∀ x : K, x ≠ 0 → ((e (principalIdeal x) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = FractionalIdeal.spanSingleton _ x) := by
  refine ⟨MulEquiv.ofBijective toFractionalIdeal toFractionalIdeal_bijective, fun v => ?_, fun x hx => coe_toFractionalIdeal_principalIdeal hx⟩
  change ((toFractionalIdeal (ofPrime v) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = _
  rw [toFractionalIdeal, idealLift_ofPrime]
  rfl

end ClassFieldTheory
