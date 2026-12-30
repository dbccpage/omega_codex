import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.PreliminaryStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Abelianisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Support
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

instance neZero_prime_pow_level (m : ℕ) : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

def untiltPrimitiveRoot (hp2 : p ≠ 2) (m : ℕ) : ℂ_[p] :=
  (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2).sharp ((AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2).eps m)

theorem untiltPrimitiveRoot_pow (hp2 : p ≠ 2) (m : ℕ) : untiltPrimitiveRoot p hp2 m ^ (p ^ m) = 1 :=
  ((AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2).eps_sharp m).1

theorem untiltPrimitiveRoot_prim (hp2 : p ≠ 2) {m : ℕ} (hm : 1 ≤ m) :
    IsPrimitiveRoot (untiltPrimitiveRoot p hp2 m) (p ^ m) := by
  have h1 := ((AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2).eps_sharp m).2 (by omega)
  have h2 := untiltPrimitiveRoot_pow p hp2 m
  have e : m = m - 1 + 1 := by omega
  have ho : orderOf (untiltPrimitiveRoot p hp2 m) = p ^ (m - 1 + 1) := by
    refine orderOf_eq_prime_pow h1 ?_
    rw [← e]; exact h2
  rw [← e] at ho
  rw [← ho]
  exact IsPrimitiveRoot.orderOf _

def primitiveRootAddChar (hp2 : p ≠ 2) (m : ℕ) : AddChar (ZMod (p ^ m)) ℂ_[p] :=
  AddChar.zmodChar (p ^ m) (untiltPrimitiveRoot_pow p hp2 m)

theorem primitiveRootAddChar_apply (hp2 : p ≠ 2) (m : ℕ) (a : ZMod (p ^ m)) :
    primitiveRootAddChar p hp2 m a = untiltPrimitiveRoot p hp2 m ^ a.val :=
  AddChar.zmodChar_apply _ _

theorem primitiveRootAddChar_prim (hp2 : p ≠ 2) {m : ℕ} (hm : 1 ≤ m) : (primitiveRootAddChar p hp2 m).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root (p ^ m) (untiltPrimitiveRoot_prim p hp2 hm)

theorem primitiveRootAddChar_eq_one (hp2 : p ≠ 2) {m : ℕ} (hm : 1 ≤ m) (a : ZMod (p ^ m)) :
    primitiveRootAddChar p hp2 m a = 1 ↔ a = 0 := by
  rw [primitiveRootAddChar_apply, (untiltPrimitiveRoot_prim p hp2 hm).pow_eq_one_iff_dvd]
  constructor
  · intro h
    have hlt := ZMod.val_lt a
    rcases h with ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [mul_zero] at hk; exact (ZMod.val_eq_zero a).1 hk
    · exfalso
      have : p ^ m ≤ a.val := by rw [hk]; exact Nat.le_mul_of_pos_right _ hk0
      omega
  · rintro rfl; simp

theorem primitiveRootAddChar_ne_zero (hp2 : p ≠ 2) (m : ℕ) (a : ZMod (p ^ m)) : primitiveRootAddChar p hp2 m a ≠ 0 := by
  intro h
  have := AddChar.map_add_eq_mul (primitiveRootAddChar p hp2 m) a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

def homModPrimePow {F : Type} [Group F] (δ : F →* Multiplicative ℤ_[p]) (m : ℕ) :
    F →* Multiplicative (ZMod (p ^ m)) :=
  (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := p) m).toAddMonoidHom).comp δ

theorem homModPrimePow_apply {F : Type} [Group F] (δ : F →* Multiplicative ℤ_[p]) (m : ℕ) (g : F) :
    Multiplicative.toAdd (homModPrimePow p δ m g) = PadicInt.toZModPow m (Multiplicative.toAdd (δ g)) :=
  rfl

theorem mem_kerModPPow_iff {F : Type} [Group F] (δ : F →* Multiplicative ℤ_[p]) (m : ℕ) (g : F) :
    g ∈ kerModPPow p δ m ↔ Multiplicative.toAdd (homModPrimePow p δ m g) = 0 := by
  unfold kerModPPow
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => by rw [show homModPrimePow p δ m g = 1 from h]; rfl,
    fun h => by show homModPrimePow p δ m g = 1; rw [← ofAdd_toAdd (homModPrimePow p δ m g), h]; rfl⟩

theorem homModPrimePow_lc {F : Type} [Group F] [TopologicalSpace F] (δ : F →* Multiplicative ℤ_[p])
    (hδ : Continuous δ) (m : ℕ) : IsLocallyConstant (homModPrimePow p δ m) := by
  have h := ((isLocallyConstant_fun_toZModPow p m).comp_continuous (continuous_toAdd.comp hδ)).comp
    (Multiplicative.ofAdd : ZMod (p ^ m) → Multiplicative (ZMod (p ^ m)))
  exact h

def scaledAddCharOnTop (hp2 : p ≠ 2) (m : ℕ) {F : Type} [Group F] (δ : F →* Multiplicative ℤ_[p])
    (s : ZMod (p ^ m)) : (⊤ : Subgroup F) →* ℂ_[p]ˣ where
  toFun v := ⟨primitiveRootAddChar p hp2 m (s * Multiplicative.toAdd (homModPrimePow p δ m v)),
    primitiveRootAddChar p hp2 m (-(s * Multiplicative.toAdd (homModPrimePow p δ m v))),
    by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' u v := Units.ext (by
    simp only [Subgroup.coe_mul, map_mul, toAdd_mul, mul_add, Units.val_mul]
    exact AddChar.map_add_eq_mul _ _ _)

theorem scaledAddCharOnTop_apply (hp2 : p ≠ 2) (m : ℕ) {F : Type} [Group F] (δ : F →* Multiplicative ℤ_[p])
    (s : ZMod (p ^ m)) (v : (⊤ : Subgroup F)) :
    (scaledAddCharOnTop p hp2 m δ s v : ℂ_[p]) =
      primitiveRootAddChar p hp2 m (s * Multiplicative.toAdd (homModPrimePow p δ m v)) := rfl

theorem scaledAddCharOnTop_isChar (hp2 : p ≠ 2) (m : ℕ) {F : Type} [Group F] [TopologicalSpace F]
    (δ : F →* Multiplicative ℤ_[p]) (hδ : Continuous δ) (s : ZMod (p ^ m)) :
    IsPPowerOrderChar p ⊤ (scaledAddCharOnTop p hp2 m δ s) := by
  refine ⟨?_, m, fun v => Units.ext ?_⟩
  · have h0 : IsLocallyConstant (fun v : (⊤ : Subgroup F) => homModPrimePow p δ m (v : F)) :=
      (homModPrimePow_lc p δ hδ m).comp_continuous continuous_subtype_val
    have h := h0.comp
      (fun d : Multiplicative (ZMod (p ^ m)) =>
        (⟨primitiveRootAddChar p hp2 m (s * Multiplicative.toAdd d),
          primitiveRootAddChar p hp2 m (-(s * Multiplicative.toAdd d)),
          by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
          by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩ : ℂ_[p]ˣ))
    exact h
  · rw [Units.val_pow_eq_pow_val, scaledAddCharOnTop_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp

theorem scaledAddCharOnTop_ker (hp2 : p ≠ 2) (m : ℕ) {F : Type} [Group F] (δ : F →* Multiplicative ℤ_[p])
    (s : ZMod (p ^ m)) (v : (⊤ : Subgroup F)) (hv : (v : F) ∈ kerModPPow p δ m) :
    scaledAddCharOnTop p hp2 m δ s v = 1 := by
  refine Units.ext ?_
  rw [scaledAddCharOnTop_apply, (mem_kerModPPow_iff p δ m _).1 hv, mul_zero, AddChar.map_zero_eq_one]
  rfl

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
