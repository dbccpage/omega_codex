import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.TateCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AddCommGroup_natCard_addMonoidHom_eq_of_isAddCyclic

set_option autoImplicit false
open CategoryTheory

namespace HomCountAux

theorem mem_zmultiples_of_smul_eq_zero {q m : ℕ} (hq : 0 < q) (hqm : q ∣ m) (hm : m ≠ 0)
    (y : ZMod m) (hy : q • y = 0) : y ∈ AddSubgroup.zmultiples (((m / q : ℕ) : ZMod m)) := by
  haveI : NeZero m := ⟨hm⟩
  obtain ⟨d, hd⟩ := hqm
  have hd0 : d ≠ 0 := by rintro rfl; exact hm (by simpa using hd)
  have hdq : m / q = d := by rw [hd, Nat.mul_div_cancel_left _ hq]
  have h1 : ((q * y.val : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hy]
  rw [ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left hq ((dvd_of_eq hd.symm).trans h1)
  refine ⟨k, ?_⟩
  show (k : ℤ) • (((m / q : ℕ) : ZMod m)) = y
  rw [hdq, ← ZMod.natCast_zmod_val y, hk, Nat.cast_mul, zsmul_eq_mul, Int.cast_natCast, mul_comm]

theorem natCard_torsion_eq {q m : ℕ} (hq : 0 < q) (hqm : q ∣ m) (hm : m ≠ 0) :
    Nat.card {y : ZMod m // q • y = 0} = q := by
  haveI : NeZero m := ⟨hm⟩
  have hc : q • (((m / q : ℕ) : ZMod m)) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hqm, ZMod.natCast_self]
  have hset : ∀ y : ZMod m, q • y = 0 ↔ y ∈ AddSubgroup.zmultiples (((m / q : ℕ) : ZMod m)) := by
    intro y
    constructor
    · exact mem_zmultiples_of_smul_eq_zero hq hqm hm y
    · rintro ⟨k, rfl⟩
      show q • ((k : ℤ) • (((m / q : ℕ) : ZMod m))) = 0
      rw [smul_comm, hc, smul_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hset)]
  show Nat.card (AddSubgroup.zmultiples (((m / q : ℕ) : ZMod m))) = q
  obtain ⟨d, hd⟩ := hqm
  have hd0 : d ≠ 0 := by rintro rfl; exact hm (by simpa using hd)
  have hdq : m / q = d := by rw [hd, Nat.mul_div_cancel_left _ hq]
  rw [Nat.card_zmultiples, hdq, ZMod.addOrderOf_coe' m hd0, hd, Nat.gcd_mul_left_left,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd0)]

theorem natCard_hom_zmod_zmod {q m : ℕ} (hq : 0 < q) (hqm : q ∣ m) (hm : m ≠ 0) :
    Nat.card (ZMod q →+ ZMod m) = q := by
  haveI : NeZero m := ⟨hm⟩

  have e1 : (ZMod q →+ ZMod m) ≃ {f : ℤ →+ ZMod m // f q = 0} := (ZMod.lift q).symm
  have e2 : {f : ℤ →+ ZMod m // f q = 0} ≃ {y : ZMod m // q • y = 0} :=
    { toFun := fun f => ⟨f.1 1, by
        have hf : zmultiplesHom (ZMod m) (f.1 1) = f.1 :=
          (Equiv.apply_eq_iff_eq_symm_apply (zmultiplesHom (ZMod m))).mpr rfl
        have h2 : (zmultiplesHom (ZMod m) (f.1 1)) (q : ℤ) = f.1 (q : ℤ) := by rw [hf]
        rw [zmultiplesHom_apply, natCast_zsmul] at h2
        rw [h2]
        exact f.2⟩
      invFun := fun y => ⟨(zmultiplesHom (ZMod m)) y.1, by
        show (zmultiplesHom (ZMod m) y.1) ((q : ℕ) : ℤ) = 0
        rw [zmultiplesHom_apply, natCast_zsmul]
        exact y.2⟩
      left_inv := fun f => by
        apply Subtype.ext
        exact (Equiv.apply_eq_iff_eq_symm_apply (zmultiplesHom (ZMod m))).mpr rfl
      right_inv := fun y => by
        apply Subtype.ext
        show (zmultiplesHom (ZMod m) y.1) 1 = y.1
        rw [zmultiplesHom_apply, one_zsmul] }
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact natCard_torsion_eq hq hqm hm

end HomCountAux

open HomCountAux in
set_option maxHeartbeats 3200000 in
theorem solution {X Y : Type} [AddCommGroup X] [Finite X] [AddCommGroup Y] [Finite Y]
    [IsAddCyclic Y] (hX : ∀ x : X, Nat.card Y • x = 0) :
    Nat.card (X →+ Y) = Nat.card X := by
  classical
  have hm0 : Nat.card Y ≠ 0 := Nat.card_pos.ne'

  let eY : ZMod (Nat.card Y) ≃+ Y := zmodAddCyclicAddEquiv ‹IsAddCyclic Y›

  obtain ⟨ι, hι, p, hp, e, ⟨eX⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite X

  have e1 : (X →+ Y) ≃ ((DirectSum ι fun i => ZMod (p i ^ e i)) →+ ZMod (Nat.card Y)) :=
    { toFun := fun f => eY.symm.toAddMonoidHom.comp (f.comp eX.symm.toAddMonoidHom)
      invFun := fun g => eY.toAddMonoidHom.comp (g.comp eX.toAddMonoidHom)
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  have e2 : ((DirectSum ι fun i => ZMod (p i ^ e i)) →+ ZMod (Nat.card Y)) ≃ ((i : ι) → (ZMod (p i ^ e i) →+ ZMod (Nat.card Y))) :=
    (DFinsupp.liftAddHom (β := fun i => ZMod (p i ^ e i)) (γ := ZMod (Nat.card Y))).symm.toEquiv
  rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_pi]

  have hdiv : ∀ i, p i ^ e i ∣ Nat.card Y := by
    intro i
    haveI : NeZero (p i ^ e i) := ⟨(pow_pos (hp i).pos _).ne'⟩
    have h := congrArg eX (hX (eX.symm (DirectSum.of (fun i => ZMod (p i ^ e i)) i 1)))
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero h
    rwa [addOrderOf_injective (DirectSum.of (fun i => ZMod (p i ^ e i)) i) (DirectSum.of_injective i) 1,
      ZMod.addOrderOf_one] at h2
  rw [Finset.prod_congr rfl fun i _ => natCard_hom_zmod_zmod (pow_pos (hp i).pos _) (hdiv i) hm0]

  have e3 : (DirectSum ι fun i => ZMod (p i ^ e i)) ≃ ((i : ι) → ZMod (p i ^ e i)) := DFinsupp.equivFunOnFintype
  rw [Nat.card_congr eX.toEquiv, Nat.card_congr e3, Nat.card_pi]
  simp [Nat.card_zmod]
end S_AddCommGroup_natCard_addMonoidHom_eq_of_isAddCyclic
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory
theorem AddCommGroup.natCard_addMonoidHom_eq_of_isAddCyclic {X Y : Type} [AddCommGroup X] [Finite X] [AddCommGroup Y] [Finite Y]
    [IsAddCyclic Y] (hX : ∀ x : X, Nat.card Y • x = 0) :
    Nat.card (X →+ Y) = Nat.card X := by p2m_exact_reverting @_root_.FermatProofs.S_AddCommGroup_natCard_addMonoidHom_eq_of_isAddCyclic.solution
end
section
namespace FermatProofs.S_ZMod_card_addMonoidHom_pi_eq_and_bichar_pow_val_of_isUnit_one_sub_pow

set_option autoImplicit false

open scoped BigOperators

namespace FiniteBicharacter

variable {g d : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)

include hδd in
theorem d_pos : 0 < d := by
  rw [← hδd]; exact Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (NeZero.ne (δ i))

include hδd in
theorem dvd_d (i : Fin g) : δ i ∣ d := by
  rw [← hδd]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

noncomputable def ψ (i : Fin g) : ZMod (δ i) →+ ZMod d :=
  ZMod.lift (δ i) ⟨zmultiplesHom (ZMod d) ((d / δ i : ℕ) : ZMod d), by
    show ((δ i : ℕ) : ℤ) • ((d / δ i : ℕ) : ZMod d) = 0
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (dvd_d δ hδd i), ZMod.natCast_self]⟩

theorem ψ_natCast (i : Fin g) (m : ℕ) : ψ δ hδd i (m : ZMod (δ i)) = ((m * (d / δ i) : ℕ) : ZMod d) := by
  have : ((m : ℤ) : ZMod (δ i)) = (m : ZMod (δ i)) := by simp
  rw [← this, ψ, ZMod.lift_coe]
  show (m : ℤ) • ((d / δ i : ℕ) : ZMod d) = _
  rw [natCast_zsmul, nsmul_eq_mul, Nat.cast_mul]

theorem ψ_apply (i : Fin g) (x : ZMod (δ i)) : ψ δ hδd i x = ((x.val * (d / δ i) : ℕ) : ZMod d) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ψ_natCast δ hδd i x.val

include hδd in
theorem val_ψ (i : Fin g) (x : ZMod (δ i)) : (ψ δ hδd i x).val = x.val * (d / δ i) := by
  haveI : NeZero d := ⟨(d_pos δ hδd).ne'⟩
  rw [ψ_apply, ZMod.val_natCast, Nat.mod_eq_of_lt]
  calc x.val * (d / δ i) < δ i * (d / δ i) :=
        Nat.mul_lt_mul_of_lt_of_le (ZMod.val_lt x) le_rfl
          (Nat.div_pos (Nat.le_of_dvd (d_pos δ hδd) (dvd_d δ hδd i)) (Nat.pos_of_ne_zero (NeZero.ne _)))
    _ = d := Nat.mul_div_cancel' (dvd_d δ hδd i)

theorem pow_eq_pow_mod {R : Type*} [CommRing R] (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (m : ℕ) : ζ ^ m = ζ ^ (m % d) := by
  have hζ' : ζ ^ d = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ, Units.val_one])
  conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hζ', one_pow, one_mul]

theorem isUnit_of_val {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j)) (j : ℕ) (hj : 0 < j) (hjd : j < d) :
    IsUnit ((ζ ^ j : R) - 1) := by
  have := (hζu j hj hjd).neg
  rwa [neg_sub] at this

end FiniteBicharacter

theorem solution
    {g d : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {R : Type*} [CommRing R] (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j)) :
    Nat.card (((i : Fin g) → ZMod (δ i)) →+ ZMod d) = Nat.card ((i : Fin g) → ZMod (δ i)) ∧
    (∀ (h₁ h₂ : (i : Fin g) → ZMod (δ i)) (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d),
      ζ ^ (c (h₁ + h₂)).val = ζ ^ (c h₁).val * ζ ^ (c h₂).val) ∧
    (∀ (h : (i : Fin g) → ZMod (δ i)) (c₁ c₂ : ((i : Fin g) → ZMod (δ i)) →+ ZMod d),
      ζ ^ ((c₁ + c₂) h).val = ζ ^ (c₁ h).val * ζ ^ (c₂ h).val) ∧
    (∀ h : (i : Fin g) → ZMod (δ i), h ≠ 0 → ∃ c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, IsUnit ((ζ ^ (c h).val : R) - 1)) ∧
    (∀ c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, c ≠ 0 → ∃ h : (i : Fin g) → ZMod (δ i), IsUnit ((ζ ^ (c h).val : R) - 1)) := by
  classical
  haveI : NeZero d := ⟨(FiniteBicharacter.d_pos δ hδd).ne'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    apply AddCommGroup.natCard_addMonoidHom_eq_of_isAddCyclic
    intro x
    rw [Nat.card_zmod]
    funext i
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff d (δ i)).mpr (FiniteBicharacter.dvd_d δ hδd i), zero_mul]
  · intro h₁ h₂ c
    rw [map_add, ← pow_add, FiniteBicharacter.pow_eq_pow_mod ζ hζ ((c h₁).val + (c h₂).val), ZMod.val_add]
  · intro h c₁ c₂
    rw [AddMonoidHom.add_apply, ← pow_add, FiniteBicharacter.pow_eq_pow_mod ζ hζ ((c₁ h).val + (c₂ h).val), ZMod.val_add]
  · intro h hh
    obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
      by_contra hall; push Not at hall; exact hh (funext hall)
    refine ⟨(FiniteBicharacter.ψ δ hδd i).comp (Pi.evalAddMonoidHom (fun j => ZMod (δ j)) i), ?_⟩
    apply FiniteBicharacter.isUnit_of_val ζ hζu
    · show 0 < (FiniteBicharacter.ψ δ hδd i (h i)).val
      rw [FiniteBicharacter.val_ψ δ hδd]
      exact Nat.mul_pos (Nat.pos_of_ne_zero fun h0 => hi ((ZMod.val_eq_zero _).mp h0))
        (Nat.div_pos (Nat.le_of_dvd (FiniteBicharacter.d_pos δ hδd) (FiniteBicharacter.dvd_d δ hδd i)) (Nat.pos_of_ne_zero (NeZero.ne _)))
    · exact ZMod.val_lt _
  · intro c hc
    obtain ⟨h, hh⟩ : ∃ h, c h ≠ 0 := by
      by_contra hall; push Not at hall; exact hc (AddMonoidHom.ext hall)
    refine ⟨h, ?_⟩
    exact FiniteBicharacter.isUnit_of_val ζ hζu _ (Nat.pos_of_ne_zero fun h0 => hh ((ZMod.val_eq_zero _).mp h0)) (ZMod.val_lt _)
end S_ZMod_card_addMonoidHom_pi_eq_and_bichar_pow_val_of_isUnit_one_sub_pow
end FermatProofs
end
section
attribute [-simp] Rep.coe_invariantsMap_apply Rep.tateH0Map_mk Rep.coe_tateHNegOneMap_apply Representation.coe_normToInvariants_apply Representation.normBar_mk

set_option autoImplicit false

open scoped BigOperators

theorem ZMod.card_addMonoidHom_pi_and_bicharacter_nondegenerate
    {g d : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {R : Type*} [CommRing R] (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j)) :
    Nat.card (((i : Fin g) → ZMod (δ i)) →+ ZMod d) = Nat.card ((i : Fin g) → ZMod (δ i)) ∧
    (∀ (h₁ h₂ : (i : Fin g) → ZMod (δ i)) (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d),
      ζ ^ (c (h₁ + h₂)).val = ζ ^ (c h₁).val * ζ ^ (c h₂).val) ∧
    (∀ (h : (i : Fin g) → ZMod (δ i)) (c₁ c₂ : ((i : Fin g) → ZMod (δ i)) →+ ZMod d),
      ζ ^ ((c₁ + c₂) h).val = ζ ^ (c₁ h).val * ζ ^ (c₂ h).val) ∧
    (∀ h : (i : Fin g) → ZMod (δ i), h ≠ 0 → ∃ c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, IsUnit ((ζ ^ (c h).val : R) - 1)) ∧
    (∀ c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, c ≠ 0 → ∃ h : (i : Fin g) → ZMod (δ i), IsUnit ((ζ ^ (c h).val : R) - 1)) := by p2m_exact_reverting @_root_.FermatProofs.S_ZMod_card_addMonoidHom_pi_eq_and_bichar_pow_val_of_isUnit_one_sub_pow.solution
end
