import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.Descent
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.KummerCocycles
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.RestrictionInjectiveH2
open Matrix ArtinGalois.Data DworkFamily.St

variable {l d : ℕ} [hl : Fact l.Prime]

def cyclotomicCharModL (l : ℕ) [Fact l.Prime] (g : AbsGaloisRat) : ZMod (l ^ 1) := PadicInt.toZModPow 1 (ArtinSoluble.Cheb.padicCyclotomicCharacter₂ l g : ℤ_[l])

theorem cyclotomicCharModL_mul (a b : AbsGaloisRat) : cyclotomicCharModL l (a * b) = cyclotomicCharModL l a * cyclotomicCharModL l b := by
  simp only [cyclotomicCharModL, map_mul, Units.val_mul]

theorem cyclotomicCharModL_one : cyclotomicCharModL l 1 = 1 := by simp [cyclotomicCharModL]

section U
variable (F : Fld) (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l))
  (hρ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1)

def TrivializingSubgroup : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal F ∧ ρ g = 1 ∧ cyclotomicCharModL l g = 1}
  mul_mem' := fun {a b} ha hb => ⟨(Gal F).mul_mem ha.1 hb.1, by rw [hρ a ha.1 b hb.1, ha.2.1, hb.2.1, one_mul],
    by rw [cyclotomicCharModL_mul, ha.2.2, hb.2.2, one_mul]⟩
  one_mem' := ⟨(Gal F).one_mem, h1, cyclotomicCharModL_one⟩
  inv_mem' := fun {a} ha => ⟨(Gal F).inv_mem ha.1, by
      have := hρ a ha.1 a⁻¹ ((Gal F).inv_mem ha.1)
      rw [mul_inv_cancel, h1, ha.2.1, one_mul] at this; exact this.symm, by
      have := cyclotomicCharModL_mul (l := l) a a⁻¹
      rw [mul_inv_cancel, cyclotomicCharModL_one, ha.2.2, one_mul] at this; exact this.symm⟩

theorem mem_trivializingSubgroup {g : AbsGaloisRat} : g ∈ TrivializingSubgroup F ρ hρ h1 ↔ g ∈ Gal F ∧ ρ g = 1 ∧ cyclotomicCharModL l g = 1 := Iff.rfl

def galoisUnitsHom : Gal F →* (Matrix (Fin d) (Fin d) (ZMod l))ˣ where
  toFun a := ⟨ρ a, ρ (a⁻¹ : Gal F), by rw [← hρ _ a.2 _ (a⁻¹ : Gal F).2]; simp [h1],
    by rw [← hρ _ (a⁻¹ : Gal F).2 _ a.2]; simp [h1]⟩
  map_one' := Units.ext (by simp [h1])
  map_mul' a b := Units.ext (hρ a a.2 b b.2)

theorem idx (hc : Nat.Coprime (Nat.card (ρ '' (Gal F : Set AbsGaloisRat))) l) :
    IsUnit ((Nat.card (Gal F ⧸ (TrivializingSubgroup F ρ hρ h1).subgroupOf (Gal F)) : ℕ) : ZMod l) := by
  set φe : Gal F →* (ZMod (l ^ 1))ˣ :=
    (Units.map (PadicInt.toZModPow (p := l) 1).toMonoidHom).comp ((ArtinSoluble.Cheb.padicCyclotomicCharacter₂ l).toMonoidHom.comp (Gal F).subtype)
  set φ := (galoisUnitsHom F ρ hρ h1).prod φe
  have hker : φ.ker = (TrivializingSubgroup F ρ hρ h1).subgroupOf (Gal F) := by
    ext a
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_trivializingSubgroup, φ, MonoidHom.prod_apply, Prod.mk_eq_one,
      Units.ext_iff, galoisUnitsHom, φe, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_one, MonoidHom.comp_apply,
      Units.coe_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨h1', h2'⟩; exact ⟨a.2, h1', h2'⟩
    · rintro ⟨-, h1', h2'⟩; exact ⟨h1', h2'⟩
  rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, ZMod.isUnit_iff_coprime]
  have hle : φ.range ≤ (galoisUnitsHom F ρ hρ h1).range.prod φe.range := by
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩
  have d1 := Subgroup.card_dvd_of_le hle
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod] at d1
  have cρ : Nat.card (galoisUnitsHom F ρ hρ h1).range = Nat.card (ρ '' (Gal F : Set AbsGaloisRat)) := by
    have e : ρ '' (Gal F : Set AbsGaloisRat) = Units.val '' ((galoisUnitsHom F ρ hρ h1).range : Set _) := by
      ext m; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, a.2, rfl⟩
    rw [e, Nat.card_image_of_injective Units.val_injective]; rfl
  have ce : Nat.card φe.range ∣ l - 1 := by
    haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
    have := Subgroup.card_subgroup_dvd_card φe.range
    have e : Nat.totient (l ^ 1) = l - 1 := by rw [pow_one, Nat.totient_prime hl.out]
    rwa [Nat.card_eq_fintype_card (α := (ZMod (l ^ 1))ˣ), ZMod.card_units_eq_totient, e] at this
  have cl : Nat.Coprime (l - 1) l := (Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl.out).2
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hl.out.one_lt) (Nat.sub_lt hl.out.pos one_pos)))
  rw [cρ] at d1
  exact Nat.Coprime.coprime_dvd_left d1 (Nat.Coprime.mul hc (Nat.Coprime.coprime_dvd_left ce cl))

end U
section more
variable (F : Fld) (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l))
  (hρ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1)

theorem isOpen_trivializingSubgroup [FiniteDimensional ℚ F] (F1 : Fld) [FiniteDimensional ℚ F1] (hF1 : ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1) :
    IsOpen ((TrivializingSubgroup F ρ hρ h1 : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  set ζ : Qb := ArtinSoluble.Qb.zeta (l ^ 1)
  set K : Fld := IntermediateField.adjoin ℚ {ζ}
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) ζ)
  refine Subgroup.isOpen_mono (H₁ := Gal F ⊓ Gal F1 ⊓ Gal K) ?_ (((isOpen_gal F).inter (isOpen_gal F1)).inter (isOpen_gal K))
  rintro g ⟨⟨hgF, hg1⟩, hgK⟩
  refine ⟨hgF, hF1 g ⟨hg1, hgF⟩, ?_⟩
  have hζ : g ζ = ζ ^ 1 := by
    rw [pow_one]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgK ζ (IntermediateField.subset_adjoin ℚ {ζ} rfl)
  have := ArtinSoluble.Cheb.toZModPow_padicCyclotomicCharacter (ArtinSoluble.Qb.zeta_prim (l ^ 1)) hζ
  simpa [cyclotomicCharModL] using this

theorem cyclotomicCharModL_conj (h2 : l ≠ 2) : cyclotomicCharModL l ArtinSoluble.Qb.conj ≠ 1 := by
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have hz := ArtinSoluble.Qb.zeta_prim (l ^ 1)
  set ζ : Qb := ArtinSoluble.Qb.zeta (l ^ 1)
  have hc : ArtinSoluble.Qb.conj ζ * ζ = ζ ^ 0 := ArtinSoluble.Qb.toC.injective (by
    rw [map_mul, ArtinSoluble.Qb.toComplex_conj, Complex.conj_mul', (hz.map_of_injective ArtinSoluble.Qb.toC.injective).norm'_eq_one (NeZero.ne _)]
    simp)
  have hl1 : 1 ≤ l := hl.out.one_lt.le
  have hpow : ζ ^ (l - 1) * ζ = ζ ^ 0 := by
    rw [← pow_succ, Nat.sub_add_cancel hl1, pow_zero]; simpa using hz.pow_eq_one
  have hζ0 : ζ ≠ 0 := hz.ne_zero (NeZero.ne _)
  have e : ArtinSoluble.Qb.conj ζ = ζ ^ (l - 1) := mul_right_cancel₀ hζ0 (hc.trans hpow.symm)
  have hm := ArtinSoluble.Cheb.toZModPow_padicCyclotomicCharacter hz e
  have h3 : 2 < l ^ 1 := by rw [pow_one]; exact lt_of_le_of_ne hl.out.two_le (Ne.symm h2)
  haveI : Fact (2 < l ^ 1) := ⟨h3⟩
  have hl0 : ((l : ℕ) : ZMod (l ^ 1)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact ⟨1, by ring⟩
  simp only [cyclotomicCharModL]
  rw [hm, Nat.cast_sub hl1, hl0, Nat.cast_one, zero_sub]
  exact ZMod.neg_one_ne_one

theorem conj_not_mem (h2 : l ≠ 2) (g : AbsGaloisRat) : g * ArtinSoluble.Qb.conj * g⁻¹ ∉ TrivializingSubgroup F ρ hρ h1 := by
  intro h
  have e := h.2.2
  rw [cyclotomicCharModL_mul, cyclotomicCharModL_mul, mul_comm (cyclotomicCharModL l g), mul_assoc, ← cyclotomicCharModL_mul, mul_inv_cancel, cyclotomicCharModL_one, mul_one] at e
  exact cyclotomicCharModL_conj h2 e
end more

end ArtinGaloisProofs.RestrictionInjectiveH2
