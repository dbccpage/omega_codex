import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
set_option autoImplicit false
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
noncomputable section
namespace ArtinGaloisProofs.KummerLocalPowers

theorem zpa {l : ℕ} [NeZero l] {ζ : Qb} (h : ζ ^ l = 1) (a b : ZMod l) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]

theorem decompositionGroup_le_gal₂ (F : Fld) (v : ArtinGalois.Data.PlaceOfAlgebraicClosure) : ArtinGalois.Data.DecompositionGroupAt₂ F v ≤ Gal F := by
  cases v <;> exact inf_le_right

theorem fixF {F : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal F) {x : Qb} (hx : x ∈ F) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

theorem glob {F : Fld} {l : ℕ} (hl : l.Prime) {ζ : Qb} (hζ : IsPrimitiveRoot ζ l) (ζF : ζ ∈ F)
    (Z : Finset ArtinGalois.Data.PlaceOfAlgebraicClosure) (χ : ArtinGalois.Data.PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod l) (X : ArtinGalois.Data.PlaceOfAlgebraicClosure → Qb)
    (hX : ∀ v ∈ Z, ∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F v, g (X v) = ζ ^ (χ v g).val * X v)
    {a : Qb} (ha : a ∈ F) (a0 : a ≠ 0)
    (hy : ∀ v ∈ Z, ∃ y : Qb, (∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F v, g y = y) ∧ a = X v ^ l * y ^ l) :
    ∃ ψ : AbsGaloisRat → ZMod l, ArtinGalois.BNodes9.LocHom (Gal F) ψ ∧ ∀ v ∈ Z, ∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F v, ψ g = χ v g := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have z1 : ζ ^ l = 1 := hζ.pow_eq_one
  obtain ⟨R, hR⟩ := IsAlgClosed.exists_pow_nat_eq a hl.pos
  have R0 : R ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hR; exact a0 hR.symm
  have roots : ∀ Y : Qb, Y ^ l = a → ∃ k : ZMod l, R = ζ ^ k.val * Y := fun Y hY => by
    have Y0 : Y ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hY; exact a0 hY.symm
    have w1 : (R / Y) ^ l = 1 := by rw [div_pow, hR, hY, div_self a0]
    obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one w1
    refine ⟨(i : ZMod l), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, e, div_mul_cancel₀ _ Y0]
  have uniq : ∀ k k' : ZMod l, ζ ^ k.val * R = ζ ^ k'.val * R → k = k' := fun k k' e =>
    ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt k) (ZMod.val_lt k') (mul_right_cancel₀ R0 e))
  have exK : ∀ g ∈ Gal F, ∃ k : ZMod l, g R = ζ ^ k.val * R := fun g hg => by
    have : (g R) ^ l = a := by rw [← map_pow, hR, fixF hg ha]
    obtain ⟨k, hk⟩ := roots (g R) this
    refine ⟨-k, ?_⟩
    have e : ζ ^ (-k).val * ζ ^ k.val = 1 := by rw [← zpa z1, neg_add_cancel, ZMod.val_zero, pow_zero]
    conv_rhs => rw [hk, ← mul_assoc, e, one_mul]
  classical
  let ψ : AbsGaloisRat → ZMod l := fun g => if h : ∃ k : ZMod l, g R = ζ ^ k.val * R then h.choose else 0
  have hψ : ∀ g ∈ Gal F, g R = ζ ^ (ψ g).val * R := fun g hg => by
    have h := exK g hg
    simp only [ψ, dif_pos h]; exact h.choose_spec
  have hψu : ∀ g ∈ Gal F, ∀ k : ZMod l, g R = ζ ^ k.val * R → ψ g = k := fun g hg k e =>
    uniq _ _ ((hψ g hg).symm.trans e)
  have ζfix : ∀ g ∈ Gal F, ∀ n : ℕ, g (ζ ^ n) = ζ ^ n := fun g hg n => by rw [map_pow, fixF hg ζF]
  have hom : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ψ (a * b) = ψ a + ψ b := fun x hx y hy => by
    refine hψu _ (mul_mem hx hy) _ ?_
    rw [AlgEquiv.mul_apply, hψ y hy, map_mul, ζfix x hx, hψ x hx, zpa z1]; ring
  refine ⟨ψ, ⟨hom, IntermediateField.adjoin ℚ {R}, ?_, fun x hx h hh => ?_⟩, fun v hv g hg => ?_⟩
  · exact IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic R).isIntegral
  · have hh1 := (Subgroup.mem_inf.1 hh).1
    have hh2 := (Subgroup.mem_inf.1 hh).2
    have : ψ h = 0 := hψu h hh1 0 (by
      rw [ZMod.val_zero, pow_zero, one_mul]
      exact fixF hh2 (IntermediateField.mem_adjoin_simple_self ℚ R))
    rw [hom x hx h hh1, this, add_zero]
  · have hgF := decompositionGroup_le_gal₂ F v hg
    obtain ⟨y, hyf, hya⟩ := hy v hv
    obtain ⟨j, hj⟩ := roots (X v * y) (by rw [mul_pow, hya])
    refine hψu g hgF _ ?_
    rw [hj, map_mul, ζfix g hgF, map_mul, hX v hv g hg, hyf g hg]
    ring

end ArtinGaloisProofs.KummerLocalPowers
