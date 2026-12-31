import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.NonzeroCharacter

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

lemma relIndex_conj (B K K' : Subgroup AbsGaloisRat) (τ : AbsGaloisRat) (hB : ∀ g, g ∈ B ↔ τ⁻¹ * g * τ ∈ B)
    (hK : ∀ g, g ∈ K' ↔ τ⁻¹ * g * τ ∈ K) : B.relIndex K' = B.relIndex K := by
  let f : AbsGaloisRat →* AbsGaloisRat := (MulAut.conj τ).toMonoidHom
  have hf : Function.Injective f := (MulAut.conj τ).injective
  have hmap : ∀ S S' : Subgroup AbsGaloisRat, (∀ g, g ∈ S' ↔ τ⁻¹ * g * τ ∈ S) → S.map f = S' := fun S S' h => by
    ext g
    rw [h, Subgroup.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa [f, mul_assoc] using hk
    · intro hg
      exact ⟨τ⁻¹ * g * τ, hg, by simp [f, mul_assoc]⟩
  have e1 := hmap B B hB
  have e2 := hmap K K' hK
  calc B.relIndex K' = (B.map f).relIndex (K.map f) := by rw [e1, e2]
    _ = B.relIndex K := Subgroup.relIndex_map_map_of_injective _ _ hf

lemma dec_conj {w : Ideal Zb} {τ : AbsGaloisRat} (g : AbsGaloisRat) : g ∈ DecompositionGroupAt (τ • w) ↔ τ⁻¹ * g * τ ∈ DecompositionGroupAt w := by
  show g • τ • w = τ • w ↔ (τ⁻¹ * g * τ) • w = w
  rw [mul_smul, mul_smul]
  constructor
  · intro h; rw [h, ← mul_smul, inv_mul_cancel, one_smul]
  · intro h
    have := congrArg (τ • ·) h
    simp only [← mul_smul, mul_inv_cancel_left] at this
    simpa [← mul_smul] using this

lemma gal_conj {t t' : Fld} (hn : ∀ g ∈ Gal t, ∀ x ∈ t', g x ∈ t') {τ : AbsGaloisRat} (hτ : τ ∈ Gal t) (g : AbsGaloisRat) :
    g ∈ Gal t' ↔ τ⁻¹ * g * τ ∈ Gal t' := by
  constructor
  · intro hg
    refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
    simp only [AlgEquiv.mul_apply]
    rw [CharactersWithLocalConditions.mem_Gal.1 hg _ (hn τ hτ x hx)]
    simp
  · intro hg
    refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
    have h1 := CharactersWithLocalConditions.mem_Gal.1 hg _ (hn τ⁻¹ ((Gal t).inv_mem hτ) x hx)
    simp only [AlgEquiv.mul_apply] at h1
    have := congrArg τ h1
    simpa using this

lemma index_ker_char {D : Subgroup AbsGaloisRat} {l : ℕ} (hl : l.Prime) (χ : AbsGaloisRat → ZMod l)
    (hadd : ∀ a ∈ D, ∀ b ∈ D, χ (a * b) = χ a + χ b) (hne : ∃ g ∈ D, χ g ≠ 0) (K : Subgroup AbsGaloisRat)
    (hK : ∀ g, g ∈ K ↔ g ∈ D ∧ χ g = 0) : K.relIndex D = l := by
  have : Fact l.Prime := ⟨hl⟩
  have h1 : χ 1 = 0 := by
    have := hadd 1 D.one_mem 1 D.one_mem; simp only [mul_one] at this; exact add_eq_left.1 this.symm
  have hpow : ∀ g ∈ D, ∀ n : ℕ, χ (g ^ n) = n * χ g := fun g hg n => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hadd _ (D.pow_mem hg n) _ hg, ih]; push_cast; ring
  obtain ⟨g, hg, hχg⟩ := hne
  let Φ : D →* Multiplicative (ZMod l) :=
    { toFun := fun a => Multiplicative.ofAdd (χ a)
      map_one' := by simp [h1]
      map_mul' := fun a b => by simp [hadd a a.2 b b.2] }
  have hsurj : Function.Surjective Φ := fun a => by
    refine ⟨⟨g ^ (Multiplicative.toAdd a / χ g).val, D.pow_mem hg _⟩, ?_⟩
    simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hpow g hg, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hχg]; rfl
  have hker : K.subgroupOf D = Φ.ker := by
    ext a; simp [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Φ, hK, a.2]
  rw [Subgroup.relIndex, hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card]
  simp

end ArtinGaloisProofs.b1_b21
