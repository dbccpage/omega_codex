import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_form
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
variable {B : Base}

theorem tcK (D : Datum B) : IsTotallyComplex D.K := by
  let _ : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E D.K

def lvL {D D' : Datum B} (L : DatumLiesOver D D') (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) : DatumLiesOver D (D'.lv nn hnn) :=
  ⟨L.hF, L.reach, L.hP, L.ρ, L.hR, L.ν, L.cont, L.νW, L.νD⟩

theorem lvS {D D' : Datum B} (h : ContainsBadPlacesAbove D D') (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) : ContainsBadPlacesAbove D (D'.lv nn hnn) := h

def c0 (B : Base) : Coef B := ⟨⊥, inferInstance⟩

theorem isOfFinOrder_monoidHom_of_pow_eq_one {G : Type} [Group G] {M : Type} [CommGroup M] (f : G →* M) (k : ℕ) (hk : 0 < k)
    (h : ∀ g, f g ^ k = 1) : IsOfFinOrder f := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact ⟨k, hk, by ext g; simp [MonoidHom.pow_apply, h g]⟩

theorem pt_pow {G : Type} [Group G] {M : Type} [CommGroup M] {f : G →* M} (h : IsOfFinOrder f) :
    ∃ k, 0 < k ∧ ∀ g, f g ^ k = 1 := by
  obtain ⟨k, hk, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 h
  exact ⟨k, hk, fun g => by rw [← MonoidHom.pow_apply, e, MonoidHom.one_apply]⟩

theorem m_zero (hS : WeightRingProperties) {D : Datum B} (χ : Arith D) (h : IsOfFinOrder χ.μ) : ∀ τ, χ.m τ = 0 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hS B D (c0 B)
  obtain ⟨χ0, hμ, hδ, hm, -⟩ := h4 χ.μ χ.δ h χ.fδ
  have := h5 χ χ0 hμ.symm hδ.symm
  subst this; exact hm

theorem pull_ex (hS : WeightRingProperties) {D D' : Datum B} (L : DatumLiesOver D D') (χ : Arith D) (hμ : IsOfFinOrder χ.μ) :
    ∃ χ' : Arith D', Pull L χ χ' ∧ ∀ n, χ.Lev n → χ'.Lev n := by
  set η : WeightGroup D' × Dg D' →* (Ql B.p)ˣ := (χ.μ.coprod χ.δ).comp L.ν with hη
  obtain ⟨a, ha, ea⟩ := pt_pow hμ
  obtain ⟨b, hb, eb⟩ := pt_pow χ.fδ
  have hp : ∀ g, η g ^ (a * b) = 1 := by
    intro g
    simp only [hη, MonoidHom.comp_apply, MonoidHom.coprod_apply, mul_pow]
    rw [pow_mul, ea, one_pow, mul_comm a b, pow_mul, eb, one_pow, one_mul]
  obtain ⟨-, -, -, h4, -⟩ := hS B D' (c0 B)
  obtain ⟨χ', h1, h2, hm, -⟩ := h4 (η.comp (MonoidHom.inl _ _)) (η.comp (MonoidHom.inr _ _))
    (isOfFinOrder_monoidHom_of_pow_eq_one _ (a * b) (Nat.mul_pos ha hb) fun g => hp _) (isOfFinOrder_monoidHom_of_pow_eq_one _ (a * b) (Nat.mul_pos ha hb) fun g => hp _)
  refine ⟨χ', ⟨fun g => ?_, hm⟩, fun n hn x => ?_⟩
  · rw [h1, h2]
    simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    rw [← Units.val_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    simp [hη, MonoidHom.coprod_apply]
  · rw [h2]
    simp only [hη, MonoidHom.comp_apply, MonoidHom.inr_apply, L.νD, MonoidHom.coprod_apply, map_one, one_mul]
    have : (fun i => ∑ i' with L.ρ i' = i, ((B.p : ℤ_[B.p]) ^ n • x) i') =
        (B.p : ℤ_[B.p]) ^ n • fun i => ∑ i' with L.ρ i' = i, x i' := by
      ext i; simp [Finset.mul_sum]
    rw [this, hn]
end ArtinGaloisProofs.F8T_form
