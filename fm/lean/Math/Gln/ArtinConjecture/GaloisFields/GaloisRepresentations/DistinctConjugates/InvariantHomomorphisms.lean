import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.Inertia
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Preliminaries.InvariantHomomorphism
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.DecompositionGroups

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsAbelianProPQuotient₂ SmallV sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
noncomputable section
namespace ArtinGaloisProofs.InertiaImageInvariantHom

variable {p : ℕ} [Fact p.Prime]

theorem conj_mem_inertia_smul₁₆ {P : Ideal Zb} {g h : AbsGaloisRat} (hh : h ∈ Ine P) : g * h * g⁻¹ ∈ Ine (g • P) := by
  show ∀ x : Zb, (g * h * g⁻¹) • x - x ∈ g • P
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_smul,
    show g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ by group, mul_smul]
  exact hh _

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (g : AbsGaloisRat) : (g • P).IsMaximal := by
  haveI := hP
  rw [Ideal.pointwise_smul_eq_comap]
  infer_instance

theorem inv_of_vanish {dW : ℕ} {F A Ω : Fld} (hA : F ≤ A) (hΩ : F ≤ Ω) (hinf : Ω ⊓ A = F)
    (hn : ∀ g ∈ Gal F, ∀ x ∈ Ω, g x ∈ Ω)
    (hAn : ∀ g ∈ Gal F, ∀ h ∈ Gal A, g * h * g⁻¹ ∈ Gal A)
    {lam : AbsGaloisRat → Fin dW → ℤ_[p]} (hl : ∀ a ∈ Gal A, ∀ b ∈ Gal A, lam (a * b) = lam a + lam b)
    (U : Subgroup AbsGaloisRat) (hU : IsOpen (U : Set AbsGaloisRat)) (h0 : ∀ h ∈ U ⊓ Gal (A ⊔ Ω), lam h = 0) :
    ∀ g ∈ Gal F, ∀ h ∈ Gal A, lam (g * h * g⁻¹) = lam h := by
  have := Subgroup.quotient_finite_of_isOpen U hU
  have := Subgroup.finiteIndex_of_finite_quotient (H := U)
  have hvan : ∀ h ∈ Gal (A ⊔ Ω), lam h = 0 := by
    intro h hh
    obtain ⟨n, hn0, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (H := U) Subgroup.FiniteIndex.index_ne_zero h
    have hA' := (ArtinGaloisProofs.b1_b23.gal_sup.mp hh).1
    have one : lam 1 = 0 := by
      have := hl 1 (one_mem _) 1 (one_mem _)
      rw [one_mul] at this
      exact left_eq_add.mp this
    have e : ∀ m : ℕ, lam (h ^ m) = m • lam h := by
      intro m
      induction m with
      | zero => simp [one]
      | succ m ih => rw [pow_succ, hl _ (pow_mem hA' m) _ hA', ih, succ_nsmul]
    have hz := h0 _ ⟨hmem, pow_mem hh n⟩
    rw [e] at hz
    exact (smul_eq_zero.mp hz).resolve_left hn0.ne'
  have key : ∀ g ∈ Gal Ω, ∀ h ∈ Gal A, lam (g * h * g⁻¹) = lam h := by
    intro g hg h hh
    have hgF := ArtinGaloisProofs.b1_b23.gal_anti hΩ hg
    have h1 : g * h * g⁻¹ * h⁻¹ ∈ Gal (A ⊔ Ω) := by
      refine ArtinGaloisProofs.b1_b23.gal_sup.mpr ⟨mul_mem (hAn g hgF h hh) (inv_mem hh), ?_⟩
      have h2 : h * g⁻¹ * h⁻¹ ∈ Gal Ω :=
        ArtinGaloisProofs.b1_b23.conj_of_stab (fun x hx => hn _ (inv_mem (ArtinGaloisProofs.b1_b23.gal_anti hA hh)) x hx) (inv_mem hg)
      simpa [mul_assoc] using mul_mem hg h2
    have := hl _ (ArtinGaloisProofs.b1_b23.gal_sup.mp h1).1 h hh
    rw [hvan _ h1, zero_add, inv_mul_cancel_right] at this
    exact this
  intro g hg h hh
  obtain ⟨b, hb, a, ha, rfl⟩ := ArtinGaloisProofs.b1_b23.gal_eq_mul hA hΩ hinf hn hg
  have h3 : a * h * a⁻¹ ∈ Gal A := hAn a (ArtinGaloisProofs.b1_b23.gal_anti hΩ ha) h hh
  have hx : b * a * h * (b * a)⁻¹ = b * (a * h * a⁻¹) * b⁻¹ := by group
  have e1 := hl _ (mul_mem hb h3) _ (inv_mem hb)
  have e2 := hl _ hb _ h3
  have e3 := hl _ hb _ (inv_mem hb)
  rw [mul_inv_cancel, hvan 1 (one_mem _)] at e3
  rw [hx, e1, e2, key a ha h hh, add_comm (lam b) (lam h), add_assoc, ← e3, add_zero]

end ArtinGaloisProofs.InertiaImageInvariantHom
