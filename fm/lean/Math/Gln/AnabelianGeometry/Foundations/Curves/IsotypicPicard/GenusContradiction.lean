import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.FixedFieldSeparableDegree
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Statement
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties Module

theorem map_mem_primaryComponent {A B : Type} [AddCommGroup A] [AddCommGroup B] {l : ℕ} (hl : l.Prime) (f : A →+ B)
    {x : A} (hx : x ∈ AddCommGroup.primaryComponent A l) : f x ∈ AddCommGroup.primaryComponent B l := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

theorem fR4_z2core (hPuP : PuP) (hHw : FunctionFieldRiemannHurwitz) (hGC : GenusBoundOfPicardInjection) {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {k E : Type}
    [Field k] [CharP k p] [Field E] [Algebra k E] (hk : IsAlgClosed k) (hlp : l ≠ p) (hE : B.IsFunField k E)
    {H H' : Subgroup (E ≃ₐ[k] E)} [Fintype H] [Fintype H'] (hle : H ≤ H')
    (hlt : Fintype.card H < Fintype.card H') {g₁ g₂ : ℕ}
    (hg₁ : B.IsGenus k (IntermediateField.fixedField H) g₁)
    (hg₂ : B.IsGenus k (IntermediateField.fixedField H') g₂) (hg2 : 2 ≤ g₂) (n s : ℕ)
    (hdiv : ∀ x ∈ AddCommGroup.primaryComponent (B.Pic k (IntermediateField.fixedField H)) l,
      ∃ y ∈ AddCommGroup.primaryComponent (B.Pic k (IntermediateField.fixedField H)) l,
        ((Fintype.card H * n * l ^ s * Fintype.card H : ℕ) : ℤ) • y = x)
    (hzero : ∀ y ∈ AddCommGroup.primaryComponent (B.Pic k E) l,
      n • (((l : ℤ) ^ s) • ∑ h : H, B.Pic.push (kaA (h : E ≃ₐ[k] E)) y -
        ((l : ℤ) ^ (s - 1)) • ∑ h : H', B.Pic.push (kaA (h : E ≃ₐ[k] E)) y) = 0) : False := by
  have hl : l.Prime := Fact.out
  set E₁ := IntermediateField.fixedField H with hE₁d
  set E₂ := IntermediateField.fixedField H' with hE₂d
  have hE₁ : B.IsFunField k E₁ := PadicSections.G.FixedFieldFunctionField.funField H hE
  have hE₂ : B.IsFunField k E₂ := PadicSections.G.FixedFieldFunctionField.funField H' hE
  set a₂₁ := IntermediateField.inclusion (fixedField_le_fixedField_of_le hle) with ha₂₁
  have hP₁ := hPuP k E₁ E E hk hE₁ hE hE E₁.val (AlgHom.id k E)
  have hP₂ := hPuP k E₂ E E hk hE₂ hE hE E₂.val (AlgHom.id k E)
  have hP₂₁ := hPuP k E₂ E₁ E hk hE₂ hE₁ hE a₂₁ E₁.val
  have hcomp : E₁.val.comp a₂₁ = E₂.val := AlgHom.ext fun x => rfl
  have hpuc : pu E₂.val = (pu E₁.val).comp (pu a₂₁) := by rw [← hcomp]; exact hP₂₁.2.2.1
  have hfr : (@Module.finrank E₁ E _ _ (E₁.val : E₁ →ₐ[k] E).toRingHom.toAlgebra.toModule) =
      Fintype.card H := finrank_fixedField_eq_card_subgroup H
  have h6₁ : ∀ y, pu E₁.val (ph E₁.val y) = ∑ γ : H, B.Pic.push (kaA (γ : E ≃ₐ[k] E)) y :=
    hP₁.2.2.2.2.2.1 H (IntermediateField.fieldRange_val E₁).symm
  have h6₂ : ∀ y, pu E₂.val (ph E₂.val y) = ∑ γ : H', B.Pic.push (kaA (γ : E ≃ₐ[k] E)) y :=
    hP₂.2.2.2.2.2.1 H' (IntermediateField.fieldRange_val E₂).symm
  have h5₁ : ∀ x, ph E₁.val (pu E₁.val x) = Fintype.card H • x := fun x => by
    rw [hP₁.2.2.2.2.1 x, hfr]
  have hmain : ∀ x₁ ∈ AddCommGroup.primaryComponent (B.Pic k E₁) l,
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k E₂) l,
        pu a₂₁ z = ((Fintype.card H * n * l ^ s * Fintype.card H : ℕ) : ℤ) • x₁ := by
    intro x₁ hx₁
    have hy : pu E₁.val x₁ ∈ AddCommGroup.primaryComponent (B.Pic k E) l := map_mem_primaryComponent hl _ hx₁
    have hNH : ∑ γ : H, B.Pic.push (kaA (γ : E ≃ₐ[k] E)) (pu E₁.val x₁) =
        Fintype.card H • pu E₁.val x₁ := by
      rw [← h6₁, h5₁, map_nsmul]
    have hNH' : ∑ γ : H', B.Pic.push (kaA (γ : E ≃ₐ[k] E)) (pu E₁.val x₁) =
        pu E₁.val (pu a₂₁ (ph E₂.val (pu E₁.val x₁))) := by
      rw [← h6₂, hpuc]; rfl
    have h0 := hzero _ hy
    rw [hNH, hNH'] at h0
    have hw : pu E₁.val (n • (((l : ℤ) ^ s) • (Fintype.card H • x₁) -
        ((l : ℤ) ^ (s - 1)) • pu a₂₁ (ph E₂.val (pu E₁.val x₁)))) = 0 := by
      rw [← h0, map_nsmul, map_sub, map_zsmul, map_zsmul, map_nsmul]
    have hw2 := congrArg (ph E₁.val) hw
    rw [h5₁, map_zero] at hw2
    refine ⟨((Fintype.card H * n : ℕ) : ℤ) • ((l : ℤ) ^ (s - 1)) • ph E₂.val (pu E₁.val x₁), ?_, ?_⟩
    · exact zsmul_mem (zsmul_mem (map_mem_primaryComponent hl _ hy) _) _
    · rw [map_zsmul, map_zsmul]
      symm
      rw [← sub_eq_zero, ← hw2]
      push_cast
      module
  have hsurj : ∀ x ∈ AddCommGroup.primaryComponent (B.Pic k E₁) l,
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k E₂) l, pu a₂₁ z = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hdiv x hx
    exact hmain y hy
  have hg12 : g₁ ≤ g₂ := hGC p l k hk hlp E₁ E₂ hE₁ hE₂ (B.Pic k E₁)
    (AddCommGroup.primaryComponent (B.Pic k E₁) l).subtype (pu a₂₁) Subtype.val_injective
    (fun x => hsurj x.1 x.2) g₁ g₂ hg₁ hg₂
  have hHw' := hHw k E₂ E₁ hk hE₂ hE₁ a₂₁ g₂ g₁ hg₂ hg₁ (by omega)
  have hsep := fR4_sep2 hle hlt
  have h2 : (2 : ℤ) * ((g₂ : ℤ) - 1) ≤
      ((@Field.finSepDegree E₂ E₁ _ _ a₂₁.toRingHom.toAlgebra : ℕ) : ℤ) * ((g₂ : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hsep) (by omega)
  omega

end PadicSections.G.Mv
