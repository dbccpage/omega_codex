import Mathlib
set_option autoImplicit false
open MonoidAlgebra

namespace ArtinGaloisProofs.EigenspaceRankAlgebra

section
variable {O Δ : Type} [CommRing O] [Group Δ]

def eig (H : Subgroup Δ) (θ : H →* Oˣ) (M : Type) [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O Δ) M]
    [IsScalarTower O (MonoidAlgebra O Δ) M] : Submodule O M where
  carrier := {x | ∀ h : H, MonoidAlgebra.of O Δ h • x = (θ h : O) • x}
  add_mem' hx hy h := by rw [smul_add, smul_add, hx h, hy h]
  zero_mem' h := by rw [smul_zero, smul_zero]
  smul_mem' c x hx h := by rw [smul_comm, hx h, smul_comm]

theorem coeff_of_mul (g a : Δ) (x : MonoidAlgebra O Δ) : (MonoidAlgebra.of O Δ g * x).coeff a = x.coeff (g⁻¹ * a) := by
  rw [MonoidAlgebra.of_apply, coeff_single_mul_eq_mul_coeff (g⁻¹ * a) (fun m _ => eq_inv_mul_iff_mul_eq.symm), one_mul]

variable [Finite Δ] (H : Subgroup Δ) (θ : H →* Oˣ)

theorem out_mem (g : Δ) : (Quotient.out (QuotientGroup.mk g : Δ ⧸ H))⁻¹ * g ∈ H :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

noncomputable def eigEquiv (r : ℕ) : eig H θ (Fin r → MonoidAlgebra O Δ) ≃ₗ[O] (Fin r × (Δ ⧸ H) → O) where
  toFun x := fun a => (x.1 a.1).coeff (Quotient.out a.2)⁻¹
  map_add' x y := funext fun a => by simp [coeff_add]
  map_smul' c x := funext fun a => by simp
  invFun v := ⟨fun i => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g =>
      (θ ⟨_, out_mem H g⁻¹⟩ : O) * v (i, (g⁻¹ : Δ))), by
    intro h
    funext i
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    simp only [Pi.smul_apply, smul_eq_mul, coeff_of_mul, coeff_smul_apply, Finsupp.coe_equivFunOnFinite_symm]
    have e : (((h : Δ)⁻¹ * g)⁻¹ : Δ) = g⁻¹ * h := by group
    have eq : (QuotientGroup.mk (g⁻¹ * h) : Δ ⧸ H) = QuotientGroup.mk g⁻¹ :=
      QuotientGroup.mk_mul_of_mem _ h.2
    simp only [e, eq]
    rw [← mul_assoc (θ h : O), ← Units.val_mul, mul_comm (θ h), ← map_mul]
    congr 3
    exact Subtype.ext (by simp [mul_assoc])⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    have := congrArg (fun z : MonoidAlgebra O Δ => z.coeff (Quotient.out (QuotientGroup.mk g⁻¹ : Δ ⧸ H))⁻¹)
      (congrFun (x.2 ⟨_, out_mem H g⁻¹⟩) i)
    simp only [Pi.smul_apply, smul_eq_mul, coeff_of_mul, coeff_smul_apply] at this
    refine this.symm.trans (congrArg _ ?_)
    group
  right_inv v := by
    funext a
    obtain ⟨i, c⟩ := a
    simp only [Finsupp.coe_equivFunOnFinite_symm, inv_inv, QuotientGroup.out_eq']
    simp [show (⟨(1 : Δ), H.one_mem⟩ : H) = 1 from rfl]

theorem finrank_eig [Nontrivial O] (r : ℕ) :
    Module.finrank O (eig H θ (Fin r → MonoidAlgebra O Δ)) = r * H.index := by
  have : Fintype (Δ ⧸ H) := Fintype.ofFinite _
  rw [(eigEquiv H θ r).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]

theorem finrank_image [Nontrivial O] (r : ℕ) {M : Type} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O Δ) M]
    [IsScalarTower O (MonoidAlgebra O Δ) M] (e : M →ₗ[MonoidAlgebra O Δ] M) (he : e ∘ₗ e = e)
    (f : (Fin r → MonoidAlgebra O Δ) →ₗ[MonoidAlgebra O Δ] M) (hf : Function.Injective f)
    (hr : LinearMap.range f = LinearMap.range e) :
    Module.finrank O (Submodule.span O {x : M | e x = x ∧ ∀ h : H, MonoidAlgebra.of O Δ h • x = (θ h : O) • x}) =
      r * H.index := by
  have : Submodule.span O {x : M | e x = x ∧ ∀ h : H, MonoidAlgebra.of O Δ h • x = (θ h : O) • x} =
      (eig H θ _).map (f.restrictScalars O) := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro x ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ : x ∈ LinearMap.range f := hr ▸ ⟨x, h1⟩
      exact ⟨a, fun h => hf (by rw [map_smul, LinearMap.map_smul_of_tower, h2 h]), rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨?_, fun h => ?_⟩
      · obtain ⟨y, hy⟩ : f a ∈ LinearMap.range e := hr ▸ LinearMap.mem_range_self f a
        show e (f a) = f a
        rw [← hy]
        exact LinearMap.congr_fun he y
      · show _ • f a = _ • f a
        rw [← map_smul, ha h, LinearMap.map_smul_of_tower]
  rw [this, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (f.restrictScalars O) hf (eig H θ _)),
    finrank_eig H θ r]

end
end ArtinGaloisProofs.EigenspaceRankAlgebra
