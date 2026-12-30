import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.SpecializationFactorization
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG

variable {T : Type} [CommRing T] {g : ℕ}

theorem factor_through_quotient_of_sq_zero {k : Type} [Field k] (I : Ideal T) (hI : I * I = ⊥) (t : Sp k ⟶ Sp T) :
    ∃ t' : Sp k ⟶ Sp (T ⧸ I), t = t' ≫ spm (Ideal.Quotient.mk I) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  have hk : ∀ a ∈ I, φ.hom a = 0 := fun a ha => by
    have h1 : a * a = 0 := by
      have := Ideal.mul_mem_mul ha ha
      rwa [hI, Ideal.mem_bot] at this
    have h2 := congrArg φ.hom h1
    simpa using h2
  refine ⟨spm (Ideal.Quotient.lift I φ.hom hk), ?_⟩
  rw [spm, spm, ← Spec.map_comp]
  congr 1

section
variable {Tq : Type} [CommRing Tq] {σ : T →+* Tq} {X Y₁ Y₂ : AbS T g} {X' Y' : AbS Tq g} {g₀ : X'.A ⟶ X.A}
  {g₁ : Y'.A ⟶ Y₁.A} {g₂ : Y'.A ⟶ Y₂.A} {f₁ : Hom X Y₁} {f₂ : Hom X Y₂} {f' : Hom X' Y'}

theorem pt_step (hX : IsBC σ X X' g₀) (h₁ : IsBC σ Y₁ Y' g₁) (h₂ : IsBC σ Y₂ Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {Z : SmallScheme₄} (t' : Z ⟶ Sp Tq)
    (x : X.Pt (t' ≫ spm σ)) (hx : Hom.app f₁ _ x = 0) : Hom.app f₂ _ x = 0 := by
  obtain ⟨eX, hX'⟩ := _root_.UnitaryShimuraModels.bcPt_holds T Tq σ g X X' g₀ hX Z t'
  obtain ⟨a₁, b₁⟩ := _root_.UnitaryShimuraModels.bcPt_holds T Tq σ g Y₁ Y' g₁ h₁ Z t'
  obtain ⟨a₂, b₂⟩ := _root_.UnitaryShimuraModels.bcPt_holds T Tq σ g Y₂ Y' g₂ h₂ Z t'
  have hx' : (eX.symm x).1 ≫ g₀ = x.1 := by rw [← hX', AddEquiv.apply_symm_apply]
  have c₁ : a₁ (Hom.app f' t' (eX.symm x)) = Hom.app f₁ _ x := Subtype.ext (by
    rw [b₁, Hom.app_val, Hom.app_val, Category.assoc, e₁, ← Category.assoc, hx'])
  have c₂ : a₂ (Hom.app f' t' (eX.symm x)) = Hom.app f₂ _ x := Subtype.ext (by
    rw [b₂, Hom.app_val, Hom.app_val, Category.assoc, e₂, ← Category.assoc, hx'])
  have z : Hom.app f' t' (eX.symm x) = 0 := a₁.injective (by rw [c₁, hx, map_zero])
  rw [← c₂, z, map_zero]

theorem pt_step' (hX : IsBC σ X X' g₀) (h₁ : IsBC σ Y₁ Y' g₁) (h₂ : IsBC σ Y₂ Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {Z : SmallScheme₄} (t : Z ⟶ Sp T) (t' : Z ⟶ Sp Tq)
    (h : t = t' ≫ spm σ) (x : X.Pt t) (hx : Hom.app f₁ _ x = 0) : Hom.app f₂ _ x = 0 := by
  subst h
  exact pt_step hX h₁ h₂ e₁ e₂ t' x hx
end

section
variable {I : Ideal T} {X Y₁ Y₂ : AbS T g} {X' Y' : AbS (T ⧸ I) g} {g₀ : X'.A ⟶ X.A}
  {g₁ : Y'.A ⟶ Y₁.A} {g₂ : Y'.A ⟶ Y₂.A} {f₁ : Hom X Y₁} {f₂ : Hom X Y₂} {f' : Hom X' Y'}

theorem tors_mod (hI : I * I = ⊥) (hX : IsBC (Ideal.Quotient.mk I) X X' g₀) (h₁ : IsBC (Ideal.Quotient.mk I) Y₁ Y' g₁)
    (h₂ : IsBC (Ideal.Quotient.mk I) Y₂ Y' g₂) (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂)
    {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : T)) {A : Type} [CommRing A] [Algebra T A] (x : X.P A)
    (hx : Hom.app f₁ _ x = 0) (hMx : M • Hom.app f₂ _ x = 0) : Hom.app f₂ _ x = 0 := by
  refine _root_.UnitaryShimuraModels.Hf.tors_zero Y₂ M hM hu _ hMx fun k _ _ w => ?_
  obtain ⟨t', ht⟩ := factor_through_quotient_of_sq_zero I hI (w ≫ spm (algebraMap T A))
  rw [← Hom.app_res]
  refine pt_step' hX h₁ h₂ e₁ e₂ _ t' ht _ ?_
  rw [Hom.app_res, hx, map_zero]
end

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  [IsNoetherianRing T] {I : Ideal T} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O T g} {X' Y' : AbS (T ⧸ I) g} {g₀ : X'.A ⟶ X.X.A}
  {g₁ : Y'.A ⟶ Y₁.X.A} {g₂ : Y'.A ⟶ Y₂.X.A} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f' : Hom X' Y'}

theorem dividesAt_of_congr_mod_ideal (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents₂ O W) (w : W) (hI : I * I = ⊥) (hX : IsBC (Ideal.Quotient.mk I) X.X X' g₀)
    (h₁ : IsBC (Ideal.Quotient.mk I) Y₁.X Y' g₁) (h₂ : IsBC (Ideal.Quotient.mk I) Y₂.X Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : T))
    (q₁ : IsLinearWithQuasiInverse f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (ψ : Hom Y₁.X X.X) (hψ : Hom.comp ψ f₁ = M • Hom.id X.X) : L.DividesAtPlace₂ w f₁ f₂ := by
  refine ((dv O W L g T).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ l₂).1.2 fun A _ _ x hx => ⟨?_, hx.2⟩
  refine tors_mod hI hX h₁ h₂ e₁ e₂ hM hu x hx.1 ?_
  have h : M • x = 0 := by
    rw [← Hom.app_nsmul_id, ← hψ, Hom.comp_app, hx.1, map_zero]
  rw [← map_nsmul, h, map_zero]

theorem eqv_mod (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents₂ O W) (w : W) (hI : I * I = ⊥) (hX : IsBC (Ideal.Quotient.mk I) X.X X' g₀)
    (h₁ : IsBC (Ideal.Quotient.mk I) Y₁.X Y' g₁) (h₂ : IsBC (Ideal.Quotient.mk I) Y₂.X Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : T))
    (q₁ : IsLinearWithQuasiInverse f₁) (q₂ : IsLinearWithQuasiInverse f₂) (ψ₁ : Hom Y₁.X X.X) (hψ₁ : Hom.comp ψ₁ f₁ = M • Hom.id X.X)
    (ψ₂ : Hom Y₂.X X.X) (hψ₂ : Hom.comp ψ₂ f₂ = M • Hom.id X.X) : L.Eqv w f₁ f₂ :=
  ⟨dividesAt_of_congr_mod_ideal dv L w hI hX h₁ h₂ e₁ e₂ hM hu q₁ q₂.1 ψ₁ hψ₁, dividesAt_of_congr_mod_ideal dv L w hI hX h₂ h₁ e₂ e₁ hM hu q₂ q₁.1 ψ₂ hψ₂⟩
end
end MiddleDegreeVanishing.HeckeCorrespondence.SpecializationFactorization
