import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.CentralMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.Kunneth
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)}

theorem isLKer (lev : IsLev p S') (nil : IsNilpotent (p : R)) {κ c₁ c₂} (h : KernelFaceDefs.IsCen p κ) (h₁ : (zetaSite n X S' χ).IsCocycle (dimX K n) c₁)
    (h₂ : (zetaSite n' X S' χ).IsCocycle (dimX K n') c₂) : IsLKer X S' χ (cenKer X κ (prodKer c₁ c₂)) := Lev.cen_ker nil h (Lev.prod_ker h₁ h₂)

variable (n n' X) in
theorem kunneth : ∃ f : LeviFamily n n' K, IsLFund X f ∧ ∀ (R W W₁ W₂ : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] (σ : Submodule R (LA n n' K → W)) (μ : W₁ →ₗ[R] W₂ →ₗ[R] W) π₁ π₂ S S' A, Ok R X S S' A → IsProd p S σ μ π₁ π₂ →
    ∀ F : (lev X (lcoef p S σ) A).Ch →ₗ[R] (X.sys (coef S (cong p K n) π₁) A).Ch ⊗[R] (X.sys (coef S (cong p K n') π₂) ∅).Ch, IsHom 0 F →
    (∀ r, ∀ f ∈ coef S (cong p K n) π₁, ∀ g ∈ coef S (cong p K n') π₂, F (Sys.of _ r (Sh.Face.box μ f g)) =
      ∑ k ∈ Finset.range r.length, Sys.of _ ((r.take (k + 1)).map Prod.fst) f ⊗ₜ Sys.of _ ((r.drop k).map Prod.snd) g) →
    ∀ (χ : Kˣ →* R) c₁ c₂ κ ω, (zetaSite n X S' χ).IsCocycle (dimX K n) c₁ → (zetaSite n' X S' χ).IsCocycle (dimX K n') c₂ → IsCentral X (lcoef p S σ) κ ω →
    ∀ (ι : Type) [Fintype ι] (la : (Af K)ˣ → R) (la₁ la₂ : ι → (Af K)ˣ → R), IsTwFn S' χ la → (∀ i, IsTwFn S' χ (la₁ i) ∧ IsTwFn S' χ (la₂ i)) →
    (∀ x y, (integ κ fun z => ω z * ((eps p .univ R (x / z.1 ^ n)⁻¹ : R) ^ n' * la (x / z.1 ^ n * (y / z.2 ^ n')))) = ∑ i, la₁ i x * la₂ i y) →
    Htpy R 0 (F ∘ leviZeta X S' _ _ f (cenKer X κ (prodKer c₁ c₂)) fun x y => (eps p .univ R x⁻¹ : R) ^ n' * la (x * y))
      (⇑(∑ i, TensorProduct.map (X.zeta S' c₁ (la₁ i) (X.sys (coef S (cong p K n) π₁) A)) (X.zeta S' c₂ (la₂ i) (X.sys (coef S (cong p K n') π₂) ∅))) ∘ F) := by
  obtain ⟨f, hf, eq⟩ := CrossFund.exists_fund (leviAct X) (α := X.latAct) (α' := X.latAct) (fun _ _ => rfl) (X.isFund n n) (X.isFund n' n')
  refine ⟨f, hf, fun R W W₁ W₂ _ _ _ _ _ _ _ _ σ μ π₁ π₂ S S' A ok pr F hom of χ c₁ c₂ κ ω h₁ h₂ hκ ι _ la la₁ la₂ tw hl e => ?_⟩
  have H := Lev.zeta_cen ok (Lev.isTw X ok.lev ok.nil tw n') hf (Lev.prod_ker h₁ h₂) hκ
  simp only [e] at H
  exact ((H.left hom).cast (add_zero 0)).trans (Lev.kunneth μ h₁ h₂ hl ok pr hf eq hom of)

end ArtinAllFields.EF.Op.Bd
