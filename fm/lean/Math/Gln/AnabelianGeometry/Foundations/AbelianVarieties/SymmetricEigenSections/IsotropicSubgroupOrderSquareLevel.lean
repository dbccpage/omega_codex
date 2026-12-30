import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.IsotropicSubgroupOrder

noncomputable section

namespace PadicSections.G.IsotropicSubgroupOrderSquareLevel

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.SimilarTranslates PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap PadicSections.G.EigenvectorScalar
  PadicSections.G.TranslationOfSum PadicSections.G.TorsionLifts PadicSections.G.JointEigenspace₂ PadicSections.G.HeisenbergData PadicSections.G.SectionProductClosure₂ PadicSections.G.IsotropicSubgroupOrder

theorem setup' (hS0c : S0c) (hS2 : S2) (hS3 : S3) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) {p : ℕ} {K k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : ℕ} (ha2 : 2 ≤ a) (hpa : ¬ p ∣ a) {P : T.M}
    (hP : T.IsFixedOverSubfield L P) (n : ℕ) (hn : n = a ^ 2) :
    ∃ lift : T.TorsionQuotient n → T.M,
      (∀ x, ∃ hx : lift x ∈ T.TorsionPreimageSubgroup n,
        (QuotientAddGroup.mk (⟨lift x, hx⟩ : T.TorsionPreimageSubgroup n) : T.TorsionQuotient n) = x) ∧
      (∀ x, T.IsFixedOverSubfield (k0 K k Ω) (lift x)) ∧
      ∀ (W' : AddSubgroup (T.TorsionQuotient n)),
        (∀ x ∈ W', ∀ y ∈ W', T.ee n (lift y) (lift x) = 1) → ∀ α : T.TorsionQuotient n → L,
        EgS L (Submodule.span L (T.Sec L n (n • P)))
          (fun x => trL L n (lift x)) W' α ≠ ⊥ →
        Module.finrank L (EgS L (Submodule.span L (T.Sec L n (n • P)))
            (fun x => trL L n (lift x)) W' α) * Nat.card W' = a ^ (2 * h) ∧
        ∀ U : Submodule L (T.M → Ω), U ≤ EgS L (Submodule.span L (T.Sec L n (n • P)))
            (fun x => trL L n (lift x)) W' α →
          (∀ b, (∀ x ∈ W', T.ee n (lift b) (lift x) = 1) →
            ∀ v ∈ U, T.Tr n (lift b) v ∈ U) →
          U = ⊥ ∨ U = EgS L (Submodule.span L (T.Sec L n (n • P)))
            (fun x => trL L n (lift x)) W' α := by
  subst hn
  exact setup hS0c hS2 hS3 hDv hCn hp hU hT hL ha2 hpa hP

theorem card_W' (hS0c : S0c) (hS2 : S2) (hS3 : S3) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) {p : ℕ} {K k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {l a : ℕ}
    (ha2 : 2 ≤ a) (hpa : ¬ p ∣ a) {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (n : ℕ)
    (hn : n = a ^ 2) (hSy : IsSymmetricEigenSection k T l n W β f) (hMi : IsStableMaximalIsotropic T n W) :
    Nat.card ((W.addSubgroupOf (T.TorsionPreimageSubgroup n)).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup n)))) = a ^ (2 * h) := by
  subst hn
  exact card_W hS0c hS2 hS3 hDv hCn hp hU hT ha2 hpa hSy hMi

end PadicSections.G.IsotropicSubgroupOrderSquareLevel

end
