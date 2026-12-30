import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.TwistedMaps
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.Naturality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta

variable {p n M q r : ℕ} [Fact p.Prime] [NeZero q] {K : Type} [Field K] [NumberField K] (X : Side p K) {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {B : Blk n M K}

omit [Fact p.Prime] [NeZero q] in
theorem subset_of_neat_of_isChar (𝔫 : NeatLevel p B) {S : Set (Pl K)} {N : ℕ} {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) : B.V ⊆ S :=
  𝔫.wild.trans hδ.lev.wild

theorem phi_all [NeZero n] [IsSt p R] {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} {χ : (Af K)ˣ →* Rˣ}
    {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} {𝔟 : Ideal R}
    (hδ : IsChar p S δ) (le : B.V ⊆ S) (ba : IsBasis S u 0 τ ψ) (cl : IsClassFn S χ) (ord : ∃ e, δ (.last n) ^ p ^ e = 1 ∧ χ ^ p ^ e = 1)
    (root : δ (.last n) (part S (princ (u 0))) = 1) (hp : (p : R) ∈ 𝔟) (hb : ∀ a, (δ (.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) :
    ∃ k : Finset (Fin r) → (X.one S (δ (.last n) * χ⁻¹)).Ch →ₗ[R] R,
      IsKosFam k (fun a => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) ∧
      (∀ cap : Fin r → Module.End (R ⧸ 𝔟) (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch, (∀ a, RankOneChains.IsCap X S 1 (τ a.succ) 1 (cap a)) →
        ∀ J, ∃ (c : ℤˣ) (h : (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch →ₗ[R ⧸ 𝔟] R ⧸ 𝔟), ∀ x,
          Ideal.Quotient.mk 𝔟 (k J x) = c • mass (R ⧸ 𝔟) X S (((J.sort (· ≤ ·)).map cap).prod (RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1 x)) +
            h (d (RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1 x))) ∧
      (∀ V, IsKos (deg K * n : ℕ) (fun a : Fin r => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) (phi X S B δ hδ le χ _ k V)) ∧
      (∀ V V' (f : V ⟶ V') J i j y, phi X S B δ hδ le χ _ k V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) =
        (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (phi X S B δ hδ le χ _ k V J i j y)) := by
  obtain ⟨k, hk, k3⟩ := exists_k (X := X) hδ.lev hδ.nil (hδ.smooth _) ba cl ord root hp hb
  have e : δ (.last n) * χ⁻¹ * χ = δ (.last n) := inv_mul_cancel_right _ _
  exact ⟨k, hk, k3, fun V => phi_isKos hδ le cl e hk V, phi_nat X S B δ hδ le χ _ k cl e hk⟩
end ArtinAllFieldsProofs.StageKoszulMapReduction
