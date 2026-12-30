import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
namespace ArtinAllFields.Cx
open Ch
variable {p N f : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
  (δ δ' : Fin N → (Af K)ˣ →* Rˣ) (v : Pl K) (i j : Fin N)

structure IsReflect : Prop where
  here : ∀ l x, δ' l (part {v} x) = δ (Equiv.swap i j l) (part {v} x)
  away : ∀ l x, δ' l (part (S \ {v}) x) = δ l (part (S \ {v}) x)

def collision : Ideal R := .span (Set.range fun x => (δ i (part {v} x) : R) - δ j (part {v} x))

variable {δ δ'}
structure Side.IsBruhat (A : Set (Pos K)) (I : Ideal R) (a : Fin (f + 1) → R) (c : R)
    (M : Finset (Fin (f + 1)) → (X.ord S δ A R).Ch →ₗ[R] (X.ord S δ' A R).Ch) : Prop where
  mem : ∀ k, a k ∈ I
  span : ∀ x ∈ I, c * x ∈ Ideal.span (Set.range a)
  deg : ∀ J, Deg (-J.card) (M J)
  rel : ∀ J x, M J (d x) - (-1 : ℤ) ^ J.card • d (M J x) = ∑ k ∈ Jᶜ, ((-1) ^ (J.filter (· < k)).card * a k) • M (insert k J) x
  top : M .univ = 0
  res : ∀ (s : R → R) (F : (X.ord S δ' A R).Ch →+ (X.ord S δ A R).Ch), (∀ r, s r - r ∈ I) →
    (∀ h ∈ X.ps R S δ', s ∘ h ∈ X.ps R S δ ∧ ∀ t, F (Sys.of _ t h) = Sys.of _ t (s ∘ h)) →
      ∀ x, F (M ∅ x) - c • x ∈ I • (⊤ : Submodule R (X.ord S δ A R).Ch)
  hecke : ∀ J, ∀ w ∉ S, ∀ m, M J ∘ₗ hecke w m _ = hecke w m _ ∘ₗ M J
  zeta : ∀ J : Finset _, J.card = f → ∀ κ la, X.IsKernel κ → IsClassFn S la → ∃ H : (X.ord S δ A R).Ch →ₗ[R] (X.ord S δ' A R).Ch,
    Deg (-f + 1) H ∧ ∀ x, M J (X.zeta S κ la _ x) - X.zeta S κ la _ (M J x) = H (d x) + (-1 : ℤ) ^ f • d (H x)

end ArtinAllFields.Cx
