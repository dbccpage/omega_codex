import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace HzMdG

open TruncatedWittModel

structure Geo (W : Type) [CommRing W] (p : W) (ι : Type) [Fintype ι] (q : ℕ) [NeZero q] where
  A : ℕ → Type
  [cr : ∀ κ, CommRing (A κ)]
  [alg : ∀ κ, Algebra (PowerQuotientRing W p κ) (A κ)]
  D : ∀ κ, PsiSemilinearData.Dat (A κ) q
  H : ∀ κ, ι → A κ
  red : ∀ κ, A (κ + 1) →+* A κ
  T : (ι → Fin q) → ∀ κ, Module.End (PowerQuotientRing W p κ) (A κ)
  Ps : ∀ κ, A (κ + 1) →+ A κ
  F : ∀ κ, ℕ → Submodule (PowerQuotientRing W p κ) (A κ)
  N : ℕ → ℕ

attribute [instance] Geo.cr Geo.alg

variable {W : Type} [CommRing W] {p : W} {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

def Geo.IsGeometricModel (G : Geo W p ι q) : Prop :=
  (∀ κ (c : PowerQuotientRing W p κ), (G.D κ).si (algebraMap _ (G.A κ) c) = algebraMap _ (G.A κ) c) ∧
  (∀ κ i, (G.D κ).si (G.H κ i) = G.H κ i ^ q) ∧
  (∀ κ, Function.Surjective (G.red κ)) ∧
  (∀ κ (a : G.A (κ + 1)), G.red κ a = 0 ↔
    ∃ b, a = algebraMap (PowerQuotientRing W p (κ + 1)) (G.A (κ + 1)) (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ)) * b) ∧
  (∀ κ (c : PowerQuotientRing W p (κ + 1)), G.red κ (algebraMap _ _ c) = algebraMap _ (G.A κ) (TruncatedWittModel.red W p κ c)) ∧
  (∀ κ a, G.red κ ((G.D (κ + 1)).si a) = (G.D κ).si (G.red κ a)) ∧
  (∀ κ, G.red κ (G.D (κ + 1)).y = (G.D κ).y) ∧
  (∀ κ i, G.red κ (G.H (κ + 1) i) = G.H κ i ^ q) ∧
  (∀ d κ a, G.T d κ a = PsiSemilinearData.psi (G.D κ) ((∏ i, G.H κ i ^ ((d i : ℕ))) * a)) ∧
  (∀ κ a, G.Ps κ a = G.red κ (PsiSemilinearData.psi (G.D (κ + 1)) a)) ∧
  (∀ κ m, G.F κ m ≤ G.F κ (m + 1)) ∧ (∀ κ (a : G.A κ), ∃ m, a ∈ G.F κ m) ∧
  (∀ κ m, Module.Free (PowerQuotientRing W p κ) (G.F κ m) ∧ Module.Finite (PowerQuotientRing W p κ) (G.F κ m) ∧
    ∃ C : Submodule (PowerQuotientRing W p κ) (G.A κ), IsCompl (G.F κ m) C) ∧
  (∀ κ m, (G.F (κ + 1) m).toAddSubgroup.map (G.red κ).toAddMonoidHom = (G.F κ m).toAddSubgroup) ∧
  (∀ κ m, ∀ a ∈ G.F (κ + 1) m, G.red κ a = 0 →
    ∃ b ∈ G.F (κ + 1) m, a = algebraMap (PowerQuotientRing W p (κ + 1)) (G.A (κ + 1)) (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ)) * b) ∧
  (∀ κ i, ∃ c, ∀ m, ∀ a ∈ G.F κ m, G.H κ i * a ∈ G.F κ (m + c)) ∧
  (∀ κ, ∃ C, ∀ m, ∀ a ∈ G.F κ m, PsiSemilinearData.psi (G.D κ) a ∈ G.F κ (m / q + C)) ∧
  (∀ κ d, ∀ a ∈ G.F κ (G.N κ), G.T d κ a ∈ G.F κ (G.N κ)) ∧
  (∀ κ d m, G.N κ ≤ m → ∀ a ∈ G.F κ (m + 1), G.T d κ a ∈ G.F κ m)

def Geo.toModel (G : Geo W p ι q) : Model W p (ι → Fin q) where
  A := G.A
  T := G.T
  L := fun κ => G.F κ (G.N κ)
  ps := G.Ps

def GeoAx : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (ι : Type) [Fintype ι] (q : ℕ) [NeZero q] (G : Geo W p ι q),
    2 ≤ q → (∀ κ, IsArtinianRing (PowerQuotientRing W p κ)) → G.IsGeometricModel → G.toModel.IsNonemptyWordModel

end HzMdG
end G
end PadicSections
