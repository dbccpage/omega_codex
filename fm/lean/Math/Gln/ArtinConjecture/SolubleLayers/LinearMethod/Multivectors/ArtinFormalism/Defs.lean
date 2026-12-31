import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.RatioDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Fam
open Blk (Conj ofChar Weil)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A Λ I : Type} [CommRing Λ] [IsLocalRing Λ]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  {B : Base p} {W : Basic} {L L₁ : LimitField p} (a : 𝔾 p)

def Link (v : B.PrimesAboveP L) (w : B.PrimesAboveP L₁) (s : Weil p) : Prop := ∃ l ∈ L.toSubgroup, w.emb = B.dec₀ (Blk.gal s) * v.emb * l * a

def Above (η : Blocks N A fun v : B.PrimesAboveP L => v.K) (η₁ : Blocks N A fun w : B.PrimesAboveP L₁ => w.K) : Prop :=
  ∀ v w s, Link a v w s → ∀ i, ∃ i', Conj s (ofChar (η v i')) (ofChar (η₁ w i))

def IsSum (δ : I → Blocks N A fun v : B.PrimesAboveP L => v.K) {δ₁ : Blocks N A fun w : B.PrimesAboveP L₁ => w.K}
    (f : (AllPos A fun v : B.PrimesAboveP L => v.K) → Position δ₁) : Prop :=
  ∀ b, (f · b) ∈ Submodule.span A {g | ∃ (v : B.PrimesAboveP L) (s : Weil p) (k : I) (i : Fin N) (j : Fin (half v.K))
    (h : Conj s (ofChar (δ k v i)) (ofChar (δ₁ b.1 b.2.1))), Link a v b.1 s ∧ g = fun x => h.pull (x v _ j)}

def HasPrim [B.Over L.toSubgroup] (V : Values B W) (X : Forms B W L Λ) (ν : Ch L) (S : Set (Place p)) : Prop :=
  ∃ (T : Set (Place p)) (_ : Fact (IsLevel L.toSubgroup T)), S ⊆ T ∧ ∀ t, (V.Θ X ν T t).Primitive

def whole {S : Set (Place p)} (ν : Ch L) (χ : Chars (Cl L.toSubgroup S) C) (g : L.toSubgroup) : C :=
  algebraMap ℂ_[p] C (ν g) * χ (toCl _ S g)

variable [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] [Fintype I] {Λ₁ : Type} [CommRing Λ₁] [IsLocalRing Λ₁] {V : Values B W} {𝔏 𝔏₁ : Locals p}
  {X : Forms B W L Λ} {X₁ : Forms B W L₁ Λ₁} {ν : I → Ch L} {ν₁ : Ch L₁} {ι : Λ →+* A} {ι₁ : Λ₁ →+* A} {S S₁ : Set (Place p)}
  {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks W.N A fun w : B.PrimesAboveP L₁ => w.K}

def Matches (Z : ∀ k, Multivector C V 𝔏 X (ν k) ι η) (Z₁ : Multivector C V 𝔏₁ X₁ ν₁ ι₁ η₁)
    (π : Cl L₁.toSubgroup S₁ →ₜ* Cl L.toSubgroup S) (ξ : I → Chars (Cl L.toSubgroup S) C) : Prop :=
  ∀ χ χ' : Chars (Cl L.toSubgroup S) C, (∀ v u, χ' (localToClassGroup B L S v u) = χ (localToClassGroup B L S v u)) →
    ∀ δ : I → _, (∀ k, δ k = blk (base W (ν k) η) (localToClassGroup B L S) (χ * ξ k)) → (∀ k v i, Blk.Off (δ k v i)) →
    ∀ δ₁, δ₁ = blk (base W ν₁ η₁) (localToClassGroup B L₁ S₁) (χ.comp π) → (∀ w i, Blk.Off (δ₁ w i)) → ∀ f, IsSum a δ f → ∀ x y,
      Z₁.z S₁ (χ.comp π) δ₁ (f x) * ∏ k, (Z k).z S (χ' * ξ k) (δ k) (y.at _) =
        (∏ k, (Z k).z S (χ * ξ k) (δ k) (x.at _)) * Z₁.z S₁ (χ'.comp π) δ₁ (f y)

end ArtinSoluble.L.Multivectors
