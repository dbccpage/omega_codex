import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.DirectSystemDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing

def Lim.torMap {A : Type} [CommRing A] {E E' : ModuleCat.{0} A} (u : E ⟶ E') (I : Ideal A) (i : ℕ) : Tr.tor E I i ⟶ Tr.tor E' I i :=
  ((Tor _ i).map u).app _

variable {p n r : ℕ} [Fact p.Prime] {S κ W R Γ Λ : Type} [Field κ] [CommRing W] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Λ]

namespace Lim

def conjs (σ : MulAut Λ) (K : ℕ) (f : List (MonoidAlgebra R Λ)) : List (MonoidAlgebra R Λ) :=
  f.flatMap fun y => (List.range K).map fun i => MonoidAlgebra.mapDomainRingHom _ (σ ^ i).toMonoidHom y

abbrev ev (ν : Λ →* Γ) : MonoidAlgebra W Λ →ₐ[W] Iwasawa W Γ := MonoidAlgebra.lift _ _ _ ((of W).comp ν)

variable (p) in
def IsSmooth (j b M D : ℕ) (Λ₀ : Set Γ) (δ : Fin r → Γ) (I : Ideal (Iwasawa W Γ)) : Prop :=
  ∃ (s : ℕ) (u : Fin s → Γ) (ι : Type) (_ : Fintype ι) (τ : ι → Γ) (y : List (Iwasawa W Γ)) (Θ : Type) (_ : CommGroup Θ) (_ : Finite Θ)
    (q : Iwasawa W Γ →ₐ[W] MonoidAlgebra W Θ) (θ : Fin r ⊕ ι → Θ) (o : Fin r ⊕ ι → ℕ),
    IsFreeFamily p u ∧ augIdeal W Λ₀ = augIdeal W (Set.range u ∪ Set.range τ) ∧ y.length + r = D ∧
    RingTheory.Sequence.IsRegular (Iwasawa W Γ ⧸ I) ((p : Iwasawa W Γ) ^ j :: List.ofFn (fun i => of W (u i) - 1) ++ y) ∧
    Function.Surjective q ∧ RingHom.ker q = I ⊔ augIdeal W (Set.range u) ⊔ Ideal.ofList y ∧ (∀ i, M ≤ o (.inl i)) ∧
    (∀ i, Sum.elim δ τ i ^ p ^ o i = 1 ∧ q (of W (Sum.elim δ τ i)) = .single (θ i) 1) ∧
    (∀ a : Fin r ⊕ ι → ℤ, ∏ i, θ i ^ a i = 1 → ∀ i, (p : ℤ) ^ o i ∣ a i) ∧ (Subgroup.closure (Set.range θ)).index ≤ b

end Lim
end ArtinAllFields.GammaSpaceModel
