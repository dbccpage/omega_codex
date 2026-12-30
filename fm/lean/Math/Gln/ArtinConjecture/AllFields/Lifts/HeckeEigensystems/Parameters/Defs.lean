import Gln.ArtinConjecture.AllFields.Lifts.TamePrimeDefs
import Gln.ArtinConjecture.AllFields.Assembly.AnnihilationWithParameters
namespace ArtinAllFields.GaloisLifts.FlatEigensystems.EigensystemParameters
open CategoryTheory ArtinSoluble ArtinSoluble.CA IsLocalRing CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O Γ B K : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [Field K] (Pa : Patched E O) (δ : S.Tor N →ₜ* Γ) (o : ArtinAllFields.Pt O Γ B)

def Seen [IsLocalRing B] (k : B →+* K) (θ : {w : F.Prime // w.place ∉ S ∧ w.place.IsFixed} × ℕ → K) : Prop :=
  ∀ {D Z A Γ₁ : Type} [CommRing D] [IsCNL D] [CommRing Z] [CommGroup Γ₁] [TopologicalSpace Γ₁] [IsFiniteZpModule p Γ₁] (g : B →+* D) (i : D →+* K),
    IsLocalHom g → i.comp g = k → ∀ (δ₁ : S.Tor N →ₜ* Γ₁) (ψ : Γ₁ →ₜ* Γ), δ = ψ.comp δ₁ → InChart δ₁ ((o.map (residue B)).pull ψ) →
    ∀ (x : ArtinAllFields.Pt O Γ₁ Z) (φ : Z →+* D), x.map φ = (o.map g).pull ψ →
    ∀ (t : Top.Terms S A) (c : A → Z), (∀ a ∈ t, ∀ w ∈ a.2, w.1.1.place.IsFixed) → Top.KilledAt Pa δ₁ x t c (Top.topDeg S N) →
      ∀ θ' : F.Prime → ℕ → K, (∀ a, θ' a.1.1 a.2 = θ a) → t.eval (fun a => i (φ (c a))) θ' = 0

end ArtinAllFields.GaloisLifts.FlatEigensystems.EigensystemParameters
