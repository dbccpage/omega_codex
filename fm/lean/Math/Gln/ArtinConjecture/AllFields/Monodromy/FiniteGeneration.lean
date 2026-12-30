import Gln.ArtinConjecture.AllFields.Monodromy.Basic
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
namespace ArtinAllFields
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

instance zpFinite_pi {ι : Type} [Finite ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsFiniteZpModule p (G i)] : IsFiniteZpModule p (∀ i, G i) := by
  choose J _ f hf using fun i => IsFiniteZpModule.exists_surjective (G := G i)
  refine .of_surjective (G := Multiplicative (Sigma J → ℤ_[p]))
    ⟨.mk' (fun a i => f i (.ofAdd fun j => a.toAdd ⟨i, j⟩)) fun a b => funext fun i => map_mul (f i) _ _,
      continuous_pi fun i => (f i).continuous.comp (continuous_pi fun j => continuous_apply _)⟩ fun g => ?_
  choose a ha using fun i => hf i (g i)
  exact ⟨.ofAdd fun s => (a s.1).toAdd s.2, funext ha⟩

instance Fld.Prime.zpFinite (v : F.Prime) : IsFiniteZpModule p v.H := LocalFinite.zpFinite F.K v.place _

instance (S : F.Lev) : IsFiniteZpModule p S.H := inferInstanceAs (IsFiniteZpModule p (∀ v : S.primes, v.1.H))

end ArtinAllFields
