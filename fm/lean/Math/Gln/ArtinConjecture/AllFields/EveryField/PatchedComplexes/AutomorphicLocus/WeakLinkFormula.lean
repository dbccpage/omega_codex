import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Stalk
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open RankInduction₂
variable {p : ℕ} [Fact p.Prime] {W₀ W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W]
  [Module.Finite W₀ W] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev} {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Num D.K} {𝔶 : Ideal (𝒰 (OO W) D.K n)}

theorem exists_formula (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (large : S.Large) {𝒪 : OrdTh D.E W₀} {z : _ → 𝔣.Ops 𝔫} (hz : ∀ a, IsKatz 𝔣 𝒪 a (z a))
    (letter : ∀ a, 𝔣.IsLetter (z a)) : ∃ φ, IsFormula 𝔣 z (toRep (OO W) D.K n ∘ φ) 𝔶 := by
  have dp : S.IsDeep := by let L : A.Level := ⟨S, hS⟩; exact L.isDeep
  obtain ⟨ν⟩ := NumberedRoots.nonempty_selfNumbering 𝔣 dp
  obtain ⟨_, _⟩ : ∃ _ : Algebra W₀ ν.Λ, IsScalarTower W₀ W ν.Λ := letI := ((algebraMap W ν.Λ).comp (algebraMap W₀ W)).toAlgebra; ⟨this, .of_algebraMap_eq' rfl⟩
  obtain ⟨_, δ, un, hδ⟩ := ν.exists_under dp W₀
  choose φ ser using fun a => exists_isSer hδ (mass n 𝒪 large a)
  have ap {𝔷} (le : 𝔷 ≤ 𝔶) : Apart S 𝔷 := fun v _ _ ne m => y.sep ((hS.mem _ (S.mem_primes.1 v.1.2)).resolve_left v.2) ne (le m)
  obtain ⟨u, nu, sp⟩ := Purity₃.ClearPoints.spans_exact y.prime y.spans
  exact ⟨φ, fun _ le => nonempty_stalk dp large un hδ hz ser (ap le), fun _ le c => theta_seed dp large un hδ hz ser (ap le) c
    ⟨u, mt (@le u) nu, fun m => Submodule.span_mono (by rintro _ ⟨g, rfl⟩; exact ⟨g.1, rfl⟩) (sp m)⟩⟩

end ArtinAllFields.EF.Sh.AutomorphicLocus
