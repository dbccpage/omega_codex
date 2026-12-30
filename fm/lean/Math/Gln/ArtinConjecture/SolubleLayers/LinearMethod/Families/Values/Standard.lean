import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOneDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Period
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {B : Base p}

theorem Source.isStd (𝔰 : Source B) : (𝔰.values .one).IsStd where
  per t := (CharacterCase.period_of_isParam 𝔰.ι_eq ⟨⟨B.root, IntermediateField.mem_adjoin_simple_self _ _⟩, Subtype.ext (by simpa using B.root_sq)⟩ (𝔰.param t)).imp fun c h g m => by
    have := (𝔰.𝔭.isEis t).ne
    simp [values, Source.per, h g m, field]
  u := ⟨𝔰.𝔈, fun n => by rw [← 𝔰.ι_eq]; exact congrArg _ (𝔰.Q.ζ_eq n), fun K _ _ => ⟨𝔰.F K, by
    have k (𝒱 : Loc.Weight 1) (e : 𝒱 = .one) (a : Vec.Vectors (𝔰.F K) 𝒱) : ∃ b : Vec.Vectors (𝔰.F K) .one, ∀ t n (χ : Chars Kˣ ℂ_[p]), a.u t 1 n χ = b.u t 1 n χ := by
      subst e; exact ⟨a, fun _ _ _ => rfl⟩
    refine (k _ 𝔰.one (𝔰.vec .one K)).imp fun a h t n χ => congrArg₂ (· * ·) (h t n χ) ?_
    rw [one_mul, show Basic.one.N = 1 from rfl, pow_one]; rfl⟩⟩

end ArtinSoluble.L.Fam
