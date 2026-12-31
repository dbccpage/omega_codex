import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Node.Degree
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.TrivialisationLift
namespace ArtinAllFields.EisensteinContinuation₃
open Matrix IsLocalRing
variable {Λ D U : Type} [CommRing Λ] [CommRing D]

namespace Eis
variable {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D} {γ γ' : U → D}

theorem IsLaw.trichotomy_node (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (pos : S.Positive 𝔶 ψ γ')
    (node : 𝔶 ∈ S.sing.minimalPrimes) :
    S.Iso 𝔶 ψ γ γ' ∨ S.Iso 𝔶 ψ γ 1 ∨ S.Iso 𝔶 ψ (γ * γ') 1 :=
  Node.trichotomy site law pos node

theorem iso_of_node (site : S.Site 𝔶 ψ) (nodal : S.Nodal 𝔶) (law : S.IsLaw 𝔶 ψ γ)
    (law' : S.IsLaw 𝔶 ψ γ') (i j : ℕ)
    (h : ∀ 𝔫 ≤ 𝔶, 𝔫 ∈ S.sing.minimalPrimes → S.Iso 𝔫 ψ (γ * γ' ^ i) (γ' ^ j)) :
    S.Iso 𝔶 ψ (γ * γ' ^ i) (γ' ^ j) :=
  TrivialisationTwist.iso_of_local site nodal
    (fun _ le g _ ha d => TrivialisationTwist.not_dvd_of_modP site law'.toModP le g ha (site.prime.dvd_of_dvd_pow (n := j) d))
    ((TrivialisationTwist.isoToPrecision_one_of_modP site nodal law.toModP).monomial site (TrivialisationTwist.isoToPrecision_one_of_modP site nodal law'.toModP) i j)
    fun 𝔫 le c => c.elim (fun g => TrivialisationTwist.iso_iff.2 fun _ =>
      (TrivialisationTwist.isoToPrecision_of_isLaw site law le g).monomial site (TrivialisationTwist.isoToPrecision_of_isLaw site law' le g) i j) (h 𝔫 le)

theorem IsLaw.trichotomy (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (pos : S.Positive 𝔶 ψ γ') :
    S.Iso 𝔶 ψ γ γ' ∨ S.Iso 𝔶 ψ γ 1 ∨ S.Iso 𝔶 ψ (γ * γ') 1 := by
  by_cases good : S.Good 𝔶
  · exact .inl (good.iso site law (pos.isLaw site))
  obtain ⟨𝔫, le, min, -, mem, -⟩ := pos.nodal.exists_node good
  have := min.1.1
  have hJ : S.J ≤ 𝔫 := le_sup_left.trans min.1.2
  have key (i j : ℕ) (h : S.Iso 𝔫 ψ (γ * γ' ^ i) (γ' ^ j)) :=
    iso_of_node site pos.nodal law (pos.isLaw site) i j fun 𝔭 l m => by
      have l : 𝔫 ≤ 𝔭 := fun x hx =>
        let ⟨s, hs, e⟩ := mem x hx; (m.1.1.mem_or_mem (m.1.2 e)).resolve_left fun e => hs (l e)
      exact l.antisymm (m.2 min.1 l) ▸ h
  exact ((law.mono le).trichotomy_node (site.mono le hJ) (pos.mono le hJ) min).imp3
    (by simpa using key 0 1) (by simpa using key 0 0) (by simpa using key 1 0)

end Eis
end ArtinAllFields.EisensteinContinuation₃
