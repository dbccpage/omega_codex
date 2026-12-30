import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem IsBase.isSeedAt (h : IsBase A 𝔶) (b : ℕ) : ∀ᶠ S in high A, ∀ᶠ T in Filter.principal {T | S ≤ T ∧ T.Large ∧ ∃ T' : A.Level, T'.1 = T}, ∀ k η,
    Sh.IsSeedAt T ⟨(uS O D.K n).t, (uS O D.K n).x, k, η⟩ (Cond.locus (.diag { blk D b with zero := .univ, modp := True }) 𝔶 S) := 
  ((Sh.RegularPoints.isSeedAt h b).filter_mono high_le).mono fun _ H T ⟨l, large, T', e⟩ => H T l large (e ▸ T'.2)

end ArtinAllFields.EF.RankInduction₂
