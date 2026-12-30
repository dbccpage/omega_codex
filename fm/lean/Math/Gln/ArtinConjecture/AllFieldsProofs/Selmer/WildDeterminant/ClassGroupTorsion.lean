import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantWildPart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem tors_cl {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (hS : S.L1) (hd : S.IsDeep) :
    ∀ c : S.LevelClassGroup, IsOfFinOrder c → c ∈ Subgroup.closure {x | ∃ (v : WildPrime D.K) (h : v.1.H), IsOfFinOrder h ∧ x = S.art (S.incl v.1 h)} := by
  intro c o
  refine MC.FlagPathCongruence.torsion_le (U := Subgroup.closure {x | ∃ (v : WildPrime D.K) (h : v.1.H), IsOfFinOrder h ∧ x = S.art (S.incl v.1 h)}) D.f1 hS hd (fun v w g t => ?_) o
  refine Subgroup.subset_closure ⟨⟨v, w⟩, cl v.D Set.univ (g : 𝔾 p), t.2, ?_⟩
  rw [← S.loc_place, S.artin_loc (S.mem_primes.1 (Wild.mem w S)) g t.1]

end ArtinAllFieldsProofs.DeterminantWildPart
