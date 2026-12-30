import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.ClassicalPointLoci
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.HeckeRoots
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.BalancedPoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalBalanced.PadicComplexIsomorphism
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio

theorem richPoorBalW₂ {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Num F) (S n k) : ArtinAllFieldsProofs.ClassicalPointWeights.RichPoorBalancedWeight 𝔫 S n k := by
  rintro O _ _ _ _ _ _ e dp sm η wt r a b hb ⟨w, c, bal, h⟩
  obtain ⟨-, j, inj⟩ := exists_emb p O
  have : Countable (Pl 𝔫.fld) := ArtinAllFieldsProofs.ClassicalPointWeights.FrobeniusValueWeight.countable_places_intermediateField _
  obtain ⟨ι, eq⟩ := ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B.exists_iota j.toRingHom (a.comp b) inj (a.injective.comp hb) _
    (Set.countable_range fun x : Pl 𝔫.fld × ℕ => (e.hecke (RatioDeterminant.pr 𝔫 x.1)).coeff x.2)
  have off := (Function.LeftInverse.injective (f := RatioDeterminant.pr 𝔫) (g := (𝔫.pl · 0)) (RatioDeterminant.pl_pr_eq_self 𝔫 · 0)).tendsto_cofinite.eventually S.primes.eventually_cofinite_notMem
  refine poor_of_rich_of_isBalancedThrough 𝔫 ι inj dp sm η wt r ⟨w, balW_eigv_of_roots (K := 𝔫.fld) bal ((off.and h).mono fun v h => ?_)⟩
  rw [show (e.hecke (RatioDeterminant.pr 𝔫 v)).map (toC ι j) = (e.hecke (RatioDeterminant.pr 𝔫 v)).map (a.comp b) by ext i; rw [coeff_map, coeff_map]; exact eq _ ⟨(v, i), rfl⟩]
  exact h.2 _ ⟨_, rfl⟩ h.1 (RatioDeterminant.pl_pr_eq_self 𝔫 v 0)

end ArtinAllFields.EF.Sh.PatchedCuspForms
