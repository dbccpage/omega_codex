import Gln.GaussianModel.FiniteCovers.Entropy.Defs
import Gln.GaussianModel.FiniteCovers.Entropy.ModelConstruction.Limit
import Gln.GaussianModel.FiniteCovers.Entropy.ModelConstruction.Extensions
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives

variable {L L' : Lin} [World L] [World L']

theorem exists_gauss [Integers.Large L] [HasReadings L] (φ : Ext L L') {C : Constants L'}
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → C (φ X)) {S : Set Site} (c : S.Countable) :
    ∃ G : Gauss C, Disjoint G.sites S := by
  obtain ⟨u, inj, new⟩ := Site.exists_new (Reg × ℕ) c
  obtain ⟨G, e⟩ := exists_gauss_allConstants₂ (L := L) ⟨u, inj⟩
  exact ⟨G.map φ h, Set.disjoint_left.2 (Set.forall_mem_range.2 (show ∀ a, G.site a ∉ S from e ▸ new))⟩

end FiniteCoverTheory.Entropy
