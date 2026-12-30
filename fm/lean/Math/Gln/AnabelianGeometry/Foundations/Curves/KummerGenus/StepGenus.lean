import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem isGenus_unramified_kummer_step {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] (hk : IsAlgClosed k) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (y : E) (f : Fˣ)
    (hy : y ^ l = algebraMap F E (f : F)) (htop : IntermediateField.adjoin F {y} = ⊤)
    (hf : f ∉ twPow F l) (D : HDiv k F) (hD : IsDivOf k F (f : F) D)
    (hdvd : ∀ V, (l : ℤ) ∣ D V) :
    IsFunField k E ∧ IsGenus k E ((l : ℤ) * (g - 1) + 1) := by
  classical
  obtain ⟨g0, hg0⟩ := exists_nat_isGenus (ka := k) hF
  have hgg : g = (g0 : ℤ) := grdOne2R5_genus_unique hg hg0
  subst hgg
  have hyp : twHyp k F g0 l := ⟨hk, hF, hg0, hl.one_lt.le, hlk⟩
  have hU : f ∈ twU k F ∅ l := ⟨D, hD, fun V _ => hdvd V⟩
  obtain ⟨hE, hgen, -⟩ := kummerCoverHurwitzFormula_holds k F ∅ g0 l hyp hl f hU hf D hD E y hy htop
  obtain ⟨gE, hgE⟩ := exists_nat_isGenus (ka := k) hE
  have h := hgen gE hgE
  simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h
  refine ⟨hE, ?_⟩
  have h2 : (2 : ℤ) * (gE : ℤ) = 2 * ((l : ℤ) * ((g0 : ℤ) - 1) + 1) := by linear_combination h
  have h3 : (gE : ℤ) = (l : ℤ) * ((g0 : ℤ) - 1) + 1 := mul_left_cancel₀ (by norm_num) h2
  rw [← h3]
  exact hgE

end G
end PadicSections
