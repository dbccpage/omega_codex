import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.ZeroSetStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.CriterionStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.BadLocusEquationsKey
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial PadicSections.B PadicSections.O

def OddCharBihomogeneousInput : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    p.Prime → p ≠ 2 → IsFunField k F → ExactFormBihomogeneousLocus k F p

theorem bihomogeneousCriterion_of_noGoodPairCriterion (hK : NoGoodPairCriterion) (hJ : OddCharBihomogeneousInput) : BihomogeneousCriterion := by
  classical
  intro p l n k F k' F' _ _ _ _ _ _ _ _ _ _ hp hp2 hl hl0 hn hpn hF hF' β mp hT X₁ Ga Gb ra rb fa fb
  have hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t := fun V => PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have hJ0 := hJ p k F hp hp2 hF
  have hkey := fun z : HDiv k F × HDiv k F × HDiv k F =>
    key_bad_locus_equations_iff p l n hp.pos hu hJ0 Ga Gb ra rb fa fb z.1 z.2.1 z.2.2
  choose Q hQb hQe using hkey
  let Adm : HDiv k F × HDiv k F × HDiv k F → Prop := fun z =>
    ∃ hZ : (Ga + z.1 - Gb - z.2.1, z.2.2) ∈ WGa k F n,
      IsReducedPair z.1 z.2.1 ∧ z.2.1 ≠ 0 ∧ mp ⟨_, hZ⟩ = mp X₁
  refine ⟨{q | ∃ z, Adm z ∧ q ∈ Q z}, ?_, ?_⟩
  · rintro q ⟨z, -, hq⟩
    exact hQb z q hq
  intro si si' Da Db ha hb hane hDa h0a h1a hbne hDb h0b h1b
  have hmem : ((Da + Ga) - Ga - ((Db + Gb) - Gb), (0 : HDiv k F)) ∈ WGa k F n := by
    have h := (WGa k F n).sub_mem ha hb
    simpa using h
  have hK1 := hK p l n k F k' F' hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb (Da + Ga) (Db + Gb) X₁
    (LinearSystemMember fa si) (LinearSystemMember fb si') hane hbne (by simpa using hDa) (by simpa using hDb) h0a h0b
    h1a h1b hmem ∅
  have heq : mp (X₁ + ⟨_, hmem⟩) = mp X₁ + mp ⟨_, ha⟩ - mp ⟨_, hb⟩ := by
    rw [← map_add, ← map_sub]
    congr 1
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub]
    ext <;> simp [add_sub_assoc]
  beta_reduce at hK1
  rw [← heq, hK1]
  constructor
  · intro hC q ⟨z, hz, hq⟩
    obtain ⟨hZ, hRP, hZb, hmp⟩ := hz
    have h := (hQe z si si' Da Db hane hDa h0a hbne hDb h0b).2
    exact h (fun hoff => hC z.1 z.2.1 z.2.2 hZ hRP hZb hoff hmp) q hq
  · intro hT Za Zb DZ hZ hRP hZb hoff hmp
    have h := (hQe (Za, Zb, DZ) si si' Da Db hane hDa h0a hbne hDb h0b).1
      (fun q hq => hT q ⟨(Za, Zb, DZ), ⟨hZ, hRP, hZb, hmp⟩, hq⟩)
    exact h hoff

end G
end PadicSections

end
