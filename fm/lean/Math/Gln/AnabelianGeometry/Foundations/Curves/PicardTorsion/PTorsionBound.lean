import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AbelianGroupCounts
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.Statements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem card_picZero_pTorsion_le_pow_genus (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (p : ℕ) [CharP k p] (hp : p.Prime) (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) (g : ℕ)
    (hg : IsGenus k F g) : Finite (Pic0Tors k F p) ∧ Nat.card (Pic0Tors k F p) ≤ p ^ g := by
  have hDH := (PadicSections.Z.cartier_properties.{0} p).2.2.2.1
  have hDI := (PadicSections.Z.cartier_properties.{0} p).2.2.2.2.1
  obtain ⟨hfd, hdim⟩ := PadicSections.V.holomorphicForms_dim_finiteClosure k F hk hF g hg
  rw [← hdim]
  apply card_torsion_le_pow_of_independent_le (Pic0Tors k F p) p _ hp (fun x => Iff.rfl)
  intro s x hx hind
  choose D hD using fun i => QuotientAddGroup.mk_surjective (x i)
  have hqD : ∀ i, ∃ f : F, f ≠ 0 ∧ IsDivOf k F f (p • ((D i : DegreeZeroDivisors k F) : HDiv k F)) := by
    intro i
    have h0 := hx i
    rw [← hD i, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at h0
    exact h0
  choose f hf0 hfD using hqD
  have hli := hDI k F hp hF s f (fun i => (D i : HDiv k F)) (fun i => ⟨hf0 i, hfD i⟩) ?_
  · have hmem : ∀ i, dlog (k := k) (f i) ∈ BoundedPoleForms k F 0 := fun i =>
      hDH k F hp hF (f i) (D i) (hf0 i) (hfD i)
    let v : Fin s → BoundedPoleForms k F 0 := fun i => ⟨dlog (k := k) (f i), hmem i⟩
    have hv : LinearIndependent k v := LinearIndependent.of_comp (BoundedPoleForms k F 0).subtype hli
    simpa using hv.fintype_card_le_finrank
  · intro n hn
    apply hind n
    have h1 : (∑ i, n i • D i : DegreeZeroDivisors k F) ∈ (Prin k F).addSubgroupOf (DegreeZeroDivisors k F) := by
      rw [AddSubgroup.mem_addSubgroupOf]
      simpa using hn
    rw [← QuotientAddGroup.eq_zero_iff] at h1
    simpa [hD] using h1

end G
end PadicSections
