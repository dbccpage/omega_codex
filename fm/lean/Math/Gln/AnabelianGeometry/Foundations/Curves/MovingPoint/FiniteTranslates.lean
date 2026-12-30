import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.FiniteTranslates02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem SaVGlueFin : MovingPointFinitenessOfLemmas := by
  intro _hB hE _hU _hA _hP _hNP hD hN k F _ _ _ p l n hs K₁ _ _ hK N m y₀ y z W₁ ph c bad hO hR
    c₀ hc₀ Ph'
  obtain ⟨Q, hQf, hQ⟩ := hD k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hO hR c₀ hc₀ Ph'
  have hp2 := hs.2.2.2.1.two_le
  have hq : (((p - 1 : ℕ) : ℤ)) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine (hN k F p l n hs K₁ hK y ((fun x : Pic k K₁ => (-(n : ℤ)) • x) '' Q) (hQf.image _)
    ((p - 1 : ℕ) : ℤ) hq).subset ?_
  rintro x ⟨de, h, hx, hcond⟩
  have hde : de.deg = 0 := AddMonoidHom.mem_ker.1 h
  let Dz : Fin N → HDiv k K₁ := fun j => Classical.choose (hE k F p l n hs K₁ hK (z j) de)
  have hDz : ∀ j, IsDivisorPullback (z j) de (Dz j) := fun j =>
    Classical.choose_spec (hE k F p l n hs K₁ hK (z j) de)
  obtain ⟨Dy, hDy⟩ := hE k F p l n hs K₁ hK y de
  refine ⟨de, h, hx, Dy, hDy, _, hQ de hde hcond Dz hDz, ?_⟩
  have hr := hR de hde Dz Dy hDz hDy
  change (-(n : ℤ)) • (QuotientAddGroup.mk (((p - 1 : ℕ) : ℤ) • ∑ j, Dz j) : Pic k K₁) =
    QuotientAddGroup.mk (((p - 1 : ℕ) : ℤ) • Dy)
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
  convert zsmul_mem hr (((p - 1 : ℕ) : ℤ)) using 1
  simp only [smul_add, smul_smul]
  rw [neg_mul, neg_smul, neg_neg, mul_comm]

end G
end PadicSections

end
