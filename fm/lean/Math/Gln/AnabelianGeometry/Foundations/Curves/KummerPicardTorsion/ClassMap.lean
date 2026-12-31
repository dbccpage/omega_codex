import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.PrincipalDifference

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B HE

variable {K : Type} [Field K] {L : Subfield (Cl K)} {k : Type} [Field k] [Algebra k L]

def KummerDivisorClass (k : Type) [Field k] [Algebra k L] (n : ℕ) (χ : GK K → Cl K) : PicardZero k L := by
  classical
  exact if h : ∃ (f : L) (α : Cl K) (D : HDiv k L), IsCharKummerDatum k n χ f α D ∧ D ∈ DegreeZeroDivisors k L then
    QuotientAddGroup.mk (⟨Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2⟩ : DegreeZeroDivisors k L)
  else 0

theorem pic0_mk_eq_mk_iff_sub_mem_prin {D D' : HDiv k L} (hD : D ∈ DegreeZeroDivisors k L) (hD' : D' ∈ DegreeZeroDivisors k L) :
    (QuotientAddGroup.mk (⟨D, hD⟩ : DegreeZeroDivisors k L) : PicardZero k L) = QuotientAddGroup.mk ⟨D', hD'⟩ ↔
      D' - D ∈ Prin k L := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
  rw [neg_add_eq_sub]

theorem kummerDivisorClass_spec {n : ℕ} (hn : 1 ≤ n)
    (hdiv : ∀ f : L, f ≠ 0 → ∃ D : HDiv k L, IsDivOf k L f D)
    (huniq : ∀ (f : L) (D D' : HDiv k L), f ≠ 0 → IsDivOf k L f D → IsDivOf k L f D' → D = D')
    (hfix : ∀ β : Cl K, (∀ g ∈ GeometricGroupOfSubfield L, g β = β) → β ^ n ∈ L → β ∈ L)
    {χ : GK K → Cl K} {f : L} {α : Cl K} {D : HDiv k L} (h : IsCharKummerDatum k n χ f α D)
    (hD : D ∈ DegreeZeroDivisors k L) : KummerDivisorClass k n χ = QuotientAddGroup.mk (⟨D, hD⟩ : DegreeZeroDivisors k L) := by
  classical
  have hex : ∃ (f : L) (α : Cl K) (D : HDiv k L), IsCharKummerDatum k n χ f α D ∧ D ∈ DegreeZeroDivisors k L :=
    ⟨f, α, D, h, hD⟩
  unfold KummerDivisorClass
  rw [dif_pos hex, pic0_mk_eq_mk_iff_sub_mem_prin]
  exact isCharKummerDatum_wd hn hdiv huniq hfix
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).1 h
    (fun _ _ => rfl)

theorem isCharKummerDatum_div0 {n : ℕ} (hn : 1 ≤ n)
    (hdiv0 : ∀ f : L, f ≠ 0 → ∃ D : HDiv k L, IsDivOf k L f D ∧ D ∈ DegreeZeroDivisors k L)
    (huniq : ∀ (f : L) (D D' : HDiv k L), f ≠ 0 → IsDivOf k L f D → IsDivOf k L f D' → D = D')
    {χ : GK K → Cl K} {f : L} {α : Cl K} {D : HDiv k L} (h : IsCharKummerDatum k n χ f α D) :
    D ∈ DegreeZeroDivisors k L := by
  obtain ⟨D0, h0, h0d⟩ := hdiv0 f h.1
  have e := huniq f _ _ h.1 h.2.2.2 h0
  have hd : degHom k L (n • D) = 0 := by rw [e]; exact h0d
  rw [map_nsmul, smul_eq_zero] at hd
  rcases hd with hd | hd
  · omega
  · exact hd

end G
end PadicSections

end
