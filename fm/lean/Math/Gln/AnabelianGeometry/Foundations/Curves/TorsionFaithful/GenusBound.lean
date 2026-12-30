import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.PullbackImage
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.TorsionCounting
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Lemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem genusLeFixedFieldGenus_holds : GenusLeFixedFieldGenus := by
  intro k F _ _ _ _ g g₀ l r hk hff hg hl hlk hr s hs hpic hsr hff0 hg0
  obtain ⟨⟨g1, hg1⟩, hU, hD, -, -, hD1, -⟩ := V.CBaseT_base k F hff
  obtain ⟨⟨g01, hg01⟩, hU', hD', -, -, hD1', -⟩ := V.CBaseT_base k (autFixedField₂ s hs) hff0
  have eg : g = g1 := isGenus_unique₉ hg hg1
  have eg0 : g₀ = g01 := isGenus_unique₉ hg0 hg01
  have hDP := K.deg_principal_eq_zero k F hff
  have hσh := aut_pow_eq_one_of_pow_apply_eq s r hsr
  have hfix := mem_range_autFixedField_iff s hs
  have hint := PadicSections.H.YFixQuotA.integral s.σ r hr.pos hσh hfix
  have hl2 := hl.two_le
  have hdiv : ∀ (m : ℕ) (x : PicardZero k (autFixedField₂ s hs)), ∃ y : PicardZero k (autFixedField₂ s hs), (l ^ m) • y = x :=
    fun m x => K.picZero_divisible_finiteField_closure k _ hk hff0 (l ^ m) (Nat.one_le_pow _ _ hl.pos)
      (by push_cast; exact pow_ne_zero _ hlk) x
  have key : ∀ c : ℕ, (l ^ c) ^ (2 * g1) ≤ (l ^ c) ^ (2 * g01) * l ^ (2 * g1) := by
    intro c
    have hN1 : 1 ≤ l ^ c := Nat.one_le_pow _ _ hl.pos
    have hNk : ((l ^ c : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hlk
    obtain ⟨hfA, hcA⟩ := K.picZero_torsion_card_finiteField_closure k F hk hff g1 hg1 (l ^ c) hN1 hNk
    obtain ⟨hfB, hcB⟩ := K.picZero_torsion_card_finiteField_closure k _ hk hff0 g01 hg01 (l ^ c) hN1 hNk
    obtain ⟨hfT, hcT⟩ := K.picZero_torsion_card_finiteField_closure k F hk hff g1 hg1 l hl.one_lt.le (by exact_mod_cast hlk)
    let T : AddSubgroup (Pic0Tors k F (l ^ c)) :=
      (Pic0Tors k F l).comap (Pic0Tors k F (l ^ c)).subtype
    have hle := card_le_card_mul_card_torsion (PullbackPicZeroTorsion hint hU' hD hDP l hl2 hdiv (l ^ c)) r
      (exists_pullbackPicZeroTorsion_eq_smul hint hU' hD hDP l hl2 hdiv hU hD' s r hσh hfix hD1 hD1' (l ^ c)
        (fun E hE hN => push_sub_mem_principal_of_torsion_trivial l s hpic c E hE hN)) T
      (fun x hx => by
        change l • (x : PicardZero k F) = 0
        have hx' : r • (x : PicardZero k F) = 0 := by
          have := congrArg Subtype.val hx
          simpa using this
        exact torsion_prime_smul_eq_zero_of_pow_smul_of_prime_smul l r c hl hr (x : PicardZero k F) x.2 hx')
    have hTc : Nat.card T ≤ Nat.card (Pic0Tors k F l) :=
      Nat.card_le_card_of_injective (fun t : T => (⟨(t.1 : PicardZero k F), t.2⟩ : Pic0Tors k F l)) (by
        intro a b hab
        simp only at hab
        exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab)))
    rw [hcA, hcB] at hle
    rw [hcT] at hTc
    exact hle.trans (Nat.mul_le_mul_left _ hTc)
  rw [eg, eg0]
  by_contra hlt
  have hlt' : g01 < g1 := by exact_mod_cast (not_le.1 hlt)
  have h1 := key (g1 + 1)
  rw [← pow_mul, ← pow_mul, ← pow_add] at h1
  have h2 := (Nat.pow_le_pow_iff_right hl.one_lt).1 h1
  nlinarith

end G
end PadicSections

end
