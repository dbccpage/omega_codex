import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Main
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.Wild
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.TorsionCount

noncomputable section

namespace PadicSections.G

open PadicSections.B

theorem genus_le_genus_fixedField_of_torsion_trivial (hPA : UltralimitFunctionField.PicAll) (k F : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (g g₀ : ℤ) (p l r : ℕ) (hp : p.Prime) (hcp : CharP k p) (hl : l.Prime)
    (hlp : l ≠ p) (hff : IsFunField k F) (hg : IsGenus k F g) (hr : r.Prime)
    (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) (htriv : GenRigPicTriv k F l s)
    (hsr : ∀ y : F, (e2PowK s r).σ y = y)
    (hff0 : IsFunField k (autFixedField₂ s hs)) (hg0 : IsGenus k (autFixedField₂ s hs) g₀) : g ≤ g₀ := by
  have hlk : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p l] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  obtain ⟨⟨g1, hg1⟩, hU, hD, -, -, hD1, -⟩ := V.CBaseT_base k F hff
  obtain ⟨⟨g01, hg01⟩, hU', hD', -, -, hD1', -⟩ := V.CBaseT_base k (autFixedField₂ s hs) hff0
  have eg : g = g1 := isGenus_unique₉ hg hg1
  have eg0 : g₀ = g01 := isGenus_unique₉ hg0 hg01
  have hDP := K.deg_principal_eq_zero k F hff
  have hσh := aut_pow_eq_one_of_pow_apply_eq s r hsr
  have hfix := mem_range_autFixedField_iff s hs
  have hint := PadicSections.H.YFixQuotA.integral s.σ r hr.pos hσh hfix
  have hl2 := hl.two_le
  obtain ⟨hPF, hcF⟩ := hPA k F p l g inferInstance hp hcp hl hlp hff hg
  obtain ⟨hP0, hc0⟩ := hPA k (autFixedField₂ s hs) p l g₀ inferInstance hp hcp hl hlp hff0 hg0
  rw [eg] at hcF
  rw [eg0] at hc0
  simp only [Int.toNat_natCast] at hcF hc0
  have hdivF : ∀ x : PicardZero k F, ∃ y : PicardZero k F, l • y = x := fun x => hPF.div l hl.one_lt.le x
  have hdiv0 : ∀ x : PicardZero k (autFixedField₂ s hs), ∃ y : PicardZero k (autFixedField₂ s hs), l • y = x :=
    fun x => hP0.div l hl.one_lt.le x
  have hdiv : ∀ (m : ℕ) (x : PicardZero k (autFixedField₂ s hs)), ∃ y : PicardZero k (autFixedField₂ s hs), (l ^ m) • y = x :=
    fun m x => hP0.div (l ^ m) (Nat.one_le_pow _ _ hl.pos) x
  have key : ∀ c : ℕ, (l ^ c) ^ (2 * g1) ≤ (l ^ c) ^ (2 * g01) * l ^ (2 * g1) := by
    intro c
    have hcA := genRigOneF3Cnt_pow l (2 * g1) hdivF hcF c
    have hcB := genRigOneF3Cnt_pow l (2 * g01) hdiv0 hc0 c
    have : Finite (Pic0Tors k F (l ^ c)) := hPF.fin (l ^ c) (Nat.one_le_pow _ _ hl.pos)
    have : Finite (Pic0Tors k F l) := hPF.fin l hl.one_lt.le
    have : Finite (Pic0Tors k (autFixedField₂ s hs) (l ^ c)) := hP0.fin (l ^ c) (Nat.one_le_pow _ _ hl.pos)
    let T : AddSubgroup (Pic0Tors k F (l ^ c)) :=
      (Pic0Tors k F l).comap (Pic0Tors k F (l ^ c)).subtype
    have hle := card_le_card_mul_card_torsion (PullbackPicZeroTorsion hint hU' hD hDP l hl2 hdiv (l ^ c)) r
      (exists_pullbackPicZeroTorsion_eq_smul hint hU' hD hDP l hl2 hdiv hU hD' s r hσh hfix hD1 hD1' (l ^ c)
        (fun E hE hN => htriv c E hE hN)) T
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
    rw [hcF] at hTc
    exact hle.trans (Nat.mul_le_mul_left _ hTc)
  rw [eg, eg0]
  by_contra hlt
  have hlt' : g01 < g1 := by exact_mod_cast (not_le.1 hlt)
  have h1 := key (g1 + 1)
  rw [← pow_mul, ← pow_mul, ← pow_add] at h1
  have h2 := (Nat.pow_le_pow_iff_right hl.one_lt).1 h1
  nlinarith

theorem genRigOneF3 : TorsionTrivialPrimeOrderAutIsOne := by
  intro K F _ _ _ p l g s hs r hr hsr
  obtain ⟨hK, hF, hp, hc, hl, hlp, hPic, hg2, hgen, hsK, hT⟩ := hs
  have : IsAlgClosed K := hK
  have hsr' : ∀ y : F, (e2PowK s r).σ y = y := by
    intro y
    rw [e2PowK_apply, ← genRigOneGlue_pow_apply]
    exact hsr y
  have hsK' : e2OverK s := hsK
  by_contra hne
  push Not at hne
  obtain ⟨hff0, g₀, hg0⟩ := fixedFieldIsFunctionField_holds K F r hF hr.pos s hsK' hsr'
  have h1 := genus_le_genus_fixedField_of_torsion_trivial hPic K F g g₀ p l r hp hc hl hlp hF hgen hr s hsK' hT hsr' hff0 hg0
  have h2 := hurwitzPrimeOrderAut_of_tame_of_wild (hurwitzPrimeOrderTame_of_kummerCoverHurwitz kummerCoverHurwitzFormula_holds) hurwitzPrimeOrderWild_holds K F g g₀ r hF hgen hr s hsK' hsr'
    hne hff0 hg0
  have h3 : (2 : ℤ) ≤ r := by exact_mod_cast hr.two_le
  nlinarith

end PadicSections.G
