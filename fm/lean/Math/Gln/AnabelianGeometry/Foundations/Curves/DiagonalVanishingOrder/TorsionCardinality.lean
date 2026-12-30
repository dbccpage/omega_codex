import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.KummerFunctionPairing
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.CharacterSum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionFinite

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

namespace TorsionRepresentativeCharSum

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}

def rep (T : ThetaVarietyData K Ω) (m : ℕ) (q : T.TorsionQuotient m) : T.M := ((Quotient.out q : T.TorsionPreimageSubgroup m) : T.M)

theorem rep_mem (T : ThetaVarietyData K Ω) (m : ℕ) (q : T.TorsionQuotient m) : rep T m q ∈ T.TorsionPreimageSubgroup m := (Quotient.out q).2

theorem rep_add (T : ThetaVarietyData K Ω) (m : ℕ) (q₁ q₂ : T.TorsionQuotient m) :
    rep T m (q₁ + q₂) - (rep T m q₁ + rep T m q₂) ∈ T.Λ := by
  have e : (QuotientAddGroup.mk (Quotient.out q₁ + Quotient.out q₂) : T.TorsionQuotient m) = q₁ + q₂ := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
  have e2 : (QuotientAddGroup.mk (Quotient.out (q₁ + q₂)) : T.TorsionQuotient m) = q₁ + q₂ := QuotientAddGroup.out_eq' _
  rw [← e] at e2
  have := QuotientAddGroup.eq.1 e2
  rw [AddSubgroup.mem_addSubgroupOf] at this
  have h3 : -(rep T m (q₁ + q₂)) + (rep T m q₁ + rep T m q₂) ∈ T.Λ := by simpa [rep] using this
  have := T.Λ.neg_mem h3
  rw [neg_add, neg_neg] at this
  rw [sub_eq_add_neg]; exact this

theorem exists_rep (T : ThetaVarietyData K Ω) (m : ℕ) (Z : T.M) (hZ : Z ∈ T.TorsionPreimageSubgroup m) : ∃ q : T.TorsionQuotient m, Z - rep T m q ∈ T.Λ := by
  refine ⟨QuotientAddGroup.mk ⟨Z, hZ⟩, ?_⟩
  have e2 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk ⟨Z, hZ⟩ : T.TorsionQuotient m)) : T.TorsionQuotient m) =
      QuotientAddGroup.mk ⟨Z, hZ⟩ := QuotientAddGroup.out_eq' _
  have := QuotientAddGroup.eq.1 e2
  rw [AddSubgroup.mem_addSubgroupOf] at this
  have h3 : -(rep T m (QuotientAddGroup.mk ⟨Z, hZ⟩)) + Z ∈ T.Λ := by simpa [rep] using this
  rwa [show Z - rep T m (QuotientAddGroup.mk ⟨Z, hZ⟩) = -(rep T m (QuotientAddGroup.mk ⟨Z, hZ⟩)) + Z by abel]

theorem char_sum (hS2 : S2) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (m : ℕ) (hm : ¬ p ∣ m)
    [Fintype (T.TorsionQuotient m)] (t : T.M) (ht : t ∈ T.TorsionPreimageSubgroup m) :
    ∑ q : T.TorsionQuotient m, T.ee m t (rep T m q) = if t ∈ T.Λ then (Fintype.card (T.TorsionQuotient m) : Ω) else 0 := by
  obtain ⟨hbil, hlam, -, -, -, -, hnd, -⟩ := hS2 p K k Ω hp hU h T hT m hm
  split_ifs with htΛ
  · rw [Finset.sum_congr rfl fun q _ => (hlam _ t (rep_mem T m q) htΛ).2]
    simp
  · have hχ : ∀ q₁ q₂ : T.TorsionQuotient m, T.ee m t (rep T m (q₁ + q₂)) = T.ee m t (rep T m q₁) * T.ee m t (rep T m q₂) := by
      intro q₁ q₂
      have e := TorsionLifts.weilPairing_add_mem_Lambda_right hS2 hp hU hT hm ht ((T.TorsionPreimageSubgroup m).add_mem (rep_mem T m q₁) (rep_mem T m q₂))
        (rep_add T m q₁ q₂)
      rw [show rep T m q₁ + rep T m q₂ + (rep T m (q₁ + q₂) - (rep T m q₁ + rep T m q₂)) = rep T m (q₁ + q₂) by abel]
        at e
      rw [e, (hbil (rep T m q₁) (rep T m q₂) t (rep_mem T m q₁) (rep_mem T m q₂) ht).2]
    have : ∃ q₀ : T.TorsionQuotient m, T.ee m t (rep T m q₀) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply htΛ
      refine hnd t ht fun B hB => ?_
      obtain ⟨q, hq⟩ := exists_rep T m B hB
      have e := TorsionLifts.weilPairing_add_mem_Lambda_right hS2 hp hU hT hm ht (rep_mem T m q) hq
      rw [show rep T m q + (B - rep T m q) = B by abel] at e
      rw [e]; exact hall q
    obtain ⟨q₀, hq₀⟩ := this
    exact TorsionCharacterSum.sum_zero (fun q => T.ee m t (rep T m q)) hχ Finset.univ
      (fun _ _ _ _ => Finset.mem_univ _) (Finset.mem_univ q₀) hq₀

theorem card_ne (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (m : ℕ) (hm : ¬ p ∣ m) [Fintype (T.TorsionQuotient m)] :
    (Fintype.card (T.TorsionQuotient m) : Ω) ≠ 0 := by
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Ne, CharP.cast_eq_zero_iff Ω p]
  intro hd
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card p hd
  apply hm
  rw [← hq]
  apply addOrderOf_dvd_of_nsmul_eq_zero
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact z.2

end TorsionRepresentativeCharSum

end PadicSections.G
