import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.NormOfLastEntry
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusWeightPart
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

lemma normDetCharacter_eq {B : Base} (D : Datum B) (u : FiniteAdelicGL₁₁ D) :
    normDetCharacter D u = ∏ᶠ (w : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ D.P w),
      (if h : ∃ v : D.P, PlaceLiesAbove w v.1 then NebentypusLocalFactor h (atW D w u) else 1) := rfl

def Phi {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (x : WeightGroup D) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞 :=
  Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) x))

lemma Phi_mul {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (x y : WeightGroup D) :
    Phi D c n 𝔞 (x * y) = Phi D c n 𝔞 x * Phi D c n 𝔞 y := by
  simp only [Phi, map_mul]

lemma Phi_one {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : Phi D c n 𝔞 1 = 1 := by
  simp only [Phi, map_one]

lemma proj_of_sub_one {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] (U : OpenSubgroup G)
    (q : G) (hq : q ∈ U) : ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of A q - 1) = 0 := by
  rw [map_sub, ArtinSoluble.Iwasawa.proj_of, map_one, (QuotientGroup.eq_one_iff q).2 hq, ← MonoidAlgebra.one_def, sub_self]

lemma Phi_one_of_mem {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {U : OpenSubgroup (WeightGroup D)}
    (hU : ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 → algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x ∈ 𝔞) {q : WeightGroup D} (hq : q ∈ U) :
    Phi D c n 𝔞 q = 1 := by
  unfold Phi
  rw [← map_one (Ideal.Quotient.mk 𝔞), Ideal.Quotient.eq, ← map_one (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)), ← map_sub]
  apply hU
  exact proj_of_sub_one U q hq

set_option maxHeartbeats 800000 in
theorem main (hLN : LocNorm) (h6 : LevelSubgroupOpenCompactAllBases) : NormDetIsHomomorphism := by
  intro B D c n 𝔞 h𝔞
  obtain ⟨_, U, _, hU⟩ := h𝔞
  have hm : ∀ w : RamanujanSelberg.Pl D.K, ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U := by
    intro w
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := weightGroup_mem_nhds_of_congr_one U h.choose
      obtain ⟨_, _, hc3⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm⟩ := hc3 k
      exact ⟨m, fun _ x y h1 h2 => hk y (hm x y h1 h2)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mf hmf using hm
  obtain ⟨M, hM⟩ := ((finite_In (D := D)).image mf).bddAbove
  have hmul : ∀ cc ≥ M + 1, ∀ u ∈ LevelSubgroup D n cc, ∀ u' ∈ LevelSubgroup D n cc,
      Phi D c n 𝔞 (normDetCharacter D (u * u')) = Phi D c n 𝔞 (normDetCharacter D u) * Phi D c n 𝔞 (normDetCharacter D u') := by
    intro cc hcc u hu u' hu'
    have hcc1 : 1 ≤ cc := by omega
    have hset := (h6 B D n cc hcc1).1
    have hJ : ∀ x ∈ LevelSubgroup D n cc, ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w x ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
      intro x hx w hw
      have hx' : x ∈ LevelSubgroupConditions D n cc := by rw [← hset]; exact hx
      exact (hx' w).2.1 hw
    have hJi : ∀ x ∈ LevelSubgroup D n cc, ∀ w, D.LiesAbovePlaceSet₂ D.P w → (atW D w x)⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
      intro x hx w hw
      rw [← map_inv]; exact hJ _ (inv_mem hx) w hw
    have hq : normDetCharacter D (u * u') * (normDetCharacter D u * normDetCharacter D u')⁻¹ ∈ U := by
      rw [normDetCharacter_eq, normDetCharacter_eq, normDetCharacter_eq, fp_ratio _ finite_In]
      apply fp_mem U.toSubgroup
      intro w hw
      have h : ∃ v : D.P, PlaceLiesAbove w v.1 := by
        obtain ⟨v, hv, hov⟩ := hw
        exact ⟨⟨v, hv⟩, hov⟩
      rw [dif_pos h, dif_pos h, dif_pos h, map_mul]
      have hle : mf w ≤ cc := by
        have := hM ⟨w, hw, rfl⟩
        omega
      refine local_ratio hLN h hcc1 (hJ u hu w hw) (hJi u hu w hw) (hJ u' hu' w hw) (hJi u' hu' w hw) ?_ ?_
        U.toSubgroup (mf w) hle (hmf w h)
      · rw [← map_mul]; exact hJ _ (mul_mem hu hu') w hw
      · rw [← map_mul]; exact hJi _ (mul_mem hu hu') w hw
    calc Phi D c n 𝔞 (normDetCharacter D (u * u'))
        = Phi D c n 𝔞 (normDetCharacter D (u * u') * (normDetCharacter D u * normDetCharacter D u')⁻¹ * (normDetCharacter D u * normDetCharacter D u')) := by
          rw [inv_mul_cancel_right]
      _ = Phi D c n 𝔞 (normDetCharacter D (u * u') * (normDetCharacter D u * normDetCharacter D u')⁻¹) * Phi D c n 𝔞 (normDetCharacter D u * normDetCharacter D u') :=
          Phi_mul D c n 𝔞 _ _
      _ = Phi D c n 𝔞 (normDetCharacter D u) * Phi D c n 𝔞 (normDetCharacter D u') := by
          rw [Phi_one_of_mem hU hq, one_mul, Phi_mul]
  refine ⟨M + 1, fun cc hcc => ⟨?_, fun u hu u' hu' => hmul cc hcc u hu u' hu'⟩⟩
  have h1 := hmul cc hcc 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h1
  have hinv : Phi D c n 𝔞 (normDetCharacter D 1) * Phi D c n 𝔞 (normDetCharacter D 1)⁻¹ = 1 := by
    rw [← Phi_mul, mul_inv_cancel, Phi_one]
  show Phi D c n 𝔞 (normDetCharacter D 1) = 1
  calc Phi D c n 𝔞 (normDetCharacter D 1) = Phi D c n 𝔞 (normDetCharacter D 1) * (Phi D c n 𝔞 (normDetCharacter D 1) * Phi D c n 𝔞 (normDetCharacter D 1)⁻¹) := by
        rw [hinv, mul_one]
    _ = (Phi D c n 𝔞 (normDetCharacter D 1) * Phi D c n 𝔞 (normDetCharacter D 1)) * Phi D c n 𝔞 (normDetCharacter D 1)⁻¹ := by rw [mul_assoc]
    _ = 1 := by rw [← h1, hinv]

end ArtinGaloisProofs.NebentypusWeightPart

namespace ArtinGalois.Fam
theorem normDetHomOfLocalNorm_holds : NormDetHomOfLocalNorm := fun hLN h6 => ArtinGaloisProofs.NebentypusWeightPart.main hLN h6
end ArtinGalois.Fam
