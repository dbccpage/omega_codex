import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.LevelData
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.OfFrobenius
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.LimitPoint
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.AnyLevel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy.FiniteFieldEmbeddingPowers

noncomputable section

namespace PadicSections
namespace G
namespace PartnerExistsOfFrobenius

open HE ConstantsValuationRigidity

theorem partnerExistsAtLevel_of (hFD : FrobeniusOfMultipleDegree) : PartnerExistsAtLevel := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 H k0 hlev hi g hg
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP D.Om p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (datum_natCast_char_eq_zero (ka := ka) D hR)
  haveI : CompactSpace (RatFuncZModGaloisGroup p) := absoluteGaloisCompact_holds (RatFunc (ZMod p))
  obtain ⟨hDen, hO, hEv, -, -⟩ := hR
  obtain ⟨i, hti, hk0R⟩ := hi
  obtain ⟨F, hF, hfin, hk0, F0, hF0, hHF0, hHm, Srf, hSrf, hfix⟩ :=
    LevelSubgroupData.level_data l D hl hpl hO hEv m H k0 hlev
  haveI : Finite F := by
    rw [← hF] at hfin
    exact hfin.to_subtype
  obtain ⟨Sa, hSa, hAA⟩ := hEv.2.2.2.2 i
  have iter : ∀ y : Cl K, y ^ p = y → ∀ k : ℕ, y ^ (p ^ k) = y := by
    intro y hy k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, hy]
  let A : Set (ValuationSubring K) → Set (GK K × RatFuncZModGaloisGroup p) := fun S =>
    {q | q.1 ∈ H ∧ q.2 ∈ ConstantsFixingSubgroup₂ p D e1 k0 ∧ ∃ u ∈ D.PL, below u ∉ S ∧
      ∃ n, CPartner p D e1 t k0 q.1 u n q.2}
  have key : ∀ S : Set (ValuationSubring K), S.Finite → ∀ N : Subgroup (GK K),
      IsOpen (N : Set (GK K)) → N.Normal → ∃ q ∈ A S, g⁻¹ * q.1 ∈ N := by
    intro S hS N hNo hNn
    obtain ⟨N2, hN2o, hN2n, hN2N, hN2H⟩ :=
      GaloisOpenNormalSubgroups.nhds_normal (N : Set (GK K)) (hNo.mem_nhds N.one_mem) F0
    obtain ⟨u, hu, hbu, ph, n, -, hFr, hgph⟩ :=
      hDen.2.2 N2 hN2o hN2n g (S ∪ Sa ∪ Srf) ((hS.union hSa).union hSrf)
    have h2 : g⁻¹ * ph ∈ H := by
      rw [hHF0]
      exact hN2H hgph
    have hphH : ph ∈ H := by
      have : ph = g * (g⁻¹ * ph) := by group
      rw [this]
      exact H.mul_mem hg h2
    have hbS : below u ∉ S := fun h => hbu (Or.inl (Or.inl h))
    have hbSa : below u ∉ Sa := fun h => hbu (Or.inl (Or.inr h))
    have hbSrf : below u ∉ Srf := fun h => hbu (Or.inr h)
    obtain ⟨hev1, hevr, hevk, -, hevg⟩ := hAA u hu hbSa
    have hact : act ph u = u := PartnerConstantSubfield.act_eq hFr
    have hevfix : ∀ x ∈ D.R i, ph • x = x → (D.ev i u x) ^ (p ^ n) = D.ev i u x := by
      intro x hx hphx
      have h1 := hevg ph x hx
      rw [hact, hphx, fr_const hFr (hevk x hx)] at h1
      exact h1.symm
    have hpt : ph • t = t := hO.2.2.2.2.2.2.2.2.1 m ph (hHm hphH) t ht
    have hz : ∀ z ∈ k0, (D.ev i u z) ^ (p ^ n) = D.ev i u z := by
      intro z hz
      rcases hfix u hu hbSrf ph hphH hact z hz with h | h
      · exact hevfix z (hk0R z hz) h
      · have hzp : (D.ev i u z) ^ p = D.ev i u z := by
          have := (PartnerConstantSubfield.j_pow (D.ev i u) (D.R i).one_mem
            (fun a ha b hb => (D.R i).mul_mem ha hb) hev1 (fun a ha b hb => (hevr a ha b hb).2)
            (hk0R z hz) p).2
          rw [h] at this
          exact this.symm
        exact iter _ hzp n
    obtain ⟨x, hxF, hxP⟩ := PartnerFromFrobenius.partner_of D hFD ConjugationAuxiliaryProofs.finiteFieldEmbeddingsFrobenius_holds e1 he1
      t k0 F hF hk0 i hti hk0R u hev1 hevr hevk ph n hFr (hevfix t hti hpt) hz
    exact ⟨(ph, x), ⟨hphH, hxF, u, hu, hbS, n, hxP⟩, hN2N hgph⟩
  obtain ⟨x, hx⟩ := CompactFactorLimitPoint.lim_all A (fun S => S.Finite) ⟨∅, Set.finite_empty⟩
    (fun S S' hS hS' => ⟨S ∪ S', hS.union hS',
      fun q ⟨h1, h2, u, hu, hb, rest⟩ => ⟨h1, h2, u, hu, fun h => hb (Or.inl h), rest⟩,
      fun q ⟨h1, h2, u, hu, hb, rest⟩ => ⟨h1, h2, u, hu, fun h => hb (Or.inr h), rest⟩⟩) g key
  refine ⟨x, ?_⟩
  unfold HE.PartnerPairLimitSet
  exact Set.mem_iInter₂.mpr fun S hS => hx S hS

end PartnerExistsOfFrobenius
end G
end PadicSections

end
