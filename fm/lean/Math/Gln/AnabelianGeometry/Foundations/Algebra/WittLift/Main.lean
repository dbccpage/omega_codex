import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EtaleExtension
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.BaseCase

noncomputable section

namespace PadicSections
namespace G
namespace FactsGlue

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel TeichmullerLiftProperties

theorem factshold_of (hA : EtaleExtensionFrobeniusDecomposition) (h1 : WRes) (h2 : RedEx) (h3 : FrobeniusLiftCongruence) (h4 : MonicLiftIsMonic)
    (h5 : DerUnit) : FactsHold := by
  classical
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hMD om ha q _ hq
  obtain ⟨π, hπ1, hπ2⟩ := h1 p k om ha q hq
  obtain ⟨f, hf1, hpf⟩ : ∃ f, 1 ≤ f ∧ q = p ^ f := by
    have := Fintype.ofFinite k
    obtain ⟨n, _, hn⟩ := FiniteField.card k p
    exact ⟨n, n.pos, by rw [hq, Nat.card_eq_fintype_card, hn]⟩
  refine ⟨fun κ => ?_, fun κ => h2 p k om q Fs Fb κ⟩
  have hpk : (p : WittLevelRing om q κ) ^ κ = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om q) ^ κ})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hY : ∀ a ∈ TeichmullerLiftedPoints om q κ Fs, a ^ (p ^ f) = a ∧ IsUnit a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hb0 : b ≠ 0 := fun h => hMD.2.1 (h ▸ hb)
    refine ⟨?_, (TeichmullerLiftPowers.isUnit_tk om q hq b hb0).map _⟩
    rw [← hpf, ← map_pow, TeichmullerLiftPowers.tk_pow_card_eq_self om q hq]
  obtain ⟨si0, hsy, hsc, hbij⟩ :=
    PadicSections.G.FrobeniusDecompositionBase.dec0_holds (WittLevelRing om q κ) p f κ Fact.out hf1 hpk _ hY
  have hcR : ∀ c : WittLevelRing om q κ, ∃ b, c ^ q - c = (p : WittLevelRing om q κ) * b := by
    intro c
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨v, hv⟩ := hπ2 (w ^ q - w) (by
      rw [map_sub, map_pow]
      have h := TeichmullerLiftPowers.pow_natCard_eq_self (π w)
      rw [← hq] at h
      rw [h, sub_self])
    exact ⟨Ideal.Quotient.mk _ v, by rw [← map_pow, ← map_sub, hv, map_mul, map_natCast]⟩
  subst hpf
  have hcong := h3 (WittLevelRing om (p ^ f) κ) p (p ^ f) Fact.out ⟨f, hf1, rfl⟩ hcR _ si0 hsy hsc
  let D : PsiSemilinearData.Dat (A0k om (p ^ f) κ Fs) (p ^ f) := ⟨si0, yA _ _, hbij⟩
  have hnil : IsNilpotent (p : A0k om (p ^ f) κ Fs) :=
    ⟨κ, by rw [← map_natCast (algebraMap (WittLevelRing om (p ^ f) κ) (A0k om (p ^ f) κ Fs)), ← map_pow,
      hpk, map_zero]⟩
  obtain ⟨si', hs1, hs2, hs3, -⟩ := hA (A0k om (p ^ f) κ Fs) p f Fact.out hf1 hnil D hcong
    (LevelPolynomialLift om (p ^ f) κ Fs Fb) (h4 p k om _ Fs Fb κ hMD.2.2.2.1)
    (h5 p k K hK y Fs th Fb hMD om _ hq π hπ1 hπ2 κ)
  have e : ∀ c : WittLevelRing om (p ^ f) κ, algebraMap (WittLevelRing om (p ^ f) κ) (A0k om (p ^ f) κ Fs) c =
      algebraMap (WittLevelRing om (p ^ f) κ)[X] (A0k om (p ^ f) κ Fs) (C c) := fun c => by
    rw [IsScalarTower.algebraMap_apply (WittLevelRing om (p ^ f) κ) (WittLevelRing om (p ^ f) κ)[X]
      (A0k om (p ^ f) κ Fs)]
    rfl
  refine ⟨si', ⟨?_, ?_, hs2⟩, hs3⟩
  · intro c
    rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, hs1, e]
    exact congrArg _ (hsc c)
  · show si' (AdjoinRoot.of _ (yA _ _)) = (AdjoinRoot.of _ (yA _ _)) ^ _
    rw [hs1]
    exact (congrArg _ hsy).trans (map_pow _ _ _)

end FactsGlue
end G
end PadicSections
