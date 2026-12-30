import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.ConstantAutomorphisms
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants

noncomputable section

namespace PadicSections
namespace G

theorem finite_points_under_common_place_over (p : ℕ) [hp : Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p]
    [Field K'] [Algebra F K'] (hK : B.IsFunField F K') (u : ValuationSubring K') :
    {V : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) | ∃ s : ValuationSubring (HE.Cl K'),
      s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom = V ∧ HE.below s = u}.Finite := by
  classical
  haveI : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  haveI : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  by_cases hne : {V : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) | ∃ s : ValuationSubring (HE.Cl K'),
      s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom = V ∧ HE.below s = u}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.finite_empty
  obtain ⟨V0, s0, -, hs0u⟩ := hne
  by_cases htop : s0 = ⊤
  · refine Set.Finite.subset
      (Set.finite_singleton ((⊤ : ValuationSubring (HE.Cl K')).comap
        (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom)) ?_
    rintro V ⟨s, rfl, hsu⟩
    have hs : s = ⊤ := by
      by_contra hs
      apply below_ne_top₂ s hs
      rw [hsu, ← hs0u, htop]
      exact eq_top_iff.2 fun x _ =>
        show algebraMap K' (HE.Cl K') x ∈ (⊤ : ValuationSubring (HE.Cl K')) from
          ValuationSubring.mem_top _
    rw [hs]; rfl
  · obtain ⟨φ, n, hF⟩ := frobeniusExistsAtValuationRing_holds p F K' hK hp.out s0 htop
    have hn : 1 ≤ n := hF.1
    have hφ : ∀ c ∈ HE.kSet (K := K') p, φ c = c ^ p ^ n :=
      fun c hc => ConstantSetSubfieldComparison.frob_k p φ s0 n hF hc
    haveI := FiniteConstantSubfield.finite_sub (C := HE.Cl K') p hn
    have hmap : ∀ (g : HE.GK K') (c : HE.Cl K'), c ∈ FiniteConstantSubfield.sub (C := HE.Cl K') p n →
        g c ∈ FiniteConstantSubfield.sub (C := HE.Cl K') p n := by
      intro g c hc
      rw [FiniteConstantSubfield.mem_sub] at hc ⊢
      rw [← map_pow, hc]
    let rest : HE.GK K' → (FiniteConstantSubfield.sub (C := HE.Cl K') p n → FiniteConstantSubfield.sub (C := HE.Cl K') p n) :=
      fun g c => ⟨g c, hmap g c c.2⟩
    let R : (FiniteConstantSubfield.sub (C := HE.Cl K') p n → FiniteConstantSubfield.sub (C := HE.Cl K') p n) →
        ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) := fun σ =>
      if h : ∃ g : HE.GK K', rest g = σ then
        (HE.act h.choose s0).comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom
      else ⊤
    refine Set.Finite.subset (Set.finite_range R) ?_
    rintro V ⟨s, rfl, hsu⟩
    obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj s0 s (hs0u.trans hsu.symm)
    refine ⟨rest g, ?_⟩
    have hex : ∃ g' : HE.GK K', rest g' = rest g := ⟨g, rfl⟩
    simp only [R, dif_pos hex]
    rw [← hg]
    refine ConstantSetSubfieldComparison.kl p hn φ hφ s0 hF.2.1 _ _ fun c hc => ?_
    have := congrFun hex.choose_spec ⟨c, hc⟩
    exact congrArg Subtype.val this

theorem finitePointsUnderCommonPlace_holds : FinitePointsUnderCommonPlace := by
  intro p _ F K' _ _ _ _ _ hK M _ v
  refine Set.Finite.subset (finite_points_under_common_place_over p F K' hK (v.comap (algebraMap K' M))) ?_
  rintro V ⟨s, hs, hsv⟩
  refine ⟨s, hs, ?_⟩
  rw [← hsv]
  rfl

end G
end PadicSections
