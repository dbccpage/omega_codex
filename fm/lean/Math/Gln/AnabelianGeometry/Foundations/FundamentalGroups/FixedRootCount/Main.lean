import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupFiniteIndex
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.EqualCardinality

namespace PadicSections
namespace G

open Polynomial

theorem levelZeroCyclicClassLocallyConstant_holds : PadicSections.G.LevelZeroCyclicClassLocallyConstant := by
  classical
  intro hR1 p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 N _ hNo
  have hfi : N.FiniteIndex := finiteIndex_of_isOpen_algEquiv N hNo
  have : Finite (HE.RatFuncZModGaloisGroup p ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (Subgroup (HE.RatFuncZModGaloisGroup p ⧸ N)) :=
    Finite.of_injective (fun S : Subgroup (HE.RatFuncZModGaloisGroup p ⧸ N) => (S : Set (HE.RatFuncZModGaloisGroup p ⧸ N)))
      SetLike.coe_injective
  set H := (D.Km m).fixingSubgroup with hH
  have hCo : ∀ S : Subgroup (HE.RatFuncZModGaloisGroup p ⧸ N),
      IsOpen ((S.comap (QuotientGroup.mk' N) : Subgroup (HE.RatFuncZModGaloisGroup p)) : Set (HE.RatFuncZModGaloisGroup p)) := by
    intro S
    refine Subgroup.isOpen_mono (H₁ := N) ?_ hNo
    intro n hn
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).2 hn]
    exact S.one_mem
  choose β NS P hP0 hPβ hPst hPr hNS hcnt using fun S : Subgroup (HE.RatFuncZModGaloisGroup p ⧸ N) =>
    fixed_root_count_openNormal_key hl hpl hK hR1 D hR io ch hKo m t ht htc e1 he1 _ (hCo S)
  let N'' : Subgroup H := ⨅ S, (NS S).subgroupOf H
  have hmem : ∀ a : H, a ∈ N'' ↔ ∀ S, (a : HE.GK K) ∈ NS S := by
    intro a
    simp only [N'', Subgroup.mem_iInf, Subgroup.mem_subgroupOf]
  refine ⟨N'', ⟨?_, ?_⟩, ?_⟩
  · have : (N'' : Set H) = ⋂ S, ((NS S).subgroupOf H : Set H) := by
      simp only [N'', Subgroup.coe_iInf]
    rw [this]
    refine isOpen_iInter_of_finite fun S => ?_
    rw [Subgroup.coe_subgroupOf]
    exact (hNS S).2.1.preimage continuous_subtype_val
  · constructor
    intro n hn g
    rw [hmem] at hn ⊢
    intro S
    simpa using (hNS S).2.2 g g.2 n (hn S)
  · have side : ∀ (a b : H) (y y' : HE.RatFuncZModGaloisGroup p), a⁻¹ * b ∈ N'' →
        ((a : HE.GK K), y) ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m → ((b : HE.GK K), y') ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m →
        ∃ σ : HE.RatFuncZModGaloisGroup p, (σ : HE.RatFuncZModGaloisGroup p ⧸ N)⁻¹ * (y' : HE.RatFuncZModGaloisGroup p ⧸ N) * (σ : HE.RatFuncZModGaloisGroup p ⧸ N) ∈
          Subgroup.zpowers (y : HE.RatFuncZModGaloisGroup p ⧸ N) := by
      intro a b y y' hab hy hy'
      set S := Subgroup.zpowers (y : HE.RatFuncZModGaloisGroup p ⧸ N)
      have hab' : (a : HE.GK K)⁻¹ * (b : HE.GK K) ∈ NS S := by
        have := (hmem _).1 hab S
        simpa using this
      have hc := hcnt S (a : HE.GK K) b y y' a.2 hab' hy hy'
      have hfin : ∀ z : HE.RatFuncZModGaloisGroup p, {α | (P S).eval α = 0 ∧ z α = α}.Finite := by
        intro z
        refine ((P S).roots.toFinset.finite_toSet).subset fun α hα => ?_
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hP0 S), IsRoot.def]
        exact hα.1
      have hyβ : y (β S) = β S := by
        rw [hPst S]
        show (QuotientGroup.mk' N y) ∈ S
        exact Subgroup.mem_zpowers _
      have h1 : {α | (P S).eval α = 0 ∧ y α = α}.ncard ≠ 0 :=
        (Set.ncard_pos (hfin y)).2 ⟨β S, hPβ S, hyβ⟩ |>.ne'
      rw [hc] at h1
      obtain ⟨α, hα0, hαf⟩ := Set.nonempty_of_ncard_ne_zero h1
      obtain ⟨σ, rfl⟩ := hPr S α hα0
      refine ⟨σ, ?_⟩
      have h2 : (σ⁻¹ * y' * σ) (β S) = β S := by
        simp only [AlgEquiv.mul_apply, hαf]
        exact σ.symm_apply_apply _
      rw [hPst S] at h2
      simpa using h2
    intro g g' x x' hgg hx hx'
    obtain ⟨σ, hσ⟩ := side g g' x x' hgg hx hx'
    have hgg' : g'⁻¹ * g ∈ N'' := by
      have := N''.inv_mem hgg
      simpa using this
    obtain ⟨τ, hτ⟩ := side g' g x' x hgg' hx' hx
    exact ⟨(σ : HE.RatFuncZModGaloisGroup p ⧸ N), zpowers_eq_map_conj _ _ _ _ hσ hτ⟩

end G
end PadicSections
