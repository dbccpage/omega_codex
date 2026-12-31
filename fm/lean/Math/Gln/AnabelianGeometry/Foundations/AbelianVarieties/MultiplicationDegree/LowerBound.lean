import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.SectionSubmodule

noncomputable section

open Classical

namespace PadicSections.G.DegreeLowerBoundProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeDimensionBounds PadicSections.G.DegreeUpperBoundProof PadicSections.G.SectionSubmoduleSpan

theorem multiplicationDegreeLowerBound_of : MultiplicationDegreeLowerBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X hX j N hj hpj hN
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hdv := Products₂.dv p K k Ω hp hU h T hT j hpj
  have hlift : ∀ x : T.TorsionQuotient j, ∃ B : T.M, (∃ hb : B ∈ T.TorsionPreimageSubgroup j,
      (QuotientAddGroup.mk (⟨B, hb⟩ : T.TorsionPreimageSubgroup j) : T.TorsionQuotient j) = x) ∧ T.IsFixedOverSubfield (k0 K k Ω) B := by
    intro x
    obtain ⟨⟨A, hA⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, hy, hfx⟩ := hT.o6b (k0 K k Ω) hC A (hdv.2.2 A hA)
    have hyT : y ∈ T.TorsionPreimageSubgroup j := by
      show j • y ∈ T.Λ
      exact T.Λ.nsmul_mem hy j
    refine ⟨A + y, ⟨(T.TorsionPreimageSubgroup j).add_mem hA hyT, ?_⟩, hfx⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    show -(A + y) + A ∈ T.Λ
    rw [neg_add_rev, neg_add_cancel_right]
    exact T.Λ.neg_mem hy
  choose b hb1 hb2 using hlift
  have hS3 := Products₂.s3 p K k Ω hp hU h T hT (k0 K k Ω) hC j 0 hj hpj hF0 b hb1 hb2
  rw [smul_zero] at hS3
  obtain ⟨hli, hsp⟩ := hS3
  set φ : T.TorsionQuotient j → T.M → Ω := fun x X => T.ϑ (j • X + 0 + b x) / T.χx (j • b x) X with hφ
  have hj2 : 2 ≤ j ^ 2 := by nlinarith
  have hφsec : ∀ g ∈ Submodule.span (k0 K k Ω) (Set.range φ), g ∈ T.Sec (k0 K k Ω) (j ^ 2) 0 := by
    intro g hg
    rw [hsp] at hg
    exact span_sec_le hp hU T hT (j ^ 2) hj2 hg
  have hΔ : 2 ≤ N - j ^ 2 := by omega
  obtain ⟨B, hB, hBs, hBX⟩ := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.2.2 (N - j ^ 2) 0 {X}
    hΔ hF0
  have hD : T.ThetaTranslateProduct B X ≠ 0 := hBX X (Finset.mem_singleton_self X)
  have hDs : T.ThetaTranslateProduct B ∈ T.Sec (k0 K k Ω) (N - j ^ 2) 0 := by
    have := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).1 (N - j ^ 2) B hΔ hB
    rwa [hBs] at this
  have hprod : ∀ g ∈ T.Sec (k0 K k Ω) (j ^ 2) 0, (g * T.ThetaTranslateProduct B) ∈ T.Sec (k0 K k Ω) N 0 := by
    intro g hg
    have := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.1 (j ^ 2) (N - j ^ 2) 0 0 g (T.ThetaTranslateProduct B)
      hj2 hΔ hF0 hF0 hg hDs
    rwa [add_zero, Nat.add_sub_cancel' (by omega)] at this
  set v : T.TorsionQuotient j → SectionValueSpan K k Ω T N X := fun x => ⟨φ x X * T.ThetaTranslateProduct B X, Submodule.subset_span
    ⟨φ x * T.ThetaTranslateProduct B, hprod _ (hφsec _ (Submodule.subset_span ⟨x, rfl⟩)), rfl⟩⟩ with hv
  have hvli : LinearIndependent (k0 K k Ω) v := by
    apply LinearIndependent.of_comp (SectionValueSpan K k Ω T N X).subtype
    rw [linearIndependent_iff']
    intro s g hsum i hi
    set G : T.M → Ω := ∑ x ∈ s, g x • φ x with hG
    have hGmem : G ∈ Submodule.span (k0 K k Ω) (Set.range φ) :=
      Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
    have hGX : G X = 0 := by
      have e : (∑ x ∈ s, g x • ((SectionValueSpan K k Ω T N X).subtype ∘ v) x) = G X * T.ThetaTranslateProduct B X := by
        rw [hG, Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [Function.comp_apply, Submodule.subtype_apply, hv, Pi.smul_apply]
        rw [smul_mul_assoc]
      rw [e] at hsum
      exact (mul_eq_zero.1 hsum).resolve_right hD
    have hG0 : G = 0 := by
      by_contra hne
      exact ((Products₂.s0b p K k Ω hp hU h T hT (k0 K k Ω) hC (j ^ 2) 0 G hj2 hF0
        (hφsec G hGmem)).1 hne X hX) hGX
    exact linearIndependent_iff'.1 hli s g hG0 i hi
  have hfin : Module.Finite (k0 K k Ω) (SectionValueSpan K k Ω T N X) := by
    have h2N : 2 ≤ N := by omega
    have := (hT.o13.choose_spec (k0 K k Ω) N 0 hC hF0 h2N).1
    rw [sectionValues_eq_map_span]
    exact Module.Finite.map _ _
  have : Finite (T.TorsionQuotient j) := hdv.2.1
  let _ : Fintype (T.TorsionQuotient j) := Fintype.ofFinite _
  have hcard := hvli.fintype_card_le_finrank
  rw [← Nat.card_eq_fintype_card, Products₂.cn p K k Ω hp hU h T hT j hpj] at hcard
  exact hcard

end PadicSections.G.DegreeLowerBoundProof
