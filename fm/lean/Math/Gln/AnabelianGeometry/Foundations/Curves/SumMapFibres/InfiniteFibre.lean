import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.GenericPair

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem infiniteFibreCase_of (hFi : InfiniteFibreProperty) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) : InfiniteFibreCase := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C C' hC hC' π π' hM hM' hI hI' hO hg hnF
  simp only [HasFiniteMultipleSumFibres, not_forall] at hnF
  obtain ⟨n, hn, x, hinf⟩ := hnF
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨L, hL, hFx⟩ := hT.o5h x'
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  have hM₁ : Mor k C' T (fun V => n • π' V) := IntegerMultipleMorphism.morphism_zsmul hT n hM'
  have hM₂ : Mor k C T (fun V => n • π V) := IntegerMultipleMorphism.morphism_zsmul hT n hM
  have hsub : {V : C'.CurvePlace₂ × C.CurvePlace₂ | n • (π' V.1 + π V.2) = ZarhinThetaJacobians.cl T x'} ⊆
      {V | (fun V => n • π' V) V.1 + (fun V => n • π V) V.2 = ZarhinThetaJacobians.cl T x'} := by
    intro V hV
    simp only [Set.mem_ofPred_eq] at hV ⊢
    rw [← hV, smul_add]
  obtain ⟨W₁, W₂, hsum, hgen, -⟩ :=
    hFi p K k Ω hp hU h T hT C' C hC' hC _ _ hM₁ hM₂ L x' _ hL hFx hsub hinf
  have hinj₁ : ∀ P V : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P → (fun V => n • π' V) P = (fun V => n • π' V) V →
      V = P := fun P V hP e => (hI' n hn).1 P V hP e
  have hinj₂ : ∀ P V : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P → (fun V => n • π V) P = (fun V => n • π V) V →
      V = P := fun P V hP e => (hI n hn).1 P V hP e
  have hsum' : (fun V => n • π V) W₂ + (fun V => n • π' V) W₁ = ZarhinThetaJacobians.cl T x' := by
    rw [add_comm]; exact hsum
  have hg1 : C'.IsGenericPointOver L W₁ ∧ C.IsGenericPointOver L W₂ := by
    rcases hgen with hg1 | hg2
    · exact ⟨hg1, SumFibreGenericPair.generic_of_generic_of_sum_eq hp hU hT hC' hC hM₁ hM₂ hinj₁ hL hFx hg1 hsum⟩
    · exact ⟨SumFibreGenericPair.generic_of_generic_of_sum_eq hp hU hT hC hC' hM₂ hM₁ hinj₂ hL hFx hg2 hsum', hg2⟩
  obtain ⟨hG1, hG2⟩ := hg1
  have hsp1 := exists_add_eq_class hXt hJR hp hU hT hC' hC hM₁ hM₂ hL hk hFx hG1 hsum
  have hsp2 := exists_add_eq_class hXt hJR hp hU hT hC hC' hM₂ hM₁ hL hk hFx hG2 hsum'
  have hΛ : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → σ • x' - x' ∈ T.Λ := by
    intro σ hσ
    have ht : ZarhinThetaJacobians.cl T x' - ZarhinThetaJacobians.cl T (σ • x') = 0 := by
      refine (hI n hn).2 _ fun V => ?_
      obtain ⟨V₁, hV₁⟩ := hsp2 (C.gp σ⁻¹ V)
      have e1 := SumFibreGenericPair.tr hT hM₂ hM₁ σ hσ hV₁
      rw [GaloisActionOnPlaces₃.galoisPlace_apply_inv C hC] at e1
      obtain ⟨V', hV'⟩ := hsp1 (C'.gp σ (V₁))
      refine ⟨V', ?_⟩
      have e1' : n • π V + n • π' (C'.gp σ V₁) = ZarhinThetaJacobians.cl T (σ • x') := e1
      have hV'' : n • π' (C'.gp σ V₁) + n • π V' = ZarhinThetaJacobians.cl T x' := hV'
      rw [← e1', ← hV'']
      abel
    have e2 : ZarhinThetaJacobians.cl T x' = ZarhinThetaJacobians.cl T (σ • x') := sub_eq_zero.mp ht
    have := (QuotientAddGroup.eq (s := T.Λ)).mp e2
    rw [neg_add_eq_sub] at this
    exact this
  have hc0 := PadicSections.G.Products₂.c0 p K k Ω hp hU
  have hfl : T.fl x' ≤ k0 K k Ω := by
    intro a ha
    exact (hc0.2.1 (k0 K k Ω) hc0.1).2 a fun σ hσ => hT.o5f x' σ (hΛ σ hσ) a ha
  obtain ⟨l, hl, hFxc⟩ := hT.o6b (k0 K k Ω) hc0.1 x' hfl
  refine ⟨n, hn, -1, W₁, W₂, x' + l, generic_place_anti C' hk W₁ hG1, generic_place_anti C hk W₂ hG2,
    hFxc, ?_⟩
  have hcl : ZarhinThetaJacobians.cl T (x' + l) = ZarhinThetaJacobians.cl T x' := by
    refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
    have e : -(x' + l) + x' = -l := by abel
    rw [e]; exact T.Λ.neg_mem hl
  rw [hcl, ← hsum]
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
  abel

end PadicSections.G.Mv
