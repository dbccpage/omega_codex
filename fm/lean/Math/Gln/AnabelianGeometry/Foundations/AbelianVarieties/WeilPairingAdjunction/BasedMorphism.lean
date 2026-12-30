import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.BasedMorphismStatement
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.ValueAtPlace

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

private theorem pointField_le_constants_of_rational {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} {V : C.CurvePlace₂} (hV : C.IsRationalPointOver (k0 K k Ω) V) :
    C.ptF (k0 K k Ω) V ≤ k0 K k Ω := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, hfV, rfl⟩)
  · exact hx
  · obtain ⟨a, ha, hlt⟩ := hV.2 f hf hfV
    rw [PlaceValueBasics.value_eq_of_valuation_sub_lt_one₂ V hlt]
    exact ha

theorem basedTranslateIsMorphism_of_thetaVarieties (hPv : ThetaVarieties.PlaceDivisorSecondStatement) (hC0 : ThetaVarieties.C0) : BasedTranslateIsMorphism := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ
  have hCl := (hC0 p K k Ω hp hU).1
  have hPt : C.IsRationalPointOver (k0 K k Ω) C.inf := (hPv p K k Ω hp hU C hC (k0 K k Ω) C.inf).mpr
    (fun f hf hfV => (bot_le : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω)
      (((hPv p K k Ω hp hU C hC ⊥ C.inf).mp hC.2.2.2.2.2.2.2.1) f hf hfV))
  have hk0 : ∀ V : C.CurvePlace₂, k0 K k Ω ≤ C.ptF (k0 K k Ω) V :=
    fun V a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)
  have hcl : ∀ a b : T.M, a - b ∈ T.Λ → ZarhinThetaJacobians.cl T a = ZarhinThetaJacobians.cl T b := fun a b hab =>
    QuotientAddGroup.eq.mpr (by have h1 := T.Λ.neg_mem hab; rwa [neg_sub, sub_eq_neg_add] at h1)
  obtain ⟨yi, hyi⟩ := QuotientAddGroup.mk_surjective (π C.inf)
  have hyi' : π C.inf = ZarhinThetaJacobians.cl T yi := hyi.symm
  have hfli : T.fl yi ≤ k0 K k Ω := ((hπ C.inf yi hyi').1).trans (pointField_le_constants_of_rational hPt)
  have hσi : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → σ • yi - yi ∈ T.Λ :=
    fun σ hσ => hT.o5e yi σ (fun a ha => hσ a (hfli ha))
  have hri : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → T.red s yi - yi ∈ T.Λ := by
    intro s hs
    obtain ⟨z, hz, hFx⟩ := hT.o6b (k0 K k Ω) hCl yi hfli
    have h6 := (hT.o6a (k0 K k Ω) hCl (yi + z) hFx).2 s hs
    have h8 := (hT.o8 s hs).1 z hz
    rw [map_add] at h6
    have e : T.red s yi - yi = z - T.red s z := by rw [eq_sub_of_add_eq h6]; abel
    rw [e]; exact T.Λ.sub_mem hz h8
  intro V y hy
  obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (π V)
  have hy₁' : π V = ZarhinThetaJacobians.cl T y₁ := hy₁.symm
  have hy2 : ZarhinThetaJacobians.cl T (y₁ - yi) = ZarhinThetaJacobians.cl T y := by
    rw [← hy]; show _ = π V - π C.inf; rw [hy₁', hyi']; rfl
  have hw : -(y₁ - yi) + y ∈ T.Λ := QuotientAddGroup.eq.mp hy2
  have hyeq : y = y₁ - yi + (-(y₁ - yi) + y) := by abel
  have hm := hπ V y₁ hy₁'
  refine ⟨?_, fun σ hσ => ?_, fun s u rd rp hs hRj => ?_⟩
  · have e : y = (y₁ - yi) - (-(-(y₁ - yi) + y)) := by abel
    have h1 : T.fl y ≤ T.fl (y₁ - yi) := by
      rw [e]
      refine (hT.o5d _ _).trans ?_
      rw [hT.o5c _ (T.Λ.neg_mem hw), sup_bot_eq]
    exact h1.trans ((hT.o5d _ _).trans (sup_le hm.1 (hfli.trans (hk0 V))))
  · show π (C.gp σ V) - π C.inf = ZarhinThetaJacobians.cl T (σ • y)
    have e2 : π (C.gp σ V) - π C.inf = ZarhinThetaJacobians.cl T (σ • y₁ - yi) := by
      rw [hm.2.1 σ hσ, hyi']; rfl
    rw [e2]
    apply hcl
    rw [hyeq, smul_add, smul_sub]
    have e : σ • y₁ - yi - (σ • y₁ - σ • yi + σ • (-(y₁ - yi) + y)) =
        (σ • yi - yi) - σ • (-(y₁ - yi) + y) := by abel
    rw [e]
    exact T.Λ.sub_mem (hσi σ hσ) ((hT.o4 σ).1 _ hw)
  · show π (rp V) - π C.inf = ZarhinThetaJacobians.cl T (T.red s y)
    have e3 : π (rp V) - π C.inf = ZarhinThetaJacobians.cl T (T.red s y₁ - yi) := by
      rw [hm.2.2 s u rd rp hs hRj, hyi']; rfl
    rw [e3]
    apply hcl
    rw [hyeq, map_add, map_sub]
    have e : T.red s y₁ - yi - (T.red s y₁ - T.red s yi + T.red s (-(y₁ - yi) + y)) =
        (T.red s yi - yi) - T.red s (-(y₁ - yi) + y) := by abel
    rw [e]
    exact T.Λ.sub_mem (hri s hs) ((hT.o8 s hs).1 _ hw)

end PadicSections.G.Mv
