import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.JacobianStatements
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

private theorem morSub {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (π π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : Mor k C T π) (hπ' : Mor k C T π') :
    Mor k C T (fun V => π' V - π V) := by
  have hcl : ∀ a b : T.M, a - b ∈ T.Λ → ZarhinThetaJacobians.cl T a = ZarhinThetaJacobians.cl T b := fun a b hab =>
    QuotientAddGroup.eq.mpr (by have h1 := T.Λ.neg_mem hab; rwa [neg_sub, sub_eq_neg_add] at h1)
  intro V y hy
  obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (π' V)
  obtain ⟨y₂, hy₂⟩ := QuotientAddGroup.mk_surjective (π V)
  have hy₁' : π' V = ZarhinThetaJacobians.cl T y₁ := hy₁.symm
  have hy₂' : π V = ZarhinThetaJacobians.cl T y₂ := hy₂.symm
  have hy2 : ZarhinThetaJacobians.cl T (y₁ - y₂) = ZarhinThetaJacobians.cl T y := by
    rw [← hy]; show _ = π' V - π V; rw [hy₁', hy₂']; rfl
  have hw : -(y₁ - y₂) + y ∈ T.Λ := QuotientAddGroup.eq.mp hy2
  have hyeq : y = y₁ - y₂ + (-(y₁ - y₂) + y) := by abel
  have m1 := hπ' V y₁ hy₁'
  have m2 := hπ V y₂ hy₂'
  refine ⟨?_, fun σ hσ => ?_, fun s u rd rp hs hRj => ?_⟩
  · have e : y = (y₁ - y₂) - (-(-(y₁ - y₂) + y)) := by abel
    have h1 : T.fl y ≤ T.fl (y₁ - y₂) := by
      rw [e]
      refine (hT.o5d _ _).trans ?_
      rw [hT.o5c _ (T.Λ.neg_mem hw), sup_bot_eq]
    exact h1.trans ((hT.o5d _ _).trans (sup_le m1.1 m2.1))
  · show π' (C.gp σ V) - π (C.gp σ V) = ZarhinThetaJacobians.cl T (σ • y)
    have e2 : π' (C.gp σ V) - π (C.gp σ V) = ZarhinThetaJacobians.cl T (σ • y₁ - σ • y₂) := by
      rw [m1.2.1 σ hσ, m2.2.1 σ hσ]; rfl
    rw [e2]
    apply hcl
    rw [hyeq, smul_add, smul_sub]
    have e : σ • y₁ - σ • y₂ - (σ • y₁ - σ • y₂ + σ • (-(y₁ - y₂) + y)) =
        -(σ • (-(y₁ - y₂) + y)) := by abel
    rw [e]
    exact T.Λ.neg_mem ((hT.o4 σ).1 _ hw)
  · show π' (rp V) - π (rp V) = ZarhinThetaJacobians.cl T (T.red s y)
    have e3 : π' (rp V) - π (rp V) = ZarhinThetaJacobians.cl T (T.red s y₁ - T.red s y₂) := by
      rw [m1.2.2 s u rd rp hs hRj, m2.2.2 s u rd rp hs hRj]; rfl
    rw [e3]
    apply hcl
    rw [hyeq, map_add, map_sub]
    have e : T.red s y₁ - T.red s y₂ - (T.red s y₁ - T.red s y₂ + T.red s (-(y₁ - y₂) + y)) =
        -(T.red s (-(y₁ - y₂) + y)) := by abel
    rw [e]
    exact T.Λ.neg_mem ((hT.o8 s hs).1 _ hw)

theorem constantShiftInvariance_of (hKtf : Ktf) (hKtd : Ktd) : ConstantShiftInvariance := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π π' hπ hπ' c hc a D hK
  have hκ : Mor k C T (fun _ => c) := by
    have h1 := morSub hT π π' hπ hπ'
    have hf : (fun V => π' V - π V) = fun _ => c := funext fun V => by rw [hc V]; abel
    rwa [hf] at h1
  obtain ⟨e1, c1, h1⟩ := hK
  obtain ⟨e2, c2, h2⟩ := hKtf p K k Ω hp hU C hC h T hT (fun _ => c) hκ a (Or.inr ⟨c, fun _ => rfl⟩)
  obtain ⟨e3, c3, h3, -⟩ := hKtd p K k Ω hp hU C hC h T hT π hπ (fun _ => c) hκ a D 0 e1 e2 c1 c2 h1 h2
  have hf2 : (π + fun _ => c) = π' := funext fun V => (hc V).symm
  rw [add_zero, hf2] at h3
  exact ⟨e3, c3, h3⟩

end PadicSections.G.Mv
