import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.AutomorphyFactor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaMorphismSumExtension

def Ext : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π' →
  ∀ (a : T.M) (D D' : C.Dv) (e e' : T.M → C.F) (c c' : C.CurvePlace₂ → T.M → Ωˣ),
    Kvc C T π a D e c → Kvc C T π' a D' e' c' → ∀ b : T.M, ∃ f : C.F,
    ∀ (V : C.CurvePlace₂) (y y' : T.M) (τ : C.F), π V = ZarhinThetaJacobians.cl T y → π' V = ZarhinThetaJacobians.cl T y' → un C V = τ →
      T.ϑ (y + y' + b) ≠ 0 →
      V.1.valuation f ≤ V.1.valuation τ ^ (-(D V + D' V)) ∧
        C.cf V τ (D V + D' V) f = (c V y : Ω) * c' V y' * (T.ϑ (y + y' + a + b) / T.ϑ (y + y' + b))

end ThetaMorphismSumExtension

theorem thetaPullback_sum_of_extension (hE : ThetaMorphismSumExtension.Ext) : Ktd := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ π' hπ' a D D' e e' c c' hK hK'
  have hex := hE p K k Ω hp hU C hC h T hT π hπ π' hπ' a D D' e e' c c' hK hK'
  let rep : C.CurvePlace₂ → T.M := fun V => (QuotientAddGroup.mk_surjective (π V)).choose
  have hrep : ∀ V, π V = ZarhinThetaJacobians.cl T (rep V) := fun V =>
    (QuotientAddGroup.mk_surjective (π V)).choose_spec.symm
  refine ⟨fun b => (hex b).choose, fun V z => c V (rep V) * c' V (z - rep V), ?_, ?_⟩
  · intro V z Z τ hz hτ hϑ
    have hz' : π' V = ZarhinThetaJacobians.cl T (z - rep V) := by
      have : π V + π' V = ZarhinThetaJacobians.cl T z := hz
      rw [hrep V] at this
      have hs : ZarhinThetaJacobians.cl T (z - rep V) = ZarhinThetaJacobians.cl T z - ZarhinThetaJacobians.cl T (rep V) := QuotientAddGroup.mk_sub _ _ _
      rw [hs, ← this]
      abel
    have hs := (hex Z).choose_spec V (rep V) (z - rep V) τ (hrep V) hz' hτ
      (by rwa [add_sub_cancel])
    rw [add_sub_cancel] at hs
    rw [Finsupp.add_apply, Units.val_mul]
    exact hs
  · intro V y y' hy hy'
    have hl : y - rep V ∈ T.Λ := by
      have : ZarhinThetaJacobians.cl T (rep V) = ZarhinThetaJacobians.cl T y := by rw [← hrep V, hy]
      have := (QuotientAddGroup.eq).1 this
      simpa [neg_add_eq_sub] using this
    set l : T.Λ := ⟨y - rep V, hl⟩
    have e1 := ThetaCharacterAdditivity.aut hp hT hK V (rep V) (hrep V) l
    have e2 := ThetaCharacterAdditivity.aut hp hT hK' V y' hy' l
    have ey : rep V + (l : T.M) = y := by simp [l]
    have ey' : y + y' - rep V = y' + (l : T.M) := by simp [l]; abel
    rw [ey] at e1
    show c V (rep V) * c' V (y + y' - rep V) = _
    rw [ey']
    apply Units.val_injective
    rw [Units.val_mul, Units.val_mul]
    have hχ : T.χv l a ≠ 0 := by unfold ThetaVarietyData.χv; exact Units.ne_zero _
    apply mul_right_cancel₀ hχ
    rw [← e1, ← e2]
    ring

end PadicSections.G.Mv
