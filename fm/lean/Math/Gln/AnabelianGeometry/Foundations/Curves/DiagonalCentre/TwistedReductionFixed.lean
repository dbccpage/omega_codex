import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TwistedReduction
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem galoisAction_place_eq_of_fixes_pointField {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (P : C.CurvePlace₂) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) : C.gp σ P = P := by
  have hPt : C.IsRationalPointOver (C.ptF (k0 K k Ω) P) P := (placeDivisorSecondStatement_holds p K k Ω hp hU C hC _ P).2 fun g hg hgP =>
    placeValue_mem_ptF C _ P g (Subfield.subset_closure (Or.inl hg)) hgP
  exact ((ac_of gn_holds₃ p K k Ω hp hU C hC).2.2 σ).2.2 _ P hPt hσ

theorem galoisMovesByTorsionPoint_holds : GaloisMovesByTorsionPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x σ hσ
  have hC0 : C.IsCurveModel := hC'.1
  have hσ1 : ∀ c ∈ C.ptF (k0 K k Ω) S.P₁, σ c = c := fun c hc => hσ c (le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) hc)
  have hσ2 : ∀ c ∈ C.ptF (k0 K k Ω) S.P₂, σ c = c := fun c hc => hσ c (le_sup_right (a := C.ptF (k0 K k Ω) S.P₁) hc)
  have hσk : ∀ c ∈ (k0 K k Ω), σ c = c := fun c hc => hσ1 c (IntermediateField.subset_adjoin K _ (Or.inl hc))
  set y₁ : T.M := Quotient.out (S.π₁ S.P₁) with hy₁d
  set y₂ : T.M := Quotient.out (S.π₂ S.P₂) with hy₂d
  have hy₁ : S.π₁ S.P₁ = ZarhinThetaJacobians.cl T y₁ := (QuotientAddGroup.out_eq' _).symm
  have hy₂ : S.π₂ S.P₂ = ZarhinThetaJacobians.cl T y₂ := (QuotientAddGroup.out_eq' _).symm
  have h1 := (hS'.2.2.1 S.P₁ y₁ hy₁).2.1 σ hσk
  have h2 := (hS'.2.2.2.1 S.P₂ y₂ hy₂).2.1 σ hσk
  rw [galoisAction_place_eq_of_fixes_pointField hp hU C hC0 S.P₁ σ hσ1, hy₁, PadicSections.G.PointFieldHomFixed.cl_eq_iff] at h1
  rw [galoisAction_place_eq_of_fixes_pointField hp hU C hC0 S.P₂ σ hσ2, hy₂, PadicSections.G.PointFieldHomFixed.cl_eq_iff] at h2
  have hX : ZarhinThetaJacobians.cl T (S.m • (S.rep x)) = ZarhinThetaJacobians.cl T (y₁ + y₂) := by
    have e0 : ZarhinThetaJacobians.cl T (S.rep x) = x.1 := QuotientAddGroup.out_eq' _
    have := x.2
    rw [← e0] at this
    rw [show ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ from rfl, ← hy₁, ← hy₂, ← this]
    rfl
  rw [PadicSections.G.PointFieldHomFixed.cl_eq_iff] at hX
  set A : T.M := S.m • (S.rep x) - (y₁ + y₂) with hA
  have hσA : σ • A ∈ T.Λ := (hT'.o4 σ).1 A hX
  change S.m • (σ • (S.rep x) - (S.rep x)) ∈ T.Λ
  have e : S.m • (σ • (S.rep x) - (S.rep x)) = σ • A + (σ • y₁ - y₁) + (σ • y₂ - y₂) - A := by
    rw [smul_sub, smul_comm S.m σ, hA, smul_sub, smul_add]
    abel
  have h1' : σ • y₁ - y₁ ∈ T.Λ := by simpa [neg_sub] using T.Λ.neg_mem h1
  have h2' : σ • y₂ - y₂ ∈ T.Λ := by simpa [neg_sub] using T.Λ.neg_mem h2
  rw [e]
  exact T.Λ.sub_mem (T.Λ.add_mem (T.Λ.add_mem hσA h1') h2') hX

end PadicSections.G
