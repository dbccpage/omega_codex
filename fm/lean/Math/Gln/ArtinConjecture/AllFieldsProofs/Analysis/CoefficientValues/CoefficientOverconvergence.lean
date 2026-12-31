import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.OverconvergentInverse
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UnitMeasures
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.ProductMeasure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem coef_over (h : IsScal C F S P.s b ι l c (P.hiIn Λ)) :
    ∃ r, ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α, (l * mu F P.s S Λ (algebraMap _ _ ∘ φ) α).Over r r := by
  obtain ⟨h₀, a, H⟩ := Par.holder F Overconvergence.two_lt P
  obtain ⟨r₀, h₀r⟩ := holder_over (N := N) (F := F) (S := S) (s := P.s) (Λ := Λ) h₀ a
  obtain ⟨γ, uγ⟩ := exists_unit_hi (P := P) (Λ := Λ) F S P.s
  obtain ⟨β, uβ⟩ := exists_unit_near (P := P) (Λ := Λ) F S (!P.s) h₀
  obtain ⟨r₁, hr₁⟩ := h.isOver
  set ψ : GL (Fin N) K → Iwasawa Λ G := (nearCen N F h₀).indicator (P.hiIn (Iwasawa Λ G))
  have eh : algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ P.hiIn (Iwasawa Λ G) = algebraMap Λ (E.𝔸 Λ) ∘ P.hiIn Λ := funext fun x => by
    rw [Function.comp_apply, Function.comp_apply, ← hiIn_iwasawa (K := K) (Λ := Λ) (G := G), ← IsScalarTower.algebraMap_apply]
  have eψ : algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ ψ = algebraMap Λ (E.𝔸 Λ) ∘ (nearCen N F h₀).indicator (P.hiIn Λ) := by
    funext x
    by_cases m : x ∈ nearCen N F h₀
    · simpa only [ψ, Function.comp_apply, Set.indicator_of_mem m] using congrFun eh x
    · simp [ψ, Set.indicator_of_notMem m]
  have key : ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α,
      (mu F P.s S Λ (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ φ) α *
        mu F (!P.s) S Λ (algebraMap Λ (E.𝔸 Λ) ∘ (nearCen N F h₀).indicator (P.hiIn Λ)) β).Over r₀ r₀ := fun φ hφ α => by
    have o := h₀r _ (hφ.holder H) α β
    have e : (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ fun x : GL (Fin N) K × GL (Fin N) K => φ x.1 * ψ x.2) =
        fun k => (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ φ) k.1 * (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ ψ) k.2 :=
      funext fun k => map_mul _ _ _
    rw [e, mu₂_mul F P.s S (coef_isCont hφ) (near_isCont h₀), eψ] at o
    exact o
  have oY := key _ Par.isCoef_hi γ
  rw [eh] at oY
  have uY := uγ.mul uβ
  obtain ⟨c₂, m₂, oI⟩ := isOver_inv oY.isOver uY
  obtain ⟨n, h0, h1, h2, h3⟩ : ∃ n, r₀ ≤ n ∧ r₁ ≤ n ∧ c₂ ≤ n ∧ m₂ ≤ n := ⟨r₀ + r₁ + c₂ + m₂, by omega, by omega, by omega, by omega⟩
  refine ⟨n + n + n, fun φ hφ α => ?_⟩
  have o := (((hr₁ γ).mono h1 h1).mul ((key φ hφ α).mono h0 h0)).mul (oI.mono h2 h3)
  have e : ∀ Φ Γ M I : E.𝔸 Λ, Γ * M * I = 1 → l * Φ = l * Γ * (Φ * M) * I := fun Φ Γ M I u => by
    linear_combination (-(l * Φ)) * u
  rw [← e _ _ _ _ uY.mul_val_inv] at o
  exact o.mono (by omega) le_rfl

end ArtinAllFieldsProofs.AnalyticCoefficientValues
