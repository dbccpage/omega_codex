import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA ArtinAllFields.EF IsLocalRing Filter

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]
  {F : Loc.Model 𝔈 K} {s : Bool} {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  {S : Vec.Site K E} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]
  [Algebra (Loc.Z2 p) Λ]

theorem isOver_of_scal {C A C' A' : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedCommRing A] [NormedAlgebra C A]
    [NormedAlgebra ℂ_[p] A] [NormedField C'] [NormedAlgebra ℂ_[p] C'] [NormedCommRing A'] [NormedAlgebra C' A']
    [NormedAlgebra ℂ_[p] A'] {ι : Λ →+* A} {ι' : Λ →+* A'} {b b' : ℤ} {l l' θ : E.𝔸 Λ} {c : Vec.Pt K → A}
    {c' : Vec.Pt K → A'} {φ : GL (Fin N) K → Λ} (hl : An.IsScal C F S s b ι l c φ) (hl' : An.IsScal C' F S s b' ι' l' c' φ)
    (hu : ∃ α, IsUnit (Op.mu F s S Λ (algebraMap Λ _ ∘ φ) α)) (h : (l * θ).IsOver) : (l' * θ).IsOver := by
  obtain ⟨α, u⟩ := hu
  obtain ⟨r, o⟩ := hl.isOver
  obtain ⟨r', o'⟩ := hl'.isOver
  obtain ⟨v, hv⟩ := (hl.unit.mul u).exists_right_inv
  have ov := (o α).isOver.of_mul_eq_one hv
  have e : l' * θ = l' * Op.mu F s S Λ (algebraMap Λ _ ∘ φ) α * v * (l * θ) := by
    calc l' * θ = l' * θ * (l * Op.mu F s S Λ (algebraMap Λ _ ∘ φ) α * v) := by rw [hv, mul_one]
      _ = _ := by ring
  rw [e]
  exact ((o' α).isOver.mul ov).mul h

theorem val_smul {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [NormedCommRing A]
    [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} (hι : IsPoint ι) {x : E.𝔸 Λ} (hx : x.IsOver)
    (a : Λ) : ∀ᶠ χ in E.near C, E.val ι (a • x) χ = ι a * E.val ι x χ := by
  have oa : (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (algebraMap Λ _ a)).IsOver := (Bdry.over_algebraMap (c := 0) (m := 0) _).isOver
  filter_upwards [E.val_mul hι oa hx, E.val_algebraMap hι] with χ k k'
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), k, k', ev_algebraMap]

end ArtinAllFieldsProofs.OverconvergentValueMap
