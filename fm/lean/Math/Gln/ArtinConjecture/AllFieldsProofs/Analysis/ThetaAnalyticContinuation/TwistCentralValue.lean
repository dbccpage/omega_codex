import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.CriticalModuleCoefficient
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.cval
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
  {θ : E.𝔸 Λ} {z : Kˣ} {ω : Λ}

set_option linter.unusedSectionVars false

theorem norm_det_eq_one_of_heckeFunction_ne_zero {x : GL (Fin N) K} (hx : P.hk ρ 1 x ≠ 0) : ‖((Matrix.GeneralLinearGroup.det x : Kˣ) : K)‖ = 1 := by
  unfold Par.hk at hx
  split_ifs at hx with h
  · obtain ⟨g, hg, k, hk, e⟩ := h
    have m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N := by rw [e, mul_one]; exact mul_mem hg hk
    exact (Overconvergence.mem_cpt m).2
  · exact absurd rfl hx

omit [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [CompleteSpace C] [IsScalarTower ℂ_[p] C A] in
theorem ev_zero' (hι : IsPoint ι) (χ : Chars G C) (_ : Vec.Site K E) : ev ι (0 : Iwasawa Λ G) χ = 0 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have h := hι.ev_add (0 : Iwasawa Λ G) 0 χ
  rw [add_zero] at h
  linear_combination -h

theorem fs_eq (hι : IsPoint ι) {χ : Chars G C} {δ : Kˣ →ₜ* ℂ_[p]ˣ} (hL : S.Lifts χ δ) (α : Pole p (F.Idx N)) :
    (fun x : GL (Fin N) K => (χ (S.π (Matrix.GeneralLinearGroup.det x)) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ) =
      fun x => ((δ (Matrix.GeneralLinearGroup.det x) : ℂ_[p]))⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ := by
  funext x
  by_cases h : P.hk ρ 1 x = 0
  · rw [h, poleMeasure_zero₂, ev_zero' hι χ S, smul_zero, smul_zero]
  · rw [hL _ (norm_det_eq_one_of_heckeFunction_ne_zero h), ← map_inv₀, algebraMap_smul]

omit [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [CompleteSpace C] [IsScalarTower ℂ_[p] C A] in
theorem ev_center (χ : Chars G C) : ev ι (ω • Iwasawa.of Λ (S.π z ^ N)) χ = (χ (S.π z) : C) ^ N • ι ω := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  rw [Algebra.smul_def, ev_single, map_pow, Units.val_pow_eq_pow_val]

omit [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [CompleteSpace C] in
theorem affinoid_single (χ : Chars G C) : Chars.Affinoid ((fun χ : Chars G C => χ.comp S.π) '' {χ}) := by
  rw [Set.image_singleton]
  refine ⟨fun u => ⟨‖((χ.comp S.π) u : C)‖, fun ψ hψ => by rw [Set.mem_singleton_iff.1 hψ]⟩, fun ε hε => ?_⟩
  have t := (Units.continuous_val.comp (map_continuous (χ.comp S.π))).tendsto 1
  rw [Function.comp_apply, map_one, Units.val_one] at t
  filter_upwards [t (Metric.closedBall_mem_nhds 1 hε)] with u hu ψ hψ
  rw [Set.mem_singleton_iff.1 hψ]
  simpa [dist_eq_norm] using hu

theorem hyp_far (hb : P.big ≤ b) : ∀ᶠ y in farOn C 𝔈 S P.s b, S.Lifts y.2 y.1.χ ∧
    (∀ σ ∈ cmType K P.s, P.big ≤ integerWeights y.1.χ σ) ∧ y.2 ∈ hyp C S.π (cmType K P.s) (integerWeights y.1.χ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have hL : ∀ᶠ y in farOn C 𝔈 S P.s b, S.Lifts y.2 y.1.χ := by
    have h1 : ∀ᶠ y in S.far 𝔈 C, S.Lifts y.2 y.1.χ := Filter.mem_inf_of_right (Filter.mem_principal_self _)
    exact h1.filter_mono inf_le_left
  have hF : ∀ᶠ y in farOn C 𝔈 S P.s b, ∃ j, Vec.IsFar 𝔈 j y.1 :=
    (((Vec.eventually_far.2 fun j => ⟨0, fun x _ h => ⟨j, h⟩⟩ : ∀ᶠ x in Vec.far 𝔈 K, ∃ j, Vec.IsFar 𝔈 j x).prod_inl
      (E.near C)).filter_mono inf_le_left).filter_mono inf_le_left
  have hB : ∀ᶠ y in farOn C 𝔈 S P.s b, y.1.η = 1 ∧ ∀ σ ∈ cmType K P.s, b ≤ integerWeights y.1.χ σ :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hL, hF, hB] with y hl ⟨j, hf⟩ hb'
  refine ⟨hl, fun σ m => hb.trans (hb'.2 σ m), fun σ _ => ?_⟩
  let η : Kˣ → Cˣ := fun u => Units.map (algebraMap ℂ_[p] C).toMonoidHom (y.1.χ u)
  have e1 : wt (⇑(y.2.comp S.π)) σ = wt η σ :=
    wt_congr ((LocalCharacterWeights.eventually_norm p K).mono fun u hu => Units.ext (by simpa [η] using hl u hu)) σ
  have e2 : wt η σ = algebraMap ℂ_[p] C (wt (⇑y.1.χ) σ) :=
    wt_map y.1.χ (algebraMap ℂ_[p] C) (continuous_algebraMap ℂ_[p] C)
      (fun a => (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C a).symm) (fun u => rfl) σ
  rw [e1, e2, hf.isAlg σ, map_intCast]

end ThetaMeasures.MeasureCoefficientBound.cval
