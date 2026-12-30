import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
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

omit [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] in
theorem weakLimit_mul_partial_sums {ι' : Type} {x : ι' → E.𝔸 Λ} {X : E.𝔸 Λ} (hw : HasAdicSumModPowers x X) (l : E.𝔸 Λ) :
    ArtinAllFields.EF.An.IsWeakAdicLimit atTop (fun s : Finset ι' => ∑ i ∈ s, l * x i) (l * X) := by
  intro e j
  obtain ⟨a, m, ha⟩ := Bdry.approx_of_fg (Ideal.fg_of_isNoetherianRing (E.I Λ)) l e
  filter_upwards [hw e (j + m)] with s ⟨r, hr⟩
  refine ⟨a * r, ?_⟩
  have key : l * X - ∑ i ∈ s, l * x i - algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (E.T Λ ^ j * (a * r)) =
      l * (X - ∑ i ∈ s, x i - algebraMap _ _ (E.T Λ ^ (j + m) * r)) +
        (l - algebraMap _ _ a * Bdry.inv (E.I Λ) (E.T Λ) ^ m) * algebraMap _ _ (E.T Λ ^ (j + m) * r) := by
    have hinv := Bdry.pow_mul_inv_pow (I := E.I Λ) (T := E.T Λ) m
    simp only [map_mul, map_pow, pow_add, ← Finset.mul_sum] at hinv ⊢
    linear_combination (algebraMap _ (E.𝔸 Λ) a * algebraMap _ (E.𝔸 Λ) (E.T Λ) ^ j * algebraMap _ (E.𝔸 Λ) r) * hinv
  rw [key]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr) (Ideal.mul_mem_right _ _ ha)

omit [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] in
theorem over_sum {ι' : Type} {x : ι' → E.𝔸 Λ} {r : ℕ} (hx : ∀ i, (x i).Over r r) (s : Finset ι') :
    (∑ i ∈ s, x i).Over r r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bdry.over_algebraMap (I := E.I Λ) (T := E.T Λ) (c := r) (m := r) 0)
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hx a).add ih

theorem hasSum_val (hι : IsPoint ι) {ι' : Type} {x : ι' → E.𝔸 Λ} {X : E.𝔸 Λ} {r : ℕ} (hx : ∀ i, (x i).Over r r)
    (hw : ArtinAllFields.EF.An.IsWeakAdicLimit atTop (fun s : Finset ι' => ∑ i ∈ s, x i) X) :
    ∀ᶠ χ in E.near C, HasSum (fun i => E.val ι (x i) χ) (E.val ι X χ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  filter_upwards [tendsto_val_of_isWeakAdicLimit C E hι r, E.eventually_conv (C := C) hι r] with χ h1 h2
  have t := h1 (Finset ι') atTop _ X hw (.of_forall fun s => over_sum hx s)
  refine t.congr fun s => ?_
  exact Bdry.Conv.val_sum h2 s fun i _ => hx i

end ThetaMeasures.MeasureCoefficientBound.cval
