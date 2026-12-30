import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.MeanLinearity
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

theorem intS_eq_sum_monomialMoment_smul {P : Places} {X U : Type} [MeasurableSpace U] (Φ : MvPowerSeries P.P (X → ℂ)) (m : Measure U)
    (G : U → ℂ) (a : U → P.P → ℂ) (S : Finset (P.P →₀ ℕ)) (hS : ∀ μ ∉ S, monomialMoment m G a μ = 0) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral Φ m G a = ∑ μ ∈ S, monomialMoment m G a μ • MvPowerSeries.coeff μ Φ := by
  funext x; rw [intS_apply_eq_sum_monomialMoment _ _ _ _ S hS, Finset.sum_apply]; rfl

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

variable (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c)

include hPoly hPax hA3 in
theorem len_one : (fun _ : W.Pt i => (1 : ℂ)) ∈ W.Len i 1 := by
  refine Submodule.subset_span ⟨1, 1, le_rfl, le_rfl, by norm_num, 1, hA3.one i, fun _ => 1, ?_, ?_⟩
  · refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
    funext g; simp [mono]
  · funext z; simp

include hPoly hPax hA3 in
theorem len_mul {l l' : ℝ} {f f' : W.Pt i → ℂ} (hf : f ∈ W.Len i l) (hf' : f' ∈ W.Len i l') :
    (fun z => f z * f' z) ∈ W.Len i (l * l') :=
  (((hPoly B c W hPax hA3).2 i).2.2.2.2.1 l f hf).2.2.2.2.2 l' f' hf' |>.1

include hPoly hPax hA3 in
theorem len_star {l : ℝ} {f : W.Pt i → ℂ} (hf : f ∈ W.Len i l) : (fun z => conj (f z)) ∈ W.Len i l :=
  (((hPoly B c W hPax hA3).2 i).2.2.2.2.1 l f hf).2.2.1

include hPoly hPax hA3 in
theorem mem_len_of_le {l l' : ℝ} (h : l ≤ l') {f : W.Pt i → ℂ} (hf : f ∈ W.Len i l) : f ∈ W.Len i l' :=
  ((hPoly B c W hPax hA3).2 i).2.1 h hf

include hPoly hPax hA3 in
theorem len_slice {l : ℝ} {f : W.Pt i → ℂ} (hf : f ∈ W.Len i l) (o : W.Ω i) : (fun g => f (o, g)) ∈ W.LenK i l :=
  (((hPoly B c W hPax hA3).2 i).2.2.2.2.1 l f hf).2.2.2.1 o

include hPoly hPax hA3 in
theorem ee_mem_len_pow_degree (b : B.P → W.Pt i → ℂ) (Lb : ℝ) (hLb : 1 ≤ Lb) (hb : ∀ p, b p ∈ W.Len i Lb) (ν : B.P →₀ ℕ) :
    (fun z => ee b z ν) ∈ W.Len i (Lb ^ dg ν) := by
  unfold ee
  have hprod : ∀ s : Finset B.P, (fun z => ∏ p ∈ s, (-b p z) ^ ν p) ∈ W.Len i (Lb ^ (∑ p ∈ s, ν p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using len_one W c i hPoly hPax hA3
    | insert p s hp ih =>
      simp only [Finset.prod_insert hp, Finset.sum_insert hp, pow_add]
      refine len_mul W c i hPoly hPax hA3 ?_ ih
      have hpow : ∀ k : ℕ, (fun z => (-b p z) ^ k) ∈ W.Len i (Lb ^ k) := by
        intro k
        induction k with
        | zero => simpa using len_one W c i hPoly hPax hA3
        | succ k ihk =>
          simp only [pow_succ]
          refine len_mul W c i hPoly hPax hA3 ihk ?_
          have := Submodule.smul_mem _ (-1 : ℂ) (hb p)
          convert this using 1
          funext z; simp
      exact hpow _
  have := Submodule.smul_mem _ ((fact ν : ℂ)⁻¹) (hprod ν.support)
  convert this using 1
  · rfl
  · funext z; rfl

end world
end ArtinGaloisProofs.A6Flat
