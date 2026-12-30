import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Point
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem gam (ax : W.Ax c) (i : W.Fam) (π : B.Form) (s : ℂ) (m : ℕ+) (o : W.Ω i) :
    W.Γ i π s m o = if m = 1 then 1 else 0 := (ax.pt i).2 π s m o

theorem gamSum (ax : W.Ax c) (i : W.Fam) (α : ℂ) (cf : List (Ptc B)) (o : W.Ω i) : W.Γs i α cf o = 1 := by
  unfold TowerWithFamilies.Γs
  apply List.prod_eq_one
  intro x hx
  obtain ⟨ξ, -, rfl⟩ := List.mem_map.1 hx
  rw [tsum_eq_single (1 : ℕ+) (fun m hm => by rw [gam ax i, if_neg hm, zero_mul]), gam ax i]
  simp

theorem eta_zero {ν : ℝ} (h : 1 ≤ ν) : η₀ ν = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem point_aux : ArtinGalois.MeanValueSeriesProperties.Poly → ArtinGalois.MeanValueSeriesProperties.Point := by
  intro hP B c W ax i
  haveI := ax.a3.probΩ i
  obtain ⟨o₀⟩ := nonempty_of_isProbabilityMeasure (W.μΩ i)
  have eo : ∀ o : W.Ω i, o = o₀ := fun o => (ax.pt i).1 o o₀
  have hint : ∀ f : W.Ω i → ℂ, ∫ o, f o ∂W.μΩ i = f o₀ := by
    intro f
    rw [show f = fun _ => f o₀ from funext fun o => by rw [eo o]]
    simp
  refine ⟨o₀, fun α cf o => gamSum ax i α cf o, hint, fun f => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p
    haveI : Nonempty (W.Ω i) := ⟨o₀⟩
    unfold TowerWithFamilies.nrm
    rw [show (fun o => W.integralLpNorm p fun g => f (o, g)) = fun _ => W.integralLpNorm p fun g => f (o₀, g) from
      funext fun o => by rw [eo o], ciSup_const]
  · intro l
    obtain ⟨-, -, -, hK, hL, -⟩ := (hP B c W ax.pl ax.a3).2 i
    refine ⟨fun hf => (hL l f hf).2.2.2.1 o₀, fun hf => ?_⟩
    have h := (hK l _ hf).2.2.2.1
    rwa [show f = fun z : W.Pt i => f (o₀, z.2) from funext fun z => by rw [← eo z.1]]
  · intro a
    exact hint fun o => W.placewiseMean i (fun g => f (o, g)) a
  · exact hint fun o => ∫ g, f (o, g) ∂W.μK

theorem cut_aux : ArtinGalois.MeanValueSeriesProperties.Mono → ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility := by
  intro hM B c W ax i cf Y hY
  set s : Finset (B.P →₀ ℕ) := ((hM B.toPlaces ax.pl).2.1 (3 * Y)).2.toFinset
  have hs : ∀ μ : B.P →₀ ℕ, μ ∉ s → η₀ (Real.log ((len μ : ℝ) / Y)) = 0 := by
    intro μ hμ
    simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hμ
    apply eta_zero
    have h3 : 3 < (len μ : ℝ) / Y := by rw [lt_div_iff₀ hY]; linarith
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  funext z
  unfold ArtinGalois.LabelledConfigurationBounds.lengthTruncationV ArtinGalois.AW.cut
  rw [finsum_eq_sum_of_support_subset
    (fun x : (B.P →₀ ℕ) × (Fin cf.length → ℕ+) =>
      (η₀ (Real.log ((len x.1 * ∏ a, ((x.2 a : ℕ) : ℝ)) / Y)) : ℂ) * mono (W.J cf) x.1 *
        MvPowerSeries.coeff x.1 (W.V i) z * ∏ a, W.Γ i (cf.get a).1 (cf.get a).2 (x.2 a) z.1)
    (s := s ×ˢ ({fun _ => 1} : Finset (Fin cf.length → ℕ+))) ?_,
    finsum_eq_sum_of_support_subset
    (fun μ : B.P →₀ ℕ => ((η₀ (Real.log ((len μ : ℝ) / Y)) : ℂ) * mono (W.J cf) μ) • MvPowerSeries.coeff μ (W.V i))
    (s := s) ?_, Finset.sum_product, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    simp [gam ax i]
  · intro μ hμ
    simp only [Finset.mem_coe]
    by_contra h
    exact hμ (by simp [hs μ h])
  · rintro ⟨μ, m⟩ hm
    have h1 : m = fun _ => 1 := by
      by_contra h
      obtain ⟨a, ha⟩ := Function.ne_iff.1 h
      refine hm (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ?_))
      rw [gam ax i, if_neg ha]
    subst h1
    simp only [Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe, Set.mem_singleton_iff, and_true]
    by_contra h
    exact hm (by simp [hs μ h])

end ArtinGaloisProofs.A6Point

theorem ArtinGalois.MeanValueTheory.point_holds : ArtinGalois.MeanValueTheory.Point := ArtinGaloisProofs.A6Point.point_aux
theorem ArtinGalois.MeanValueTheory.cutExponentialReduction_holds : ArtinGalois.MeanValueTheory.CutExponentialReduction := ArtinGaloisProofs.A6Point.cut_aux
