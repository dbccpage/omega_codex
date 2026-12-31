import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace SiegelParametrix

theorem deep_anti {K : Type} [Field K] [NumberField K] {n : ℕ} (Ω Ck : Set (G K n)) (c : ℝ) (j : ℕ)
    {T T' : ℝ} (h : T ≤ T') : Deep Ω Ck c j T' ⊆ Deep Ω Ck c j T := by
  rintro y ⟨τ, hs, hg⟩
  exact ⟨τ, hs, fun a b ha hb => h.trans (hg a b ha hb)⟩

theorem isWeightedOperator_mono {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {wt : H → ℝ}
    {P P' : Set H} {L : (H → ℂ) → H → ℂ} {ε : ℝ} (hP : P' ⊆ P) (h : IsWeightedOperator wt P L ε) : IsWeightedOperator wt P' L ε :=
  ⟨h.pos, h.meas, fun φ b hb y hy => h.bd φ b hb y (hP hy),
    fun φ ψ h1 h2 y hy => h.add φ ψ h1 h2 y (hP hy), fun c φ h1 y hy => h.smul c φ h1 y (hP hy)⟩

theorem unit_of_bij {d : ℕ} (f : Vec d →L[ℂ] Vec d) (h : Function.Bijective f) : IsUnit f := by
  let e : Vec d ≃L[ℂ] Vec d := (LinearEquiv.ofBijective (f : Vec d →ₗ[ℂ] Vec d) h).toContinuousLinearEquiv
  have : f = ((ContinuousLinearEquiv.unitsEquiv ℂ (Vec d)).symm e : (Vec d →L[ℂ] Vec d)ˣ) := by
    ext x; rfl
  rw [this]
  exact Units.isUnit _

end SiegelParametrix

theorem deep_parametrix_holds : SiegelParametrixOfInputs := by
  intro hOp hCT hBas hRec hParR hParC K _ _ n v j hj hj' d sec c Ω Ck c₀ R hS hHk hSm
  obtain ⟨M⟩ := hCT hBas K n j
  obtain ⟨D, B, a, hB, ha, hrec⟩ := hRec K n v j hj hj' M d sec c R hHk
  obtain ⟨r₁, hr₁⟩ := hParR K n v j hj hj' M Ω Ck c₀ c.re B hS hB
  refine ⟨r₁, fun r hr t₀ ht₀ δ hδ => ?_⟩
  obtain ⟨o, A, hPolynomialPresentation, hbij, hSmo⟩ := hSm t₀
  have hu : IsUnit (A t₀) := SiegelParametrix.unit_of_bij _ hbij
  have hA : AnalyticAt ℂ A t₀ := hPolynomialPresentation.1.analyticAt t₀
  obtain ⟨u, hu'⟩ := hu
  have ha₀ : AnalyticAt ℂ (fun t => Ring.inverse (A t)) t₀ := by
    have h1 : AnalyticAt ℂ Ring.inverse (A t₀) := by
      rw [← hu']; exact analyticAt_inverse u
    exact h1.comp hA
  have hev : ∀ᶠ t in 𝓝 t₀, IsUnit (A t) :=
    hPolynomialPresentation.1.continuous.continuousAt.eventually (Units.isOpen.mem_nhds ⟨u, hu'⟩)
  set a₀ : ℂ → Vec d →L[ℂ] Vec d := fun t => Ring.inverse (A t) with ha₀def
  have hn0 : (0 : ℝ) < ‖a₀ t₀‖ + 1 := by positivity
  have hε₀ : (0 : ℝ) < δ / (2 * (‖a₀ t₀‖ + 1)) := by positivity
  obtain ⟨T₁, L₀, hL₀, hL₀e⟩ := hParC K n j M Ω Ck c₀ c.re r o hS hSmo _ hε₀
  have hδ' : (0 : ℝ) < δ / (2 * ((D : ℝ) + 1)) := by positivity
  obtain ⟨l, T₂, hk⟩ := hr₁ r hr D _ hδ'
  have hk' : ∀ k : Fin D, _ := fun k : Fin D => hk k k.2
  choose Lk εk hLk hεk hLke using hk'
  refine ⟨max T₁ T₂, D + 1, (Fin.cons L₀ Lk : Fin (D + 1) → (G K n → ℂ) → G K n → ℂ),
    (Fin.cons (δ / (2 * (‖a₀ t₀‖ + 1))) εk : Fin (D + 1) → ℝ),
    (Fin.cons a₀ (a l) : Fin (D + 1) → ℂ → Vec d →L[ℂ] Vec d), 0,
    (fun x : Fin 0 => x.elim0), ?_, ?_, ?_, fun x => x.elim0, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using SiegelParametrix.isWeightedOperator_mono (SiegelParametrix.deep_anti Ω Ck c₀ j (le_max_left T₁ T₂)) hL₀
    · simpa using SiegelParametrix.isWeightedOperator_mono (SiegelParametrix.deep_anti Ω Ck c₀ j (le_max_right T₁ T₂)) (hLk k)
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using ha₀
    · simpa using (ha l k).1.analyticAt t₀
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 : δ / (2 * (‖a₀ t₀‖ + 1)) * ‖a₀ t₀‖ ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (a₀ t₀)]
    have h2 : ∑ k : Fin D, εk k * ‖a l k t₀‖ ≤ ∑ k : Fin D, δ / (2 * ((D : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine le_trans ?_ (hεk k)
      exact mul_le_mul_of_nonneg_left ((ha l k).2 t₀ ht₀.le) (hLk k).pos
    have h3 : ∑ k : Fin D, δ / (2 * ((D : ℝ) + 1)) ≤ δ / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    linarith
  · filter_upwards [hev] with t ht ψ hSol hE w
    refine ⟨Fin.elim0, fun y hy => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.sum_empty]
    have hinv : A t (a₀ t w) = w := by
      obtain ⟨u', hu''⟩ := ht
      have : A t * a₀ t = 1 := by
        simp only [ha₀def, ← hu'', Ring.inverse_unit, Units.mul_inv]
      exact congrArg (fun f : Vec d →L[ℂ] Vec d => f w) this
    have h1 : o.act (ψ (a₀ t w)) = ψ w := by
      rw [hSol.rel o A hPolynomialPresentation, hinv]
    have h2 := hL₀e (ψ (a₀ t w)) (hSol.borelLocallyBounded _) (hSol.inv _) y
    rw [h1] at h2
    have h3 := hrec l t ψ hSol w y
    have h4 : ∀ k : Fin D, Lk k (ψ (a l k t w)) y =
        M.ct (ψ (a l k t w)) (diagonalUniformizerElement j v ^ (k : ℕ) * (diagonalUniformizerElement j v ^ l)⁻¹ * y) :=
      fun k => hLke k _ (hSol.borelLocallyBounded _) (hSol.inv _) y
    simp only [h4, h2, ← h3]
    ring

end IsobaricSumTheory
end
