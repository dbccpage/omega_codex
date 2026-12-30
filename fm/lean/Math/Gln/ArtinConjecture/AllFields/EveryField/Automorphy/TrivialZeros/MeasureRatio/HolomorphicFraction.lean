import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
open ArtinSoluble ArtinSoluble.L Filter Topology
open _root_.ArtinAllFields.EF.An (HolOn)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}
  {A A' : Type} [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] [NormedCommRing A'] [NormedAlgebra C A'] [CompleteSpace A'] [IsUltrametricDist A']
  {g g' : Chars 𝒯.G C → A} (γ : Companions₂.Path 𝒯 t C m) (hg : HolOn (𝒯.hyp t C m) g)
include hg

theorem hol_map (l : A →L[C] A') : HolOn (𝒯.hyp t C m) (l ∘ g) := fun U le a ε pos => by
  obtain ⟨δ, d0, c⟩ := Metric.continuous_iff.1 l.continuous 0 ε pos
  obtain ⟨q, h⟩ := hg U le a _ (half_pos d0)
  refine ⟨q.mapRange l l.map_zero, fun χ i => ?_⟩
  have := (c (g χ - Chars.poly q χ) (by simpa using (h χ i).trans_lt (half_lt_self d0))).le
  simpa [Chars.poly, Finsupp.sum_mapRange_index, map_finsuppSum] using this

theorem jet_clm (l : A →L[C] A') (n) : (γ.jet (l ∘ g)).coeff n = l ((γ.jet g).coeff n) := by
  rw [γ.jet_eq (f := l ∘ g) (a := .mk fun n => l ((γ.jet g).coeff n)) ((γ.hasSum_jet hg).mono fun x h => by simpa using l.hasSum h), PowerSeries.coeff_mk]

variable (hg' : HolOn (𝒯.hyp t C m) g') {ρ : A →A[C] C} {j : ℕ} (nil : ∀ x, (algebraMap C A (ρ x) - x) ^ j = 0) {first : Bool} (van : first → g γ.χ = 0 ∧ g' γ.χ = 0)
  (ord : ¬ PowerSeries.X ^ (first.toNat + 1) ∣ γ.jet (ρ ∘ g'))
include hg' nil van ord

theorem jet_dvd : γ.jet g' ∣ γ.jet g := by
  obtain ⟨d, u, e⟩ : PowerSeries.X ^ first.toNat ∣ γ.jet g ∧ PowerSeries.X ^ first.toNat ∣ γ.jet g' := by
    cases first
    · simp
    · simpa [PowerSeries.X_dvd_iff, γ.jet_zero hg, γ.jet_zero hg'] using van rfl
  have k : γ.jet (ρ ∘ g') = (γ.jet g').map ρ.toRingHom := PowerSeries.ext fun n => jet_clm γ hg' ⟨ρ.toLinearMap, ρ.cont⟩ n
  have : ρ u.constantCoeff ≠ 0 := fun z => ord (by rw [k, e, map_mul, map_pow, PowerSeries.map_X, pow_succ]; exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 z))
  have := (IsNilpotent.neg ⟨j, nil u.constantCoeff⟩).isUnit_add_right_of_commute (this.isUnit.map (algebraMap C A)) (.all _ _)
  rw [e]; exact (PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using this)).mul_right_dvd.2 d

theorem exists_quot : ∃ (s : Chars 𝒯.G C → C) (q : Chars 𝒯.G C → A), HolOn (𝒯.hyp t C m) s ∧ HolOn (𝒯.hyp t C m) q ∧ (∀ χ, algebraMap C A (s χ) = g' χ * q χ) ∧
    γ.jet s ≠ 0 ∧ (first ∨ s γ.χ ≠ 0) ∧ ∀ l : A →L[C] C, γ.jet s ∣ γ.jet (l ∘ (g * q)) := by
  have h : HolOn (𝒯.hyp t C m) (ρ ∘ g') := hol_map hg' ⟨ρ.toLinearMap, ρ.cont⟩
  have hs : HolOn (𝒯.hyp t C m) ((ρ ∘ g') ^ j) := (𝒯.hol t C m C).pow_mem h j
  obtain ⟨q, hq, e⟩ : ∃ q, HolOn (𝒯.hyp t C m) q ∧ algebraMapCLM C A ∘ ((ρ ∘ g') ^ j) = g' * q := by
    let y : 𝒯.hol t C m A := ⟨_, hol_map h (algebraMapCLM C A)⟩
    obtain ⟨q, e⟩ := sub_dvd_pow_sub_pow y (y - ⟨g', hg'⟩) j
    exact ⟨q.1, q.2, funext fun χ => by simpa [y, nil] using congrArg (·.1 χ) e⟩
  refine ⟨_, q, hs, hq, congrFun e, ?_, ?_, fun l => ?_⟩
  · exact (map_pow (γ.jetHom C) ⟨_, h⟩ j).trans_ne (pow_ne_zero _ fun (z : γ.jet (ρ ∘ g') = 0) => ord (z ▸ dvd_zero _))
  · cases first
    · exact .inr (pow_ne_zero j (by simpa [PowerSeries.X_dvd_iff, γ.jet_zero h] using ord))
    · exact .inl rfl
  obtain ⟨w, k⟩ := mul_dvd_mul_right (jet_dvd γ hg hg' nil van ord) (γ.jet q)
  rw [← γ.jet_mul hg hq, ← γ.jet_mul hg' hq, ← e] at k
  refine ⟨.mk fun n => l (w.coeff n), PowerSeries.ext fun n => ?_⟩
  rw [jet_clm γ (g := g * q) (hg.mul hq), k, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [jet_clm γ hs, PowerSeries.coeff_mk, ← smul_eq_mul (α := C), ← l.map_smul, Algebra.smul_def]; rfl

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
