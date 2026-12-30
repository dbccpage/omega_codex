import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.GaussPointAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.PowerDecay

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

theorem exists_section_ne_zero₂ {p : ℕ} {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C']
    [CharZero C'] {g : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
    {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
    (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) (hm : B.m ≠ 0) :
    ∃ w ∈ idempotentBundleSections (B.e r) r, w ≠ 0 := by
  by_contra h
  push_neg at h
  have hcol : ∀ j, (fun l => B.e r l j) ∈ idempotentBundleSections (B.e r) r := by
    intro j
    refine ⟨fun l => B.e_mem r hr l j, ?_⟩
    funext l
    have := congrFun (congrFun (B.e_idem r hr) l) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have he : B.e r = 0 := by
    ext i j : 1
    have := congrFun (h _ (hcol j)) i
    simpa using this
  have htr := B.e_rank r hr
  rw [he, Matrix.trace_zero] at htr
  have h0 := congrArg (constantCoeff (σ := Fin g) (R := C')) htr
  rw [map_zero, map_natCast] at h0
  exact hm (by exact_mod_cast h0.symm)

theorem actionDerivationCommutation_thm : actionDerivationCommutation := by
  intro p C' _ _ g G _ _ actC act d hbase hStar B hSB hm σ r hr f hf
  obtain ⟨hpP, -, -, hchar, -, -, -, -⟩ := hbase
  haveI := hchar
  obtain ⟨-, -, hsemi, -, -, hactr, hder⟩ := hStar
  obtain ⟨w, hw, hw0⟩ := exists_section_ne_zero₂ B hr hm
  have hu : B.ρ σ⁻¹ w ∈ idempotentBundleSections (B.e r) r := B.ρ_mem r hr σ⁻¹ w hw
  have hρu : B.ρ σ (B.ρ σ⁻¹ w) = w := by
    rw [← B.ρ_mul r hr σ σ⁻¹ w hw, mul_inv_cancel, B.ρ_one r hr w hw]
  have hfu : f • B.ρ σ⁻¹ w ∈ idempotentBundleSections (B.e r) r := idempotentBundleSections_smul_mem hf hu
  have hnu := B.connectionMem r hr _ hu
  have hdf := (hder r hr f hf).1
  have hsf := (hactr r hr σ f hf).1
  have e1 : B.ρ σ (B.na (f • B.ρ σ⁻¹ w)) =
      act σ (d f) • w + act σ f • ((MvPowerSeries.C (B.v σ) : MvPowerSeries (Fin g) C') • B.na w) := by
    rw [B.nabla_leibniz r hr f hf _ hu, map_add, B.ρ_semi r hr σ _ hdf _ hu, B.ρ_semi r hr σ f hf _ hnu,
      B.rho_nabla r hr σ _ hu, hρu]
  have e2 : B.ρ σ (B.na (f • B.ρ σ⁻¹ w)) =
      (MvPowerSeries.C (B.v σ) : MvPowerSeries (Fin g) C') • (d (act σ f) • w + act σ f • B.na w) := by
    rw [B.rho_nabla r hr σ _ hfu, B.ρ_semi r hr σ f hf _ hu, hρu, B.nabla_leibniz r hr _ hsf w hw]
  have key := e1.symm.trans e2
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push_neg at h; exact hw0 (funext h)
  have hk := congrFun key i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
  have hk2 : (act σ (d f) - MvPowerSeries.C (B.v σ) * d (act σ f)) * w i = 0 := by
    linear_combination hk
  rcases mul_eq_zero.mp hk2 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hi

theorem charPolyBoundTheorem_of_shiftCongruence_of_shiftBound (hCD : charpolyApproxCompatibleRadii) (hSh : charpolyShiftCongruence) (hT : actionShiftNormBound) : charPolyBoundTheorem :=
  charPolyBoundTheorem_of_equivariance_of_decay hCD hSh (bundleCharpolyEquivariance_of actionDerivationCommutation_thm hT) operatorIterateDecay_thm

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
