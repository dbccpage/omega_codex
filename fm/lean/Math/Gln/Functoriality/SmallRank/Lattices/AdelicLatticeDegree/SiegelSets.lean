import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
open Matrix Set Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Ch
open LocalHarmonicAnalysis.FlathNumberField WhittakerFunctionals
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {D : AD F R B}
theorem det_conj (a u : GL ι (R × B)) : (a⁻¹ * u * a).val.det = u.val.det := by
  have h := congrArg det (Units.mul_inv a)
  rw [det_mul, det_one] at h
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul]
  linear_combination (det u.val) * h
theorem exists_compact_siegel_decomposition (P : KD D ι) : ∃ (S : Set (GL ι (R × B))) (c : ℝ), IsCompact S ∧ ∀ g : GL ι (R × B),
    ∃ (γ : GL ι F) (t : ι → ℝ), ∃ z ∈ S, (∀ i j, i ≤ j → t j ≤ t i + c) ∧ D.rat γ * g = aT t * z := by
  obtain ⟨ω, E, c, hω, hE, hU, h⟩ := siegel P
  obtain ⟨c', hc'⟩ := LocalHarmonicAnalysis.Red.chain (ι := ι) c
  let Ent : Set (R × B) := insert 0 (insert 1 (⋃ i, ⋃ j, (fun u : GL ι (R × B) => u.val i j) '' ω))
  have hEnt : IsCompact Ent := (isCompact_iUnion fun i => isCompact_iUnion fun j =>
    hω.image (Units.continuous_val.matrix_elem i j)).insert 1 |>.insert 0
  let Cz : Set (R × B) := (fun p : ℝ × (R × B) => ((algebraMap ℝ R p.1, 1) : R × B) * p.2) ''
    (Icc 0 (Real.exp c') ×ˢ Ent)
  have hCz : IsCompact Cz := (isCompact_Icc.prod hEnt).image (by fun_prop)
  obtain ⟨Z, hZ, hZm⟩ := cpt_GL (ι := ι) hCz
  refine ⟨Z * (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set _), c', (hZ.mul (hE.image LocalHarmonicAnalysis.Red.continuous_dU)).mul P.cpt, fun g => ?_⟩
  obtain ⟨γ, u, hu, t, d, hd, k, hk, hct, e⟩ := h g
  have hc := hc' t hct
  refine ⟨γ, t, ((aT t)⁻¹ * u * aT t) * LocalHarmonicAnalysis.Red.dU d * k,
    Set.mul_mem_mul (Set.mul_mem_mul (hZm _ ?_ ?_) ⟨d, hd, rfl⟩) hk, fun i j hij => by linarith [hc i j hij], ?_⟩
  · rw [det_conj]; exact (hU u hu).det
  · intro a b
    rw [aT_conj]
    rcases lt_trichotomy a b with hab | rfl | hab
    · refine ⟨(Real.exp (t b - t a), u.val a b), ⟨⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by linarith [hc a b hab.le])⟩,
        Or.inr (Or.inr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, ⟨u, hu, rfl⟩⟩⟩))⟩, rfl⟩
    · have h0 := hc a a le_rfl
      refine ⟨(1, 1), ⟨⟨zero_le_one, Real.one_le_exp (by linarith [h0])⟩, Or.inr (Or.inl rfl)⟩, ?_⟩
      show _ = eA (t a - t a) * u.val a a
      rw [sub_self, hU u hu a a le_rfl, one_apply_eq]; simp [eA]
    · refine ⟨(0, 0), ⟨⟨le_rfl, (Real.exp_pos _).le⟩, Or.inl rfl⟩, ?_⟩
      show _ = eA (t b - t a) * u.val a b
      rw [hU u hu a b hab.le, one_apply_ne (ne_of_gt hab)]; simp
  · rw [e]; group
end TwistedTraceFormula.C.Ch
