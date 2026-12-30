import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.WeakApproximation.CayleyCoordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ThetaMeasures.WeakApproximationDensity
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem map_alg_ev (w : Pl E) {ι : Type} (M : Matrix ι ι E) :
    (M.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).map (AutomorphicRepresentationsGL.ev w) = M.map (AdelicSymplecticBasics.toV w) :=
  Matrix.ext fun i j => AutomorphicRepresentationsGL.ev_alg w (M i j)
theorem det_ne_of_unit (G : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hG : G * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Gᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Pl E) : (G.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 := by
  have h1 : G * (HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Gᴴ * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, hermitianFormMatrix_mul_self]
  have h2 : G.map (AutomorphicRepresentationsGL.ev w) * (HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Gᴴ * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev w) = 1 := by
    rw [← Matrix.map_mul, h1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  exact Matrix.det_ne_zero_of_right_inverse h2
def localCayleyDiscrepancy (l : E) (G : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Pl E)
    (B : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv E w) :=
  (AutomorphicRepresentationsGL.ev w (algebraMap E _ l) • cayleyParam ((unitaryLieProjection (finiteAdeleHalf E) B).map (AutomorphicRepresentationsGL.ev w)))⁻¹ * G.map (AutomorphicRepresentationsGL.ev w)
def glW (l : E) (G : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Pl E)
    (B : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : GL (UnitaryLift.OddUnitaryIndex n) (Fv E w) :=
  if h : (localCayleyDiscrepancy l G w B).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1
theorem tendsto_localCayleyDiscrepancy_one (l : E) (hl : l * star l = 1) (G : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hG : G * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Gᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Pl E)
    (At : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hfix : unitaryLieProjection (finiteAdeleHalf E) At = At)
    (hd : (1 - At.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0)
    (he : cayleyParam (At.map (AutomorphicRepresentationsGL.ev w)) = AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • G.map (AutomorphicRepresentationsGL.ev w)) :
    Tendsto (localCayleyDiscrepancy l G w) (𝓝 At) (𝓝 1) ∧ ∀ᶠ B in 𝓝 At, (1 - (unitaryLieProjection (finiteAdeleHalf E) B).map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 := by
  have c1 : Continuous fun B => 1 - (unitaryLieProjection (finiteAdeleHalf E) B).map (AutomorphicRepresentationsGL.ev w) :=
    continuous_const.sub ((prj_cont (n := n) (E := E)).matrix_map (AutomorphicRepresentationsGL.ev_cont w))
  have h1 : Tendsto (fun B => 1 - (unitaryLieProjection (finiteAdeleHalf E) B).map (AutomorphicRepresentationsGL.ev w)) (𝓝 At) (𝓝 (1 - At.map (AutomorphicRepresentationsGL.ev w))) := by
    simpa only [hfix] using c1.tendsto At
  refine ⟨?_, ?_⟩
  · have h2 := tendsto_matrix_inv_of_det_ne_zero h1 hd
    have c3 : Continuous fun M : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv E w) =>
        AutomorphicRepresentationsGL.ev w (algebraMap E _ l) • (M + M - 1) := by
      have c : Continuous fun M : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv E w) => M := continuous_id
      exact ((c.add c).sub continuous_const).const_smul (AutomorphicRepresentationsGL.ev w (algebraMap E _ l))
    have h3 := (c3.tendsto (1 - At.map (AutomorphicRepresentationsGL.ev w))⁻¹).comp h2
    have hlim : AutomorphicRepresentationsGL.ev w (algebraMap E _ l) • ((1 - At.map (AutomorphicRepresentationsGL.ev w))⁻¹ + (1 - At.map (AutomorphicRepresentationsGL.ev w))⁻¹ - 1) =
        G.map (AutomorphicRepresentationsGL.ev w) := by
      have he' := he
      simp only [cayleyParam] at he'
      rw [he', smul_smul, ← map_mul, ← map_mul, hl, map_one, map_one, one_smul]
    rw [hlim] at h3
    have h4 := tendsto_matrix_inv_of_det_ne_zero h3 (det_ne_of_unit G hG w)
    have h5 := h4.mul_const (G.map (AutomorphicRepresentationsGL.ev w))
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_of_unit G hG w))] at h5
    refine h5.congr fun B => ?_
    simp only [localCayleyDiscrepancy, cayleyParam, Function.comp]
  · have hd' := ((continuous_id.matrix_det).tendsto _).comp h1
    exact hd'.eventually_ne hd
theorem exists_unitary_matrix_weak_approximation (S : Finset (Pl E)) (G : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hG : G * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Gᴴ = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (V : ∀ w : Pl E, Set (GL (UnitaryLift.OddUnitaryIndex n) (Fv E w))) (hV : ∀ w ∈ S, V w ∈ 𝓝 1) :
    ∃ C : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) E, C * HermitianFormMatrix₂ n E * Cᴴ = HermitianFormMatrix₂ n E ∧
      ∀ w ∈ S, ∀ x : GL (UnitaryLift.OddUnitaryIndex n) (Fv E w), x.val = (C.map (AdelicSymplecticBasics.toV w))⁻¹ * G.map (AutomorphicRepresentationsGL.ev w) → x ∈ V w := by
  obtain ⟨l, At, hl, hfix, hw⟩ := exists_At S G hG
  have hev : ∀ᶠ B in 𝓝 At, ∀ w ∈ S, (1 - (unitaryLieProjection (finiteAdeleHalf E) B).map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 ∧ (localCayleyDiscrepancy l G w B).det ≠ 0 ∧
      glW l G w B ∈ V w := by
    refine (Filter.eventually_all_finset S).2 fun w hwS => ?_
    obtain ⟨t1, t2⟩ := tendsto_localCayleyDiscrepancy_one l hl G hG w At hfix (hw w hwS).1 (hw w hwS).2
    have hdet : ∀ᶠ B in 𝓝 At, (localCayleyDiscrepancy l G w B).det ≠ 0 :=
      (((continuous_id.matrix_det).tendsto _).comp t1).eventually_ne (by simp)
    have hx : Tendsto (glW l G w) (𝓝 At) (𝓝 1) := by
      apply tendsto_generalLinear_of_tendsto_val₂
      refine t1.congr' ?_
      filter_upwards [hdet] with B hB
      simp only [glW, dif_pos hB]
      rfl
    filter_upwards [t2, hdet, hx.eventually (hV w hwS)] with B h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨t, ht, hto, hAt⟩ := eventually_nhds_iff.1 hev
  have hd : DenseRange fun q : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) E => q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => denseRange_algebraMap_finiteAdele₂
  obtain ⟨q, hq⟩ := hd.exists_mem_open hto ⟨At, hAt⟩
  have hP := ht _ hq
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · exact ⟨1, by simp, by simp⟩
  have hdq : (1 - unitaryLieProjection 2⁻¹ q).det ≠ 0 := by
    intro h0
    apply (hP w0 hw0).1
    rw [prj_map, map_alg_ev]
    change (1 - (AdelicSymplecticBasics.toV w0).mapMatrix (unitaryLieProjection 2⁻¹ q)).det = 0
    rw [← map_one ((AdelicSymplecticBasics.toV w0).mapMatrix), ← map_sub, ← RingHom.map_det, h0, map_zero]
  have hγ : (l • cayleyParam (unitaryLieProjection 2⁻¹ q)) * HermitianFormMatrix₂ n E * (l • cayleyParam (unitaryLieProjection 2⁻¹ q))ᴴ = HermitianFormMatrix₂ n E := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hl, one_smul, cayleyParam_unitaryLieProjection_unitary q hdq]
  refine ⟨l • cayleyParam (unitaryLieProjection 2⁻¹ q), hγ, fun w hwS x hx => ?_⟩
  obtain ⟨_, h2, h3⟩ := hP w hwS
  convert h3 using 1
  apply Units.ext
  simp only [glW, dif_pos h2]
  rw [hx]
  show _ = localCayleyDiscrepancy l G w (q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
  rw [localCayleyDiscrepancy, prj_map, map_alg_ev, matrix_map_smul_ringHom₉, cayleyParam_map₂, AutomorphicRepresentationsGL.ev_alg]
end ThetaMeasures.WeakApproximationDensity
