import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.DominatedSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}

theorem placeComponent_finitePart (hb : St_bas) (ξ : Blk (i + l) l → k) (v : Pl k) (p) : pv v (fin ξ p) = pv v (algebraMap k (Ad k) (ξ p)) := by
  simp only [fin, map_sub, ((hb k).infiniteEmbeddingComponents _).2 v, sub_zero]
theorem pinf_fin_eq_zero (hb : St_bas) (ξ : Blk (i + l) l → k) (p) : pinf (fin ξ p) = 0 := by
  simp only [fin, map_sub, ((hb k).infiniteEmbeddingComponents _).1, sub_self]
theorem map_det {R' : Type} [CommRing R'] (f : Ad k →+* R') (d : G k l) : f (GeneralLinearGroup.det d).val = (GeneralLinearGroup.map f d).val.det := by
  show f d.val.det = (f.mapMatrix d.val).det
  rw [RingHom.map_det]
theorem map_bigCell_decomposition_eq {R' : Type} [CommRing R'] (f : Ad k →+* R') (D : BigCellDecomposition₂ k i l) (X : Blk (i + l) l → Ad k) (he : D.el = wb i l * uni X * 1) :
    uni (f ∘ D.u) * bl (GeneralLinearGroup.map f D.a) (GeneralLinearGroup.map f D.d) * wb i l * uni (f ∘ D.x) * GeneralLinearGroup.map f D.κ = wb i l * uni (f ∘ X) := by
  have := congrArg (GeneralLinearGroup.map f) he
  simpa only [BigCellDecomposition₂.el, map_mul, map_uni, map_blockDiagonal₃, map_blockWeylElement, map_one, mul_one] using this
theorem map_bigCell_components_trivial (hU : BigCellFactorsUnique) {R' : Type} [CommRing R'] (f : Ad k →+* R') (D : BigCellDecomposition₂ k i l) (X : Blk (i + l) l → Ad k) (he : D.el = wb i l * uni X * 1)
    (hk : GeneralLinearGroup.map f D.κ = 1) : GeneralLinearGroup.map f D.d = 1 ∧ f ∘ D.x = f ∘ X := by
  have h := map_bigCell_decomposition_eq f D X he
  rw [hk, mul_one] at h
  have h1 : wb i l * uni (f ∘ X) = uni (0 : Blk (i + l) i → R') * bl 1 1 * wb i l * uni (f ∘ X) := by simp [blockUnipotent_zero₆, blockDiag_one_one]
  obtain ⟨-, -, h3, h4⟩ := hU _ i l _ _ _ _ _ _ _ _ (h.trans h1)
  exact ⟨h3, h4⟩

theorem key (hmin : EisensteinSums.St_min) (hb : St_bas) (hc : St_cmp) (hU : BigCellFactorsUnique) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (hlt : ∀ v ∈ S, ‖pv v M.val‖ < 1)
    (ξ : Blk (i + l) l → k) (D : BigCellDecomposition₂ k i l) (hD : D.IsAdaptedToPlaces S) (he : D.el = wb i l * uni (fin ξ) * 1) (hr : rho S M b D.x ≠ 0) :
    pinf (GeneralLinearGroup.det D.d).val = 1 ∧ (∀ v, 1 ≤ ‖pv v (GeneralLinearGroup.det D.d).val‖) ∧
    (∀ v p, ‖pv v (algebraMap k (Ad k) (ξ p))‖ ≤ ‖pv v (GeneralLinearGroup.det D.d).val‖) ∧ ∀ v ∈ S, ∀ p, ‖pv v (algebraMap k (Ad k) (ξ p))‖ ≤ ‖pv v M.val‖ := by
  have hS : ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖ := by
    by_contra h; exact hr (if_neg h)
  have hS1 : ∀ v ∈ S, ‖pv v (GeneralLinearGroup.det D.d).val‖ = 1 ∧ ∀ p, ‖pv v (algebraMap k (Ad k) (ξ p))‖ ≤ ‖pv v M.val‖ := by
    intro v hv
    obtain ⟨h1, h2⟩ := map_bigCell_components_trivial hU (pv v) D _ he (hD.2.2.1 v hv)
    refine ⟨by rw [map_det, h1]; simp, fun p => ?_⟩
    rw [← placeComponent_finitePart hb, ← show (pv v ∘ D.x) p = pv v (fin ξ p) from congrFun h2 p]
    exact hS v hv p
  have hN : ∀ v ∉ S, 1 ≤ ‖pv v (GeneralLinearGroup.det D.d).val‖ ∧ ∀ p, ‖pv v (algebraMap k (Ad k) (ξ p))‖ ≤ ‖pv v (GeneralLinearGroup.det D.d).val‖ := by
    intro v hv
    have h := map_bigCell_decomposition_eq (pv v) D _ he
    have hx : pv v ∘ D.x = 0 := funext fun p => hD.1 v hv p
    rw [hx] at h
    have := loc_off hmin hb v _ _ _ _ (fun r c => (((hc k _).ko v _).1 (hD.2.2.2 v) r c).1) _ h
    rw [map_det]
    exact ⟨this.1, fun p => by rw [← placeComponent_finitePart hb]; exact this.2 p⟩
  refine ⟨?_, fun v => ?_, fun v p => ?_, fun v hv => (hS1 v hv).2⟩
  · rw [map_det, (map_bigCell_components_trivial hU pinf D _ he hD.2.1).1]; simp
  · by_cases hv : v ∈ S
    · exact (hS1 v hv).1.ge
    · exact (hN v hv).1
  · by_cases hv : v ∈ S
    · rw [(hS1 v hv).1]; exact ((hS1 v hv).2 p).trans (hlt v hv).le
    · exact (hN v hv).2 p

end GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
