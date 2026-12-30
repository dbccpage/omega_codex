import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.BlockCriterion
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.GluingDecompositions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (shiftD blockDiag_one₃)
open GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation (decomposition_element_eq_of_components archComponent_decomposition_element localComponent_decomposition_element archComponent_blockUnipotent localComponent_blockUnipotent)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

def ReplaceArchimedeanData (D : BigCellDecomposition₂ k i l) (u' : Blk (i + l) i → EE k) (a' : GL (Fin i) (EE k)) (d' : GL (Fin l) (EE k)) (x' : Blk (i + l) l → EE k) : BigCellDecomposition₂ k i l :=
  ⟨fun p => infiniteInclusion (u' p), jE a', jE d', fun p => infiniteInclusion (x' p) + (D.x p - infiniteInclusion (pinf (D.x p))), D.κ⟩
theorem el_Dy_eq_wb_mul_uni_mul_jE (hb : St_bas) (hc : St_cmp) (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) (oD : D.IsAdaptedToPlaces S) (y : GL (Fin (i + l)) (EE k)) (u' : Blk (i + l) i → EE k) (a' : GL (Fin i) (EE k)) (d' : GL (Fin l) (EE k)) (x' : Blk (i + l) l → EE k)
    (h : wb i l * uni (pinf ∘ D.x) * y = uni u' * bl a' d' * wb i l * uni x') : (ReplaceArchimedeanData D u' a' d' x').el = wb i l * uni D.x * D.κ * jE y := by
  have B := hb k
  refine decomposition_element_eq_of_components hc _ _ ?_ fun v => ?_
  · have x1 : pinf ∘ (ReplaceArchimedeanData D u' a' d' x').u = u' := by funext p; exact (B.infiniteEmbeddingComponents _).1
    have x2 : pinf ∘ (ReplaceArchimedeanData D u' a' d' x').x = x' := by
      funext p; show pinf (infiniteInclusion (x' p) + (D.x p - infiniteInclusion (pinf (D.x p)))) = _
      rw [map_add, map_sub, (B.infiniteEmbeddingComponents _).1, (B.infiniteEmbeddingComponents _).1, sub_self, add_zero]
    have x3 : glInfiniteComponent (ReplaceArchimedeanData D u' a' d' x').a = a' := ((hc k i).jE _).1
    have x4 : glInfiniteComponent (ReplaceArchimedeanData D u' a' d' x').d = d' := ((hc k l).jE _).1
    have x5 : glInfiniteComponent (ReplaceArchimedeanData D u' a' d' x').κ = 1 := oD.2.1
    have x6 : glInfiniteComponent (wb i l : G k (i + l)) = wb i l := map_blockWeyl pinf
    rw [x1, x2, x3, x4, x5, mul_one, ← h, map_mul, map_mul, map_mul, archComponent_blockUnipotent, oD.2.1, ((hc k _).jE y).1, mul_one, x6]
  · have x1 : pv v ∘ (ReplaceArchimedeanData D u' a' d' x').u = 0 := by funext p; exact (B.infiniteEmbeddingComponents _).2 v
    have x2 : pv v ∘ (ReplaceArchimedeanData D u' a' d' x').x = pv v ∘ D.x := by
      funext p; show pv v (infiniteInclusion (x' p) + (D.x p - infiniteInclusion (pinf (D.x p)))) = _
      rw [map_add, map_sub, (B.infiniteEmbeddingComponents _).2 v, (B.infiniteEmbeddingComponents _).2 v, sub_zero, zero_add]; rfl
    have x3 : gv v (ReplaceArchimedeanData D u' a' d' x').a = 1 := ((hc k i).jE _).2 v
    have x4 : gv v (ReplaceArchimedeanData D u' a' d' x').d = 1 := ((hc k l).jE _).2 v
    have x5 : gv v (ReplaceArchimedeanData D u' a' d' x').κ = gv v D.κ := rfl
    have x6 : gv v (wb i l : G k (i + l)) = wb i l := map_blockWeyl (pv v)
    rw [x1, x2, x3, x4, x5, unipotentBlock_zero, blockDiag_one₃, map_mul, map_mul, map_mul, localComponent_blockUnipotent, ((hc k _).jE y).2 v, x6]; simp

theorem at_y (hb : St_bas) (hc : St_cmp) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ') (D : BigCellDecomposition₂ k i l) (oD : D.IsAdaptedToPlaces S) (y : GL (Fin (i + l)) (EE k))
    (u' : Blk (i + l) i → EE k) (a' : GL (Fin i) (EE k)) (d' : GL (Fin l) (EE k)) (x' : Blk (i + l) l → EE k) (h : wb i l * uni (pinf ∘ D.x) * y = uni u' * bl a' d' * wb i l * uni x') :
    sec S M b Φ Φ' z (D.el * jE y) = exp (((l : ℂ) * lnd (D.a * jE a') - i * lnd (D.d * jE d')) / 2 - z * lnd (D.d * jE d')) * Φ (D.a * jE a') * Φ' (D.d * jE d') *
      ((if ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖ then b x' else 0 : ℝ) : ℂ) := by
  have B := hb k
  obtain ⟨u₁, e⟩ := shiftD (ReplaceArchimedeanData D u' a' d' x') D.u D.a D.d
  have e0 : D.el * jE y = uni D.u * bl D.a D.d * (ReplaceArchimedeanData D u' a' d' x').el := by
    rw [el_Dy_eq_wb_mul_uni_mul_jE hb hc S D oD y u' a' d' x' h]; unfold BigCellDecomposition₂.el; simp only [mul_assoc]
  have o : BigCellDecomposition₂.IsAdaptedToPlaces S (⟨u₁, D.a * (ReplaceArchimedeanData D u' a' d' x').a, D.d * (ReplaceArchimedeanData D u' a' d' x').d, (ReplaceArchimedeanData D u' a' d' x').x, (ReplaceArchimedeanData D u' a' d' x').κ⟩ : BigCellDecomposition₂ k i l) :=
    ⟨fun v hv p => by
      show pv v (infiniteInclusion (x' p) + (D.x p - infiniteInclusion (pinf (D.x p)))) = 0
      rw [map_add, map_sub, (B.infiniteEmbeddingComponents _).2 v, (B.infiniteEmbeddingComponents _).2 v, oD.1 v hv p]; simp, oD.2.1, oD.2.2.1, oD.2.2.2⟩
  rw [e0, e, hF k i l S M b Φ Φ' z hS _ o]
  unfold BigCellDecomposition₂.vl rho
  have c2 : (∀ v ∈ S, ∀ p, ‖pv v ((ReplaceArchimedeanData D u' a' d' x').x p)‖ ≤ ‖pv v M.val‖) ↔ ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖ := by
    have : ∀ v p, pv v ((ReplaceArchimedeanData D u' a' d' x').x p) = pv v (D.x p) := fun v p => by
      show pv v (infiniteInclusion (x' p) + (D.x p - infiniteInclusion (pinf (D.x p)))) = _
      rw [map_add, map_sub, (B.infiniteEmbeddingComponents _).2 v, (B.infiniteEmbeddingComponents _).2 v, sub_zero, zero_add]
    simp only [this]
  have c3 : (fun p => pinf ((ReplaceArchimedeanData D u' a' d' x').x p)) = x' := by
    funext p; show pinf (infiniteInclusion (x' p) + (D.x p - infiniteInclusion (pinf (D.x p)))) = _
    rw [map_add, map_sub, (B.infiniteEmbeddingComponents _).1, (B.infiniteEmbeddingComponents _).1, sub_self, add_zero]
  simp only
  rw [if_congr c2 rfl rfl, c3]; rfl

theorem in_cell (hc : St_cmp) (S : Finset (Pl k)) (D D'' : BigCellDecomposition₂ k i l) (oD : D.IsAdaptedToPlaces S) (o'' : D''.IsAdaptedToPlaces S) (y : GL (Fin (i + l)) (EE k)) (h : D''.el = D.el * jE y) : IsUnit (mC (wb i l * uni (pinf ∘ D.x) * y : GL (Fin (i + l)) (EE k)).val) := by
  have h1 := congrArg glInfiniteComponent h
  rw [map_mul, archComponent_decomposition_element, archComponent_decomposition_element, oD.2.1, o''.2.1, mul_one, mul_one, ((hc k _).jE y).1] at h1
  obtain ⟨w, hw⟩ := par_inv (pinf ∘ D.u) (glInfiniteComponent D.a) (glInfiniteComponent D.d)
  obtain ⟨w', hw'⟩ := par_mul w (pinf ∘ D''.u) (glInfiniteComponent D.a)⁻¹ (glInfiniteComponent D''.a) (glInfiniteComponent D.d)⁻¹ (glInfiniteComponent D''.d)
  rw [← cell_iff]
  refine ⟨w', (glInfiniteComponent D.a)⁻¹ * glInfiniteComponent D''.a, (glInfiniteComponent D.d)⁻¹ * glInfiniteComponent D''.d, pinf ∘ D''.x, ?_⟩
  rw [← hw', ← hw]
  calc wb i l * uni (pinf ∘ D.x) * y = (uni (pinf ∘ D.u) * bl (glInfiniteComponent D.a) (glInfiniteComponent D.d))⁻¹ * (uni (pinf ∘ D.u) * bl (glInfiniteComponent D.a) (glInfiniteComponent D.d) * wb i l * uni (pinf ∘ D.x) * y) := by group
    _ = _ := by rw [← h1]; group

end GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
