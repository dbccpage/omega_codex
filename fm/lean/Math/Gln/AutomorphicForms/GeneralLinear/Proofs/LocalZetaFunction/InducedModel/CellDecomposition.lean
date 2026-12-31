import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.LocalSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalModelSectionValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.LocalSectionOnCell (sectionMulLastRowEntry_on_cell mem_cell_of_sectionMulLastRowEntry_ne_zero)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (shiftD blockDiag_one₃ blockDiag_mul₄)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

def MemCongruenceCell (t : v.adicCompletion k) (g : GL (Fin (i + 1)) (v.adicCompletion k)) : Prop :=
  ∃ (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)), ∃ u x',
    g = uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x' ∧ ∀ p, ‖x' p‖ ≤ ‖t‖

theorem gc_left {t : v.adicCompletion k} {g : GL (Fin (i + 1)) (v.adicCompletion k)} u₀ (a₀ : GL (Fin i) (v.adicCompletion k))
    (d₀ : GL (Fin 1) (v.adicCompletion k)) (h : MemCongruenceCell t (uni (i := i) u₀ * bl a₀ d₀ * g)) : MemCongruenceCell t g := by
  obtain ⟨a, d, u, x', e, hx⟩ := h
  obtain ⟨w, hw⟩ := par_inv u₀ a₀ d₀
  obtain ⟨w', hw'⟩ := par_mul w u a₀⁻¹ a d₀⁻¹ d
  refine ⟨a₀⁻¹ * a, d₀⁻¹ * d, w', x', ?_, hx⟩
  rw [← hw', ← hw, mul_assoc, mul_assoc, ← mul_assoc (uni u * bl a d), ← e]
  group

theorem sectionMulLastRowEntry_block_mul_cell (hU : EisensteinSums.BigCellFactorsUnique) (F : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) (ξn : (v.adicCompletion k)ˣ →* ℂ) u₁
    (a₁ : GL (Fin i) (v.adicCompletion k)) (d₁ : GL (Fin 1) (v.adicCompletion k)) x₁ (hx : ∀ p, ‖x₁ p‖ ≤ ‖t‖) (a : GL (Fin i) (v.adicCompletion k)) :
    sectionMulLastRowEntry v i F z t ξn (bl a 1 * (uni (i := i) u₁ * bl a₁ d₁ * wb i 1 * uni (i := 1) x₁)) = exp (Real.log ‖a.val.det‖ / 2) *
      (ξn (GeneralLinearGroup.det d₁) * exp ((Real.log ‖a₁.val.det‖ - i * Real.log ‖d₁.val.det‖) / 2 - z * Real.log ‖d₁.val.det‖)) * F (a * a₁) := by
  obtain ⟨w, hw⟩ := par_mul (0 : Blk (i + 1) i → v.adicCompletion k) u₁ a a₁ 1 d₁
  rw [unipotentBlock_zero, one_mul, one_mul] at hw
  have e : bl a 1 * (uni (i := i) u₁ * bl a₁ d₁ * wb i 1 * uni (i := 1) x₁) = uni (i := i) w * bl (a * a₁) d₁ * wb i 1 * uni (i := 1) x₁ := by
    rw [← hw]; group
  rw [e, sectionMulLastRowEntry_on_cell hU F z t ξn w _ d₁ x₁ hx, Units.val_mul, det_mul, norm_mul,
    Real.log_mul (show ‖a.val.det‖ ≠ 0 from norm_ne_zero_iff.2 (GeneralLinearGroup.det a).ne_zero) (show ‖a₁.val.det‖ ≠ 0 from norm_ne_zero_iff.2 (GeneralLinearGroup.det a₁).ne_zero)]
  have : exp (((Real.log ‖a.val.det‖ + Real.log ‖a₁.val.det‖ : ℝ) - i * Real.log ‖d₁.val.det‖) / 2 - z * Real.log ‖d₁.val.det‖) =
      exp (Real.log ‖a.val.det‖ / 2) * exp ((Real.log ‖a₁.val.det‖ - i * Real.log ‖d₁.val.det‖) / 2 - z * Real.log ‖d₁.val.det‖) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [this]; ring

theorem sectionMulLastRowEntry_eq_zero_of_not_cell (F : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) (ξn : (v.adicCompletion k)ˣ →* ℂ) g (hg : ¬ MemCongruenceCell t g)
    (a : GL (Fin i) (v.adicCompletion k)) : sectionMulLastRowEntry v i F z t ξn (bl a 1 * g) = 0 := by
  by_contra h
  have h2 : MemCongruenceCell t (uni (i := i) (0 : Blk (i + 1) i → v.adicCompletion k) * bl a 1 * g) := by
    rw [unipotentBlock_zero, one_mul]; exact mem_cell_of_sectionMulLastRowEntry_ne_zero F z t ξn _ h
  exact hg (gc_left _ _ _ h2)

theorem gi_uni {n j : ℕ} (x : Blk n j → Ad k) : glInfiniteComponent (uni x : G k n) = uni (pinf ∘ x) := map_uni _ _
theorem component_unipotentBlock {n j : ℕ} (w : Pl k) (x : Blk n j → Ad k) : gv w (uni x : G k n) = uni (pv w ∘ x) := map_uni _ _
theorem infComponent_blockDiagonal {l : ℕ} (a : G k i) (d : G k l) : glInfiniteComponent (bl a d) = bl (glInfiniteComponent a) (glInfiniteComponent d) := map_blockDiag₂ _ _ _
theorem component_blockDiagonal {l : ℕ} (w : Pl k) (a : G k i) (d : G k l) : gv w (bl a d) = bl (gv w a) (gv w d) := map_blockDiag₂ _ _ _
theorem infComponent_blockPermutation {l : ℕ} : glInfiniteComponent (wb i l : G k (i + l)) = wb i l := map_blockWeyl _
theorem component_blockPermutation {l : ℕ} (w : Pl k) : gv w (wb i l : G k (i + l)) = wb i l := map_blockWeyl _

theorem comm1 (hc : St_cmp) (S : Finset (Pl k)) (hv : v ∈ S) (D : BigCellDecomposition₂ k i 1) (h0 : D.IsAdaptedToPlaces S) (y : GL (Fin (i + 1)) (v.adicCompletion k)) :
    D.κ * finitePlaceEmbedding v y = finitePlaceEmbedding v y * D.κ := by
  refine (hc k (i + 1)).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, ((hc k (i + 1)).jF v y).1, h0.2.1]
  · rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [h0.2.2.1 w hv, one_mul, mul_one]
    · rw [((hc k (i + 1)).jF v y).2.2 w hw, one_mul, mul_one]

def rp (v : Pl k) {J : Type} (x : J → Ad k) (x₁ : J → v.adicCompletion k) : J → Ad k := fun p => x p - ev v (pv v (x p)) + ev v (x₁ p)
theorem infComponent_replaceComponent (B : AdeleComponentProperties k) {J : Type} (x : J → Ad k) (x₁ : J → v.adicCompletion k) : pinf ∘ rp v x x₁ = pinf ∘ x := funext fun p => by
  simp [rp, (B.ev v _).1]
theorem component_replaceComponent_self (B : AdeleComponentProperties k) {J : Type} (x : J → Ad k) (x₁ : J → v.adicCompletion k) : pv v ∘ rp v x x₁ = x₁ := funext fun p => by
  simp [rp, (B.ev v _).2.1]
theorem component_replaceComponent_of_ne (B : AdeleComponentProperties k) {J : Type} (x : J → Ad k) (x₁ : J → v.adicCompletion k) (w : Pl k) (hw : w ≠ v) : pv w ∘ rp v x x₁ = pv w ∘ x := funext fun p => by
  simp [rp, (B.ev v _).2.2 w hw]

theorem mv2 (hb : St_bas) (hc : St_cmp) (x : Blk (i + 1) 1 → Ad k) (y : GL (Fin (i + 1)) (v.adicCompletion k))
    u₁ (a₁ : GL (Fin i) (v.adicCompletion k)) (d₁ : GL (Fin 1) (v.adicCompletion k)) x₁
    (e : wb i 1 * uni (pv v ∘ x) * y = uni (i := i) u₁ * bl a₁ d₁ * wb i 1 * uni (i := 1) x₁) :
    wb i 1 * uni x * finitePlaceEmbedding v y = uni (i := i) (rp v 0 u₁) * bl (finitePlaceEmbedding v a₁) (finitePlaceEmbedding v d₁) * wb i 1 * uni (i := 1) (rp v x x₁) := by
  have B := hb k
  refine (hc k (i + 1)).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, map_mul, map_mul, map_mul, gi_uni, gi_uni, gi_uni, infComponent_blockDiagonal, infComponent_blockPermutation, ((hc k (i + 1)).jF v y).1, ((hc k i).jF v a₁).1,
      ((hc k 1).jF v d₁).1, blockDiag_one₃, mul_one, mul_one, infComponent_replaceComponent B, infComponent_replaceComponent B]
    have z1 : (pinf ∘ (0 : Blk (i + 1) i → Ad k)) = 0 := funext fun p => map_zero _
    rw [z1, unipotentBlock_zero, one_mul]
  · by_cases hw : w = v
    · subst hw
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, component_unipotentBlock, component_unipotentBlock, component_unipotentBlock, component_blockDiagonal, component_blockPermutation, ((hc k (i + 1)).jF w y).2.1, ((hc k i).jF w a₁).2.1,
        ((hc k 1).jF w d₁).2.1, component_replaceComponent_self B, component_replaceComponent_self B, e]
    · rw [map_mul, map_mul, map_mul, map_mul, map_mul, component_unipotentBlock, component_unipotentBlock, component_unipotentBlock, component_blockDiagonal, component_blockPermutation, ((hc k (i + 1)).jF v y).2.2 w hw, ((hc k i).jF v a₁).2.2 w hw,
        ((hc k 1).jF v d₁).2.2 w hw, blockDiag_one₃, mul_one, mul_one, component_replaceComponent_of_ne B _ _ w hw, component_replaceComponent_of_ne B _ _ w hw]
      have z1 : (pv w ∘ (0 : Blk (i + 1) i → Ad k)) = 0 := funext fun p => map_zero _
      rw [z1, unipotentBlock_zero, one_mul]

theorem move (hb : St_bas) (hc : St_cmp) (S : Finset (Pl k)) (hv : v ∈ S) (D : BigCellDecomposition₂ k i 1) (h0 : D.IsAdaptedToPlaces S) (y : GL (Fin (i + 1)) (v.adicCompletion k))
    u₁ (a₁ : GL (Fin i) (v.adicCompletion k)) (d₁ : GL (Fin 1) (v.adicCompletion k)) x₁
    (e : wb i 1 * uni (pv v ∘ D.x) * y = uni (i := i) u₁ * bl a₁ d₁ * wb i 1 * uni (i := 1) x₁) :
    ∃ u', D.el * finitePlaceEmbedding v y = (⟨u', D.a * finitePlaceEmbedding v a₁, D.d * finitePlaceEmbedding v d₁, rp v D.x x₁, D.κ⟩ : BigCellDecomposition₂ k i 1).el := by
  obtain ⟨u', h⟩ := shiftD (⟨rp v 0 u₁, finitePlaceEmbedding v a₁, finitePlaceEmbedding v d₁, rp v D.x x₁, D.κ⟩ : BigCellDecomposition₂ k i 1) D.u D.a D.d
  refine ⟨u', Eq.trans ?_ h⟩
  show uni D.u * bl D.a D.d * wb i 1 * uni D.x * D.κ * finitePlaceEmbedding v y =
    uni D.u * bl D.a D.d * (uni (i := i) (rp v 0 u₁) * bl (finitePlaceEmbedding v a₁) (finitePlaceEmbedding v d₁) * wb i 1 * uni (i := 1) (rp v D.x x₁) * D.κ)
  rw [← mv2 hb hc D.x y u₁ a₁ d₁ x₁ e, mul_assoc _ D.κ, comm1 hc S hv D h0 y]
  simp only [mul_assoc]

end GeneralLinearForms.Proofs₂.LocalModelSectionValue
