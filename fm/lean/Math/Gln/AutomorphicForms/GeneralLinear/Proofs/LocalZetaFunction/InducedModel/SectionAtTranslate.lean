import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.CellDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalModelSectionValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.LocalSectionOnCell (sectionMulLastRowEntry_on_cell mem_cell_of_sectionMulLastRowEntry_ne_zero)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (shiftD blockDiag_one₃ blockDiag_mul₄)
open GeneralLinearForms.Proofs₂.EisensteinSectionWellDefined (map_decomposition_element_eq)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (logDet_localEmbed)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

def c0 (v : Pl k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + 1) 1 → EE k) → ℝ) (θn : (Ad k)ˣ →* ℂ) (z : ℂ) (D : BigCellDecomposition₂ k i 1) : ℂ :=
  exp ((lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * θn (GeneralLinearGroup.det D.d) *
    ((if ∀ u ∈ S, u ≠ v → ∀ p, ‖pv u (D.x p)‖ ≤ ‖pv u M.val‖ then b fun p => pinf (D.x p) else 0 : ℝ) : ℂ)

theorem eq_dia_one_det₂ {R : Type} [CommRing R] (d : GL (Fin 1) R) : d = blockScalarDiagonal 1 (GeneralLinearGroup.det d) := by
  apply Units.ext; ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha; subst hb
  simp [blockScalarDiagonal]

theorem rho_replaceComponent (B : AdeleComponentProperties k) (S : Finset (Pl k)) (hv : v ∈ S) (M : (Ad k)ˣ) (b : (Blk (i + 1) 1 → EE k) → ℝ) (x : Blk (i + 1) 1 → Ad k) x₁
    (hx : ∀ p, ‖x₁ p‖ ≤ ‖pv v M.val‖) : rho S M b (rp v x x₁) =
      if ∀ u ∈ S, u ≠ v → ∀ p, ‖pv u (x p)‖ ≤ ‖pv u M.val‖ then b fun p => pinf (x p) else 0 := by
  unfold rho
  have e1 : (fun p => pinf (rp v x x₁ p)) = fun p => pinf (x p) := infComponent_replaceComponent B x x₁
  rw [e1]
  refine if_congr ⟨fun h u hu huv p => ?_, fun h u hu p => ?_⟩ rfl rfl
  · rw [← show pv u (rp v x x₁ p) = pv u (x p) from congrFun (component_replaceComponent_of_ne B x x₁ u huv) p]; exact h u hu p
  · by_cases huv : u = v
    · subst huv; rw [show pv u (rp u x x₁ p) = x₁ p from congrFun (component_replaceComponent_self B x x₁) p]; exact hx p
    · rw [show pv u (rp v x x₁ p) = pv u (x p) from congrFun (component_replaceComponent_of_ne B x x₁ u huv) p]; exact h u hu huv p

theorem val1 (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hF : EisensteinSums.BigCellSectionWellDefined) (S : Finset (Pl k)) (hv : v ∈ S) M b (Φ : G k i → ℂ) (θn : (Ad k)ˣ →* ℂ) (z : ℂ)
    (hS : SecD S M b Φ (th1 θn)) (ξn : (v.adicCompletion k)ˣ →* ℂ) (hξ : ∀ t, ξn t = cu θn v t) (D : BigCellDecomposition₂ k i 1) (h0 : D.IsAdaptedToPlaces S)
    (y : GL (Fin (i + 1)) (v.adicCompletion k)) u₁ (a₁ : GL (Fin i) (v.adicCompletion k)) (d₁ : GL (Fin 1) (v.adicCompletion k)) x₁
    (e : wb i 1 * uni (pv v ∘ D.x) * y = uni (i := i) u₁ * bl a₁ d₁ * wb i 1 * uni (i := 1) x₁) (hx : ∀ p, ‖x₁ p‖ ≤ ‖pv v M.val‖) :
    sec S M b Φ (th1 θn) z (D.el * finitePlaceEmbedding v y) = c0 v S M b θn z D *
      (ξn (GeneralLinearGroup.det d₁) * exp ((Real.log ‖a₁.val.det‖ - i * Real.log ‖d₁.val.det‖) / 2 - z * Real.log ‖d₁.val.det‖)) * Φ (D.a * finitePlaceEmbedding v a₁) := by
  obtain ⟨u', h⟩ := move hb hc S hv D h0 y u₁ a₁ d₁ x₁ e
  have ok : (⟨u', D.a * finitePlaceEmbedding v a₁, D.d * finitePlaceEmbedding v d₁, rp v D.x x₁, D.κ⟩ : BigCellDecomposition₂ k i 1).IsAdaptedToPlaces S :=
    ⟨fun w hw p => by
      have hwv : w ≠ v := fun h => hw (h ▸ hv)
      rw [show pv w (rp v D.x x₁ p) = pv w (D.x p) from congrFun (component_replaceComponent_of_ne (hb k) D.x x₁ w hwv) p]; exact h0.1 w hw p, h0.2⟩
  rw [h, hF k i 1 S M b Φ (th1 θn) z hS _ ok]
  unfold BigCellDecomposition₂.vl c0
  simp only
  rw [rho_replaceComponent (hb k) S hv M b D.x x₁ hx, logNormDet_mul₄ hl, logNormDet_mul₄ hl, logDet_localEmbed hc hl, logDet_localEmbed hc hl]
  have t1 : th1 θn (D.d * finitePlaceEmbedding v d₁) = θn (GeneralLinearGroup.det D.d) * ξn (GeneralLinearGroup.det d₁) := by
    unfold th1
    rw [map_mul, map_mul, hξ, cu, ← eq_dia_one_det₂ d₁]
  rw [t1]
  have t2 : exp ((((1 : ℕ) : ℂ) * ((lnd D.a + Real.log ‖a₁.val.det‖ : ℝ) : ℂ) - i * ((lnd D.d + Real.log ‖d₁.val.det‖ : ℝ) : ℂ)) / 2 - z * ((lnd D.d + Real.log ‖d₁.val.det‖ : ℝ) : ℂ)) =
      exp ((lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * exp ((Real.log ‖a₁.val.det‖ - i * Real.log ‖d₁.val.det‖) / 2 - z * Real.log ‖d₁.val.det‖) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [t2]; ring

theorem section_translate_eq_zero_of_not_cell (S : Finset (Pl k)) (hv : v ∈ S) M b (Φ : G k i → ℂ) (Φ' : G k 1 → ℂ) (z : ℂ) (hc : St_cmp) (D : BigCellDecomposition₂ k i 1) (h0 : D.IsAdaptedToPlaces S)
    (y : GL (Fin (i + 1)) (v.adicCompletion k)) (hg : ¬ MemCongruenceCell (pv v M.val) (wb i 1 * uni (pv v ∘ D.x) * y)) :
    sec S M b Φ Φ' z (D.el * finitePlaceEmbedding v y) = 0 := by
  by_contra h
  unfold sec at h
  by_cases hE : ∃ D' : BigCellDecomposition₂ k i 1, D'.IsAdaptedToPlaces S ∧ D'.el = D.el * finitePlaceEmbedding v y
  swap; · rw [dif_neg hE] at h; exact h rfl
  rw [dif_pos hE] at h
  obtain ⟨ok, e⟩ := hE.choose_spec
  set D' := hE.choose
  have hr : rho S M b D'.x ≠ 0 := fun h' => h (by unfold BigCellDecomposition₂.vl; rw [h']; simp)
  have hx : ∀ u ∈ S, ∀ p, ‖pv u (D'.x p)‖ ≤ ‖pv u M.val‖ := by
    by_contra hn; exact hr (by unfold rho; rw [if_neg hn])
  have e2 := congrArg (gv v) e
  rw [map_mul, ((hc k (i + 1)).jF v y).2.1] at e2
  have m1 : gv v D'.el = _ := map_decomposition_element_eq (pv v) D'
  have m2 : gv v D.el = _ := map_decomposition_element_eq (pv v) D
  rw [m1, m2] at e2
  have k1 : GeneralLinearGroup.map (pv v) D'.κ = 1 := ok.2.2.1 v hv
  have k2 : GeneralLinearGroup.map (pv v) D.κ = 1 := h0.2.2.1 v hv
  rw [k1, k2, mul_one, mul_one] at e2
  refine hg (gc_left (pv v ∘ D.u) (GeneralLinearGroup.map (pv v) D.a) (GeneralLinearGroup.map (pv v) D.d) ⟨GeneralLinearGroup.map (pv v) D'.a, GeneralLinearGroup.map (pv v) D'.d, pv v ∘ D'.u, pv v ∘ D'.x, ?_, hx v hv⟩)
  rw [e2]; simp only [mul_assoc]

theorem key (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hU : EisensteinSums.BigCellFactorsUnique) (hF : EisensteinSums.BigCellSectionWellDefined) (S : Finset (Pl k)) (hv : v ∈ S) M b (Φ : G k i → ℂ) (θn : (Ad k)ˣ →* ℂ) (z : ℂ)
    (hS : SecD S M b Φ (th1 θn)) (ξn : (v.adicCompletion k)ˣ →* ℂ) (hξ : ∀ t, ξn t = cu θn v t) (F : GL (Fin i) (v.adicCompletion k) → ℂ) (D : BigCellDecomposition₂ k i 1) (h0 : D.IsAdaptedToPlaces S)
    (y : GL (Fin (i + 1)) (v.adicCompletion k)) : ∃ (e : ℂ) (α : GL (Fin i) (v.adicCompletion k)),
      (∀ a : GL (Fin i) (v.adicCompletion k), sectionMulLastRowEntry v i F z (pv v M.val) ξn (bl a 1 * (wb i 1 * uni (pv v ∘ D.x)) * y) = exp (Real.log ‖a.val.det‖ / 2) * e * F (a * α)) ∧
      sec S M b Φ (th1 θn) z (D.el * finitePlaceEmbedding v y) = c0 v S M b θn z D * e * Φ (D.a * finitePlaceEmbedding v α) := by
  by_cases hg : MemCongruenceCell (pv v M.val) (wb i 1 * uni (pv v ∘ D.x) * y)
  · obtain ⟨a₁, d₁, u₁, x₁, e, hx⟩ := hg
    exact ⟨_, a₁, fun a => by rw [mul_assoc, e]; exact sectionMulLastRowEntry_block_mul_cell hU F z _ ξn u₁ a₁ d₁ x₁ hx a,
      val1 hb hc hl hF S hv M b Φ θn z hS ξn hξ D h0 y u₁ a₁ d₁ x₁ e hx⟩
  · exact ⟨0, 1, fun a => by rw [mul_assoc, sectionMulLastRowEntry_eq_zero_of_not_cell F z _ ξn _ hg a]; simp, by rw [section_translate_eq_zero_of_not_cell S hv M b Φ _ z hc D h0 y hg]; simp⟩

end GeneralLinearForms.Proofs₂.LocalModelSectionValue
