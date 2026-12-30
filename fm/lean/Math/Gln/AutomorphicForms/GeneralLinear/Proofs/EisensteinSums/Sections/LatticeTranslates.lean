import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.WellDefined
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.UnipotentColumns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.EisensteinSectionWellDefined (map_decomposition_element_eq)
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_add)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem decomposition_element_eq_of_components (hc : St_cmp) (D : BigCellDecomposition₂ k i l) (h : G k (i + l))
    (h1 : glInfiniteComponent h = uni (pinf ∘ D.u) * bl (glInfiniteComponent D.a) (glInfiniteComponent D.d) * wb i l * uni (pinf ∘ D.x) * glInfiniteComponent D.κ)
    (h2 : ∀ v, gv v h = uni (pv v ∘ D.u) * bl (gv v D.a) (gv v D.d) * wb i l * uni (pv v ∘ D.x) * gv v D.κ) : D.el = h :=
  (hc k _).ext _ _ ((map_decomposition_element_eq pinf D).trans h1.symm) fun v => (map_decomposition_element_eq (pv v) D).trans (h2 v).symm
theorem archComponent_blockUnipotent {n j : ℕ} (Z : Blk n j → Ad k) : glInfiniteComponent (uni Z : G k n) = uni (pinf ∘ Z) := map_uni pinf Z
theorem localComponent_blockUnipotent {n j : ℕ} (v : Pl k) (Z : Blk n j → Ad k) : gv v (uni Z : G k n) = uni (pv v ∘ Z) := map_uni (pv v) Z
theorem blockUnipotent_mem_maximalCompact_of_norm_le (hc : St_cmp) (v : Pl k) {n j : ℕ} (Z : Blk n j → v.adicCompletion k) (hZ : ∀ p, ‖Z p‖ ≤ 1) : (uni Z : GL (Fin n) (v.adicCompletion k)) ∈ KO v n := by
  rw [(hc k n).ko]
  intro a b
  constructor
  · show ‖(1 + blk Z : Matrix _ _ (v.adicCompletion k)) a b‖ ≤ 1
    simp only [Matrix.add_apply, Matrix.one_apply, blk, of_apply]
    by_cases h : a.val < j ∧ j ≤ b.val
    · have : a ≠ b := fun e => by rw [e] at h; omega
      simp [h, this, hZ]
    · simp only [dif_neg h, add_zero]; split_ifs <;> simp
  · show ‖(1 - blk Z : Matrix _ _ (v.adicCompletion k)) a b‖ ≤ 1
    simp only [Matrix.sub_apply, Matrix.one_apply, blk, of_apply]
    by_cases h : a.val < j ∧ j ≤ b.val
    · have : a ≠ b := fun e => by rw [e] at h; omega
      simp [h, this, hZ]
    · simp only [dif_neg h, sub_zero]; split_ifs <;> simp
theorem rho_add (hb : St_bas) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (x Y : Blk (i + l) l → Ad k) (h1 : ∀ v ∈ S, ∀ p, ‖pv v (Y p)‖ ≤ ‖pv v M.val‖)
    (h2 : ∀ p, pinf (Y p) = 0) : rho S M b (x + Y) = rho S M b x := by
  have c : (∀ v ∈ S, ∀ p, ‖pv v ((x + Y) p)‖ ≤ ‖pv v M.val‖) ↔ ∀ v ∈ S, ∀ p, ‖pv v (x p)‖ ≤ ‖pv v M.val‖ := by
    constructor
    · intro h v hv p
      have e : pv v (x p) = pv v ((x + Y) p) + -pv v (Y p) := by simp
      rw [e]
      exact ((((hb k).nrm v _).2.2 _).2).trans (max_le (h v hv p) (by rw [norm_neg]; exact h1 v hv p))
    · intro h v hv p
      rw [Pi.add_apply, map_add]
      exact ((((hb k).nrm v _).2.2 _).2).trans (max_le (h v hv p) (h1 v hv p))
  have e : (fun p => pinf ((x + Y) p)) = fun p => pinf (x p) := by funext p; simp [h2]
  unfold rho
  rw [if_congr c rfl rfl, e]

theorem lat_D (hb : St_bas) (hc : St_cmp) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) (b : (Blk (i + l) l → EE k) → ℝ) (L : Blk (i + l) l → Ad k) (hL0 : ∀ p, pinf (L p) = 0) (hL : L ∈ AdelicBlockBox S M)
    (D : BigCellDecomposition₂ k i l) (hD : D.IsAdaptedToPlaces S) : ∃ D' : BigCellDecomposition₂ k i l, D'.IsAdaptedToPlaces S ∧ D'.el = D.el * uni L ∧ D'.a = D.a ∧ D'.d = D.d ∧ rho S M b D'.x = rho S M b D.x := by
  have ex : ∀ p, ∃ y : Ad k, pinf y = 0 ∧ ∀ v, pv v y = if v ∈ S then pv v (L p) else 0 := fun p =>
    (hb k).ex 0 _ (by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
      have : v ∉ S := hv
      simp [this])
  choose LS hLS0 hLS using ex
  have q0 : pinf ∘ L = 0 := funext hL0
  have q1 : pinf ∘ LS = 0 := funext hLS0
  refine ⟨⟨D.u, D.a, D.d, D.x + LS, D.κ * uni (L - LS)⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, ?_⟩
  · intro v hv p
    show pv v (D.x p + LS p) = 0
    rw [map_add, hD.1 v hv p, hLS, if_neg hv, add_zero]
  · show glInfiniteComponent (D.κ * uni (L - LS)) = 1
    rw [map_mul, hD.2.1, archComponent_blockUnipotent]
    have : pinf ∘ (L - LS) = 0 := by funext p; simp [hL0, hLS0]
    rw [this, unipotentBlock_zero, one_mul]
  · intro v hv
    show gv v (D.κ * uni (L - LS)) = 1
    rw [map_mul, hD.2.2.1 v hv, localComponent_blockUnipotent]
    have : pv v ∘ (L - LS) = 0 := by funext p; simp [hLS, hv]
    rw [this, unipotentBlock_zero, one_mul]
  · intro v
    show gv v (D.κ * uni (L - LS)) ∈ KO v (i + l)
    rw [map_mul, localComponent_blockUnipotent]
    refine mul_mem (hD.2.2.2 v) (blockUnipotent_mem_maximalCompact_of_norm_le hc v _ fun p => ?_)
    show ‖pv v (L p - LS p)‖ ≤ 1
    rw [map_sub, hLS]
    by_cases hv : v ∈ S
    · simp [hv]
    · have := hL p v
      simpa [hv] using this
  · refine decomposition_element_eq_of_components hc _ _ ?_ fun v => ?_
    · show glInfiniteComponent (D.el * uni L) = uni (pinf ∘ D.u) * bl (glInfiniteComponent D.a) (glInfiniteComponent D.d) * wb i l * uni (pinf ∘ (D.x + LS)) * glInfiniteComponent (D.κ * uni (L - LS))
      have e1 : pinf ∘ (D.x + LS) = pinf ∘ D.x := by funext p; simp [hLS0]
      have e2 : pinf ∘ (L - LS) = 0 := by funext p; simp [hL0, hLS0]
      rw [map_mul, map_mul, archComponent_blockUnipotent, archComponent_blockUnipotent, q0, e1, e2, unipotentBlock_zero, mul_one, mul_one]
      exact map_decomposition_element_eq pinf D
    · show gv v (D.el * uni L) = uni (pv v ∘ D.u) * bl (gv v D.a) (gv v D.d) * wb i l * uni (pv v ∘ (D.x + LS)) * gv v (D.κ * uni (L - LS))
      have e0 : gv v D.el = _ := map_decomposition_element_eq (pv v) D
      rw [map_mul, map_mul, localComponent_blockUnipotent, localComponent_blockUnipotent, e0]
      by_cases hv : v ∈ S
      · have e1 : pv v ∘ (D.x + LS) = pv v ∘ D.x + pv v ∘ L := by funext p; simp [hLS, hv]
        have e2 : pv v ∘ (L - LS) = 0 := by funext p; simp [hLS, hv]
        have e3 : GeneralLinearGroup.map (pv v) D.κ = 1 := hD.2.2.1 v hv
        have e4 : gv v D.κ = 1 := hD.2.2.1 v hv
        rw [e1, e2, e3, e4, unipotentBlock_zero, uni_add]; simp only [mul_one, mul_assoc]; rfl
      · have e1 : pv v ∘ (D.x + LS) = pv v ∘ D.x := by funext p; simp [hLS, hv]
        have e2 : pv v ∘ (L - LS) = pv v ∘ L := by funext p; simp [hLS, hv]
        rw [e1, e2]; simp only [mul_assoc]; rfl
  · show rho S M b (D.x + LS) = rho S M b D.x
    refine rho_add hb S M b _ _ (fun v hv p => ?_) hLS0
    rw [hLS, if_pos hv]
    have := hL p v
    simpa [hv] using this

theorem sec_lat (hb : St_bas) (hc : St_cmp) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) (hS : SecD S M b W W') (L : Blk (i + l) l → Ad k) (hL0 : ∀ p, pinf (L p) = 0) (hL : L ∈ AdelicBlockBox S M)
    (h : G k (i + l)) : sec S M b W W' z (h * uni L) = sec S M b W W' z h := by
  by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = h
  · obtain ⟨D, hD, rfl⟩ := hg
    obtain ⟨D', hD', e, ea, ed, er⟩ := lat_D hb hc S M hS.md b L hL0 hL D hD
    rw [← e, hF k i l S M b W W' z hS D' hD', hF k i l S M b W W' z hS D hD]
    unfold BigCellDecomposition₂.vl; rw [ea, ed, er]
  · have hg' : ¬ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = h * uni L := by
      rintro ⟨D, hD, e⟩
      have hL' : -L ∈ AdelicBlockBox S M := fun p v => by
        have := hL p v
        simpa using this
      obtain ⟨D', hD', e', _⟩ := lat_D hb hc S M hS.md b (-L) (fun p => by simp [hL0]) hL' D hD
      refine hg ⟨D', hD', ?_⟩
      rw [e', e, mul_assoc, ← uni_add]; simp [unipotentBlock_zero]
    unfold sec
    rw [dif_neg hg, dif_neg hg']

end GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation
