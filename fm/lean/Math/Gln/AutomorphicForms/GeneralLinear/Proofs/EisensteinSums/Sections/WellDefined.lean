import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Decompositions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionWellDefined
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem map_decomposition_element_eq {R' : Type} [CommRing R'] (f : Ad k →+* R') (D : BigCellDecomposition₂ k i l) : GeneralLinearGroup.map f D.el =
    uni (f ∘ D.u) * bl (GeneralLinearGroup.map f D.a) (GeneralLinearGroup.map f D.d) * wb i l * uni (f ∘ D.x) * GeneralLinearGroup.map f D.κ := by
  unfold BigCellDecomposition₂.el
  rw [map_mul, map_mul, map_mul, map_mul, map_uni, map_uni, map_blockDiag₂, map_blockWeyl]

theorem decomposition_unique_mod_maximalCompact (hb : St_bas) (hc : St_cmp) (hU : BigCellFactorsUnique) (S : Finset (Pl k)) (D D' : BigCellDecomposition₂ k i l) (h : D.IsAdaptedToPlaces S) (h' : D'.IsAdaptedToPlaces S) (e : D.el = D'.el) :
    D.x = D'.x ∧ (glInfiniteComponent (D.a⁻¹ * D'.a) = 1 ∧ (∀ v, gv v (D.a⁻¹ * D'.a) ∈ KO v i) ∧ ∀ v ∈ S, gv v (D.a⁻¹ * D'.a) = 1) ∧
      (glInfiniteComponent (D.d⁻¹ * D'.d) = 1 ∧ (∀ v, gv v (D.d⁻¹ * D'.d) ∈ KO v l) ∧ ∀ v ∈ S, gv v (D.d⁻¹ * D'.d) = 1) := by
  have eI : uni (pinf ∘ D.u) * bl (glInfiniteComponent D.a) (glInfiniteComponent D.d) * wb i l * uni (pinf ∘ D.x) = uni (pinf ∘ D'.u) * bl (glInfiniteComponent D'.a) (glInfiniteComponent D'.d) * wb i l * uni (pinf ∘ D'.x) := by
    have := congrArg (GeneralLinearGroup.map pinf) e
    rw [map_decomposition_element_eq, map_decomposition_element_eq] at this
    have q1 : GeneralLinearGroup.map pinf D.κ = 1 := h.2.1
    have q2 : GeneralLinearGroup.map pinf D'.κ = 1 := h'.2.1
    rw [q1, q2, mul_one, mul_one] at this
    exact this
  obtain ⟨_, aI, dI, xI⟩ := hU _ i l _ _ _ _ _ _ _ _ eI
  have eS : ∀ v ∈ S, gv v D.a = gv v D'.a ∧ gv v D.d = gv v D'.d ∧ pv v ∘ D.x = pv v ∘ D'.x := by
    intro v hv
    have := congrArg (GeneralLinearGroup.map (pv v)) e
    rw [map_decomposition_element_eq, map_decomposition_element_eq] at this
    have q1 : GeneralLinearGroup.map (pv v) D.κ = 1 := h.2.2.1 v hv
    have q2 : GeneralLinearGroup.map (pv v) D'.κ = 1 := h'.2.2.1 v hv
    rw [q1, q2, mul_one, mul_one] at this
    obtain ⟨_, a1, d1, x1⟩ := hU _ i l _ _ _ _ _ _ _ _ this
    exact ⟨a1, d1, x1⟩
  have eO : ∀ v ∉ S, (gv v D.a)⁻¹ * gv v D'.a ∈ KO v i ∧ (gv v D.d)⁻¹ * gv v D'.d ∈ KO v l := by
    intro v hv
    have := congrArg (GeneralLinearGroup.map (pv v)) e
    rw [map_decomposition_element_eq, map_decomposition_element_eq] at this
    have q1 : pv v ∘ D.x = 0 := funext fun p => h.1 v hv p
    have q2 : pv v ∘ D'.x = 0 := funext fun p => h'.1 v hv p
    rw [q1, q2, unipotentBlock_zero, mul_one, mul_one] at this
    exact blocks_eq_mod_maximalCompact hc v _ _ _ _ _ _ _ _ (h.2.2.2 v) (h'.2.2.2 v) this
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · funext p
    refine (hb k).ext _ _ (congrFun xI p) fun v => ?_
    by_cases hv : v ∈ S
    · exact congrFun (eS v hv).2.2 p
    · rw [h.1 v hv p, h'.1 v hv p]
  · rw [map_mul, map_inv, aI]; simp
  · intro v
    rw [map_mul, map_inv]
    by_cases hv : v ∈ S
    · rw [(eS v hv).1]; simp [one_mem]
    · exact (eO v hv).1
  · intro v hv
    rw [map_mul, map_inv, (eS v hv).1]; simp
  · rw [map_mul, map_inv, dI]; simp
  · intro v
    rw [map_mul, map_inv]
    by_cases hv : v ∈ S
    · rw [(eS v hv).2.1]; simp [one_mem]
    · exact (eO v hv).2
  · intro v hv
    rw [map_mul, map_inv, (eS v hv).2.1]; simp

theorem decomposition_value_eq_of_element_eq (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hU : BigCellFactorsUnique) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ')
    (D D' : BigCellDecomposition₂ k i l) (h : D.IsAdaptedToPlaces S) (h' : D'.IsAdaptedToPlaces S) (e : D.el = D'.el) : D'.vl S M b Φ Φ' z = D.vl S M b Φ Φ' z := by
  obtain ⟨ex, ⟨a1, a2, a3⟩, ⟨d1, d2, d3⟩⟩ := decomposition_unique_mod_maximalCompact hb hc hU S D D' h h' e
  have ea : D'.a = D.a * (D.a⁻¹ * D'.a) := by group
  have ed : D'.d = D.d * (D.d⁻¹ * D'.d) := by group
  have la : lnd D'.a = lnd D.a := by
    have := logNormDet_mul₄ hl D.a (D.a⁻¹ * D'.a)
    rw [← ea, logDet_eq_zero_of_integral_everywhere hb hl _ a1 a2, add_zero] at this; exact this
  have ld : lnd D'.d = lnd D.d := by
    have := logNormDet_mul₄ hl D.d (D.d⁻¹ * D'.d)
    rw [← ed, logDet_eq_zero_of_integral_everywhere hb hl _ d1 d2, add_zero] at this; exact this
  have fa : Φ D'.a = Φ D.a := by
    have := hS.lev.1 _ D.a (near_k hb hc S M hS.md _ a1 a2 a3)
    rwa [← ea] at this
  have fd : Φ' D'.d = Φ' D.d := by
    have := hS.lev.2 _ D.d (near_k hb hc S M hS.md _ d1 d2 d3)
    rwa [← ed] at this
  unfold BigCellDecomposition₂.vl
  rw [← ex, la, ld, fa, fd]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → BigCellFactorsUnique → BigCellSectionWellDefined := by
  intro hb hc hl _ hU k _ _ i l S M b Φ Φ' z hS D hD
  have hex : ∃ D' : BigCellDecomposition₂ k i l, D'.IsAdaptedToPlaces S ∧ D'.el = D.el := ⟨D, hD, rfl⟩
  unfold sec
  rw [dif_pos hex]
  exact decomposition_value_eq_of_element_eq hb hc hl hU S M b Φ Φ' z hS D _ hD hex.choose_spec.1 hex.choose_spec.2.symm

end GeneralLinearForms.Proofs₂.EisensteinSectionWellDefined
