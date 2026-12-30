import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.ResidueDeterminant
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_mul_prod_eq_det_eval {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (O : ValuationSubring Ω) (u : F) {N : ℕ}
    (e : Fin N → F) (hli : LinearIndependent Ω⟮u⟯ e) (hsp : ∀ f : F, f ∈ Submodule.span Ω⟮u⟯ (Set.range e))
    (a : F) (p : Fin N → Fin N → Polynomial O) (d : Fin N → Polynomial O) (hd : ∀ s, (d s).eval₂ (ArtinSchreierPicard.up O) u ≠ 0)
    (hmem : ∀ q : Polynomial O, q.eval₂ (ArtinSchreierPicard.up O) u ∈ Ω⟮u⟯)
    (hrel : ∀ s, (d s).eval₂ (ArtinSchreierPicard.up O) u * (a * e s) = ∑ s', (p s s').eval₂ (ArtinSchreierPicard.up O) u * e s') :
    algebraMap Ω⟮u⟯ F (Algebra.norm Ω⟮u⟯ a) * (∏ s, d s).eval₂ (ArtinSchreierPicard.up O) u =
      (Matrix.of p).det.eval₂ (ArtinSchreierPicard.up O) u := by
  let B : Module.Basis (Fin N) Ω⟮u⟯ F := Module.Basis.mk hli (fun f _ => hsp f)
  let c : Fin N → Fin N → Ω⟮u⟯ := fun s s' =>
    ⟨(p s s').eval₂ (ArtinSchreierPicard.up O) u / (d s).eval₂ (ArtinSchreierPicard.up O) u, div_mem (hmem _) (hmem _)⟩
  have hae : ∀ s, a * B s = ∑ s', c s s' • B s' := by
    intro s
    simp only [B, Module.Basis.coe_mk, c, Algebra.smul_def, IntermediateField.algebraMap_apply]
    apply mul_left_cancel₀ (hd s)
    rw [hrel s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ (hd s)]
  have hlm : Algebra.leftMulMatrix B a = (Matrix.of c).transpose := by
    ext s' s
    rw [Algebra.leftMulMatrix_eq_repr_mul, hae, B.repr_sum_self]; rfl
  have hnorm : Algebra.norm Ω⟮u⟯ a = (Matrix.of c).det := by
    rw [Algebra.norm_eq_matrix_det B, hlm, Matrix.det_transpose]
  set ev := (Polynomial.eval₂RingHom (ArtinSchreierPicard.up O) u : Polynomial O →+* F)
  have hev : ∀ q : Polynomial O, q.eval₂ (ArtinSchreierPicard.up O) u = ev q := fun q => rfl
  have hmat : (algebraMap Ω⟮u⟯ F).mapMatrix (Matrix.of c) =
      Matrix.diagonal (fun s => (ev (d s))⁻¹) * ev.mapMatrix (Matrix.of p) := by
    ext s s'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.diagonal_mul, c,
      IntermediateField.algebraMap_apply, hev]
    rw [div_eq_inv_mul]
  rw [hnorm, RingHom.map_det, hmat, Matrix.det_mul, Matrix.det_diagonal, hev, hev, map_prod,
    ← RingHom.map_det, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun s _ => mul_inv_cancel₀ (hev (d s) ▸ hd s), Finset.prod_const_one, one_mul]

section H
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem adjoin_simple_inv_eq₃ {K L : Type} [Field K] [Field L] [Algebra K L] (x : L) : K⟮x⁻¹⟯ = K⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]; exact inv_mem (IntermediateField.mem_adjoin_simple_self K x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹); rwa [inv_inv] at this

theorem gaussModel_red_parameter_inv (i : Fin M.n) : M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := by
  have ht := parameter_and_inv_mem_gaussValuation M i
  have ht0 : M.t ≠ 0 := fun h => M.ff.2.1 (h ▸ isAlgebraic_zero)
  have h1 : M.red i M.t * M.red i M.t⁻¹ = 1 := by
    rw [← gaussModel_red_mul M i ht.1 ht.2, mul_inv_cancel₀ ht0, gaussModel_red_eq_residue M i (M.V i).one_mem]
    exact (M.R i).map_one
  exact (eq_inv_of_mul_eq_one_right h1)

theorem transcendental_red_parameter (i : Fin M.n) : Transcendental κ (M.red i M.t) := by
  intro halg
  obtain ⟨c', hc'⟩ := (M.rd i).1.2.2 _ halg
  obtain ⟨c, rfl⟩ := b.ok.2.1 c'
  have ht := parameter_and_inv_mem_gaussValuation M i
  have hcV := algebraMap_integer_mem_gaussValuation M i c
  have hv : (M.V i).valuation (M.t - algebraMap Ω F c.1) = 1 := (gaussModel_liesOverGaussPoint M i).2 c.1 c.2
  have hmem : M.t - algebraMap Ω F c.1 ∈ M.V i := sub_mem ht.1 hcV
  have hunit : IsUnit (⟨M.t - algebraMap Ω F c.1, hmem⟩ : M.V i) := by
    exact ((M.V i).valuation_eq_one_iff ⟨_, hmem⟩).2 hv
  have hR := hunit.map (M.R i)
  have h0 : M.R i ⟨M.t - algebraMap Ω F c.1, hmem⟩ = 0 := by
    have e1 : (⟨M.t - algebraMap Ω F c.1, hmem⟩ : M.V i) = ⟨M.t, ht.1⟩ - ⟨algebraMap Ω F c.1, hcV⟩ := rfl
    rw [e1, map_sub, ← gaussModel_red_eq_residue M i ht.1, (M.rd i).2.2.2 c hcV, ← hc', sub_self]
  rw [h0] at hR; exact not_isUnit_zero hR

theorem transcendental_red_chart {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) : Transcendental κ (M.red i u) := by
  rcases hu with rfl | rfl
  · exact transcendental_red_parameter M i
  · rw [gaussModel_red_parameter_inv]; intro h; exact transcendental_red_parameter M i (by simpa using h.inv)

theorem sum_finrank_residue_eq_finrank_of_noDefect (hND : NoDefect₂) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) :
    ∑ i, Module.finrank κ⟮M.red i u⟯ (M.Fb i) = Module.finrank Ω⟮u⟯ F := by
  have h := hND l Ω κ F b M
  rcases hu with rfl | rfl
  · exact h
  · have e1 : ∀ i, Module.finrank κ⟮M.red i M.t⁻¹⟯ (M.Fb i) = Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) := by
      intro i; rw [gaussModel_red_parameter_inv]
      exact congrArg (fun L : IntermediateField κ (M.Fb i) => Module.finrank L (M.Fb i)) (adjoin_simple_inv_eq₃ _)
    rw [Finset.sum_congr rfl fun i _ => e1 i, h]
    exact (congrArg (fun L : IntermediateField Ω F => Module.finrank L F) (adjoin_simple_inv_eq₃ M.t)).symm

end H

theorem normReductionWithDenominator_of_noDefect (hND : NoDefect₂) (h1 : M1) : NormReductionWithDenominator := by
  intro l _ Ω κ F _ _ _ _ b M u hu a ha
  obtain ⟨hIt, -, N, e, he, hrep, hind⟩ := h1 l Ω κ F b M u hu
  have hItV : ∀ a ∈ IntegralOverChart b u, ∀ i, a ∈ M.V i := fun a ha => ((hIt a).1 ha).1
  have hli := linearIndependent_of_red_independent M hu he hItV hind
  have hsp := mem_span_range_of_integral_relations M h1 hu hrep
  choose P D hD hPD using fun s => hrep _ (integralOverChart_mul_mem ha (he s))
  refine ⟨(Matrix.of P).det, ∏ s, D s, ?_, ?_, ?_⟩
  · rw [Polynomial.map_prod, Finset.prod_congr rfl fun s _ => hD s, Finset.prod_const_one]
  · exact norm_mul_prod_eq_det_eval b.O u e hli hsp a P D (fun s => eval_ne_zero_of_map_eq_one M hu (hD s)) (eval_integer_mem_adjoin_simple u) hPD
  · haveI : ∀ i, FiniteDimensional κ⟮M.red i u⟯ (M.Fb i) := fun i =>
      FunctionFieldTranscendence.fd (M.rd i).1.1 (M.rd i).1.2.1.choose_spec.1 (M.rd i).1.2.1.choose_spec.2 (transcendental_red_chart M hu i)
    let B : Module.Basis (Fin N) Ω⟮u⟯ F := Module.Basis.mk hli (fun f _ => hsp f)
    have hN : ∑ i, Module.finrank κ⟮M.red i u⟯ (M.Fb i) = N := by
      rw [sum_finrank_residue_eq_finrank_of_noDefect M hND hu, Module.finrank_eq_card_basis B, Fintype.card_fin]
    have huV := chart_mem_gaussValuation M hu
    have hP : ∀ s i, M.red i a * M.red i (e s) =
        ∑ s', aeval (M.red i u) (((Matrix.of P).map (Polynomial.mapRingHom b.r)) s s') * M.red i (e s') := by
      intro s i
      have hev := eval_mem_gaussValuation_and_red_eq_aeval M (huV i) (D s)
      have haV := hItV a ha i
      have heV := hItV _ (he s) i
      have h2 := congrArg (M.red i) (hPD s)
      rw [gaussModel_red_mul M i hev.1 (mul_mem haV heV), hev.2, hD s, map_one, one_mul,
        gaussModel_red_mul M i haV heV] at h2
      rw [h2, (sum_mem_gaussValuation_and_red_sum M i Finset.univ _ (fun s' _ =>
        mul_mem (eval_mem_gaussValuation_and_red_eq_aeval M (huV i) (P s s')).1 (hItV _ (he s') i))).2]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [gaussModel_red_mul M i (eval_mem_gaussValuation_and_red_eq_aeval M (huV i) (P s s')).1 (hItV _ (he s') i), (eval_mem_gaussValuation_and_red_eq_aeval M (huV i) (P s s')).2]
      rfl
    obtain ⟨gi, hi, hgi, hprod⟩ := exists_det_mul_prod_eq_prod_residue_norms (fun i => M.red i u) (transcendental_red_chart M hu)
      (fun s i => M.red i (e s)) hind hN (fun i => M.red i a) _ hP
    refine ⟨gi, hi, hgi, ?_⟩
    rw [← hprod, ← Polynomial.coe_mapRingHom, RingHom.map_det]; rfl

end PadicSections.G.LocalCurveModels
