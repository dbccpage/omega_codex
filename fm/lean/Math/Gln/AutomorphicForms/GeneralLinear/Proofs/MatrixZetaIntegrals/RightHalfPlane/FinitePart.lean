import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.RightHalfPlane.CongruenceUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

open GeneralLinearForms.Proofs₂.AsaiPeriod

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem infComponent_finitePart (hb : AdeleComponentProperties k) (a : Ad k) : pinf (fn a) = 0 := by
  unfold fn; rw [map_sub, (hb.infiniteEmbeddingComponents _).1, sub_self]
theorem component_finitePart_eq (hb : AdeleComponentProperties k) (a : Ad k) (v : Pl k) : pv v (fn a) = pv v a := by
  unfold fn; rw [map_sub, (hb.infiniteEmbeddingComponents _).2 v, sub_zero]

theorem chi_psi (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hpsi : AdelicAnalysis.St_psi) {S : Finset (Pl k)} {N a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ}
    (hD : TwistingDatum S N a χ) {y : G k n} (hy : y ∈ CongruenceUnits₂ N) :
    χ (GeneralLinearGroup.det y) * conj (psi (fn a.val * ((MatrixZetaIntegrals.vec y.val - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1))) = 1 := by
  obtain ⟨p1, p2, _, _, p5⟩ := hpsi k
  have d := norm_det_sub_one_le_of_mem_congruenceUnits hc hD.md.2.1 hy
  rw [hD.val _ (fun v => ⟨(d v).1, (d v).2.1⟩), dot_vec]
  set t := (y.val - 1).trace
  set δ := (GeneralLinearGroup.det y).val
  have e : fn a.val * (δ - 1) = fn a.val * t + fn a.val * (δ - 1 - t) := by ring
  have hI : IsIntegralAdele₂ (fn a.val * (δ - 1 - t)) := fun v => by
    rw [map_mul, component_finitePart_eq hb, norm_mul]
    have h1 : ‖pv v a.val‖ * ‖pv v N.val‖ ^ 2 = 1 := by
      have := hD.nm.2 v
      rwa [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow] at this
    calc ‖pv v a.val‖ * ‖pv v (δ - 1 - t)‖ ≤ ‖pv v a.val‖ * ‖pv v N.val‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (d v).2.2 (norm_nonneg _)
      _ = 1 := h1
  have h1 : psi (fn a.val * (δ - 1 - t)) = 1 := by
    rw [p5 _ hI, map_mul, infComponent_finitePart hb, zero_mul]; simp [ee]
  rw [e, p1, h1, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, p2]; simp

def fp (y : G k n) : G k n := (jE (glInfiniteComponent y))⁻¹ * y
theorem fp_mul (y : G k n) : jE (glInfiniteComponent y) * fp y = y := mul_inv_cancel_left _ _
theorem ginf_fp_eq_one₂ (hc : AdelicGLComponentProperties k n) (y : G k n) : glInfiniteComponent (fp y) = 1 := by
  rw [fp, map_mul, map_inv, (hc.jE _).1, inv_mul_cancel]
theorem gv_fp_eq_gv (hc : AdelicGLComponentProperties k n) (y : G k n) (v : Pl k) : gv v (fp y) = gv v y := by
  rw [fp, map_mul, map_inv, (hc.jE _).2 v, inv_one, one_mul]
theorem finitePart_mem_congruenceUnits_iff (hc : AdelicGLComponentProperties k n) (N : (Ad k)ˣ) (y : G k n) : fp y ∈ CongruenceUnits₂ N ↔ y ∈ CongruenceUnits₂ N := by
  unfold CongruenceUnits₂; simp only [Set.mem_ofPred_eq, gv_fp_eq_gv hc]

theorem apply_eq_infComponent_of_mem_congruenceUnits (hc : AdelicGLComponentProperties k n) {M N : (Ad k)ˣ} (hle : ∀ v, ‖pv v N.val‖ ≤ ‖pv v M.val‖) {f : G k n → ℂ} (hf : Lev Set.univ M f)
    {y : G k n} (hy : y ∈ CongruenceUnits₂ N) : f y = f (jE (glInfiniteComponent y)) := by
  conv_lhs => rw [← fp_mul y]
  refine hf _ _ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  · rw [ginf_fp_eq_one₂ hc]; simp
  · rw [gv_fp_eq_gv hc]; exact ⟨(hy v).1, fun a b => ((hy v).2 a b).trans (hle v)⟩

theorem lnd_eq_lnd_jE_ginf_of_mem_UN (hc : AdelicGLComponentProperties k n) (ho : ReductionTheory.OmApi k n) (hl : IdeleLogNormProperties k) {N : (Ad k)ˣ} (hN : IsIntegralAdele₂ N.val) {y : G k n} (hy : y ∈ CongruenceUnits₂ N) :
    lnd y = lnd (jE (glInfiniteComponent y)) := by
  conv_lhs => rw [← fp_mul y]
  rw [ho.lnd.2.1]
  have : lnd (fp y) = 0 := by
    unfold lnd
    rw [hl.fin _ ∅ (by rw [archComponent_det₂, ginf_fp_eq_one₂ hc]; simp) fun v _ => (norm_det_sub_one_le_of_mem_congruenceUnits hc hN ((finitePart_mem_congruenceUnits_iff hc N y).2 hy) v).1]
    simp
  rw [this, add_zero]

end GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
