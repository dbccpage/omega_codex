import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.WhittakerGauge.AdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation (gr_eq gr_uni gr_sup sup_map sup_one psi_ev psi_prod additiveCharacter_eq_prod_exp)
open GeneralLinearForms.GodementJacquet.RealEvaluationScalars (evF realComponent_eq_map_infinitePart map_realEval_scalar_eq_diagonalUnit ev_le)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fam_wd [IsTotallyReal k] (hB : St_base) (T : Finset (Pl k)) (a : Sys k) (sh : G k n → ℂ) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ)
    (b : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → ℂ) (hb : ∀ v ∉ T, GodementJacquet.Sph v (a v) (b v) ∧ b v 1 = 1)
    (hs : ∀ g, sh g = ∏ᶠ v : {v // v ∉ T}, b v (gv v.1 g)) (hw : ∀ τ, ArchimedeanWhittaker.IsWhittakerTypeWithGauges 1 (w τ)) : Fam T 1 (WhittakerProduct₂ w sh) := by
  have B := hB.bas k
  refine ⟨fun g h e hT => ?_, fun y g hy hT => ?_⟩
  · unfold ArchimedeanConverse.WhittakerProduct₂
    rw [hs g, hs h]
    congr 1
    · exact Finset.prod_congr rfl fun τ _ => by rw [gr_eq τ e]
    · exact finprod_congr fun v => by rw [hT v.1 v.2]
  · have hev : ∀ᶠ v in cofinite, v ∉ T → b v (gv v g) = 1 :=
      ((hB.cmp k n).ae g).mono fun v hv hvT => by rw [← one_mul (gv v g), (hb v hvT).1.2.2.1 _ hv, (hb v hvT).2]
    have hfb : (Function.mulSupport fun v : {v // v ∉ T} => b v.1 (gv v.1 g)).Finite :=
      ((Filter.eventually_cofinite.1 hev).preimage Subtype.val_injective.injOn).subset fun v hv h => hv (h v.2)
    have hep : ∀ᶠ v in cofinite, psi (ev v (pv v (sup 0 y))) = 1 :=
      (B.ae (sup 0 y)).mono fun v hv => psi_ev B hB.psi v hv
    have hfp : (Function.mulSupport fun v : {v // v ∉ T} => psi (ev v.1 (pv v.1 (sup 0 y)))).Finite :=
      ((Filter.eventually_cofinite.1 hep).preimage Subtype.val_injective.injOn).subset fun v hv => hv
    have hT' : ∀ v ∈ T, pv v (sup 0 y) = 0 := fun v hv => by
      rw [← sup_map (pv v) 0 y]; exact (congrArg (sup 0) (hT v hv)).trans (sup_one 0)
    have hloc : ∀ v : {v // v ∉ T}, b v.1 (gv v.1 (y * g)) = psi (ev v.1 (pv v.1 (sup 0 y))) * b v.1 (gv v.1 g) := by
      intro v
      rw [map_mul, (hb v.1 v.2).1.2.1 (gv v.1 y) (gv v.1 g) (UnipotentFamily.uni_map (pv v.1) hy)]
      rw [show sup 0 (gv v.1 y) = pv v.1 (sup 0 y) from sup_map (pv v.1) 0 y]
    have hreal : ∀ τ : k →+* ℂ, w τ (gr τ (y * g)) =
        exp (2 * Real.pi * I * (((pinf (sup 0 y)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ : ℝ) : ℂ)) * w τ (gr τ g) := by
      intro τ
      rw [map_mul, (hw τ).2.1 (gr τ y) (gr τ g) (gr_uni τ hy), additiveChar_one_mul, gr_sup]
    unfold ArchimedeanConverse.WhittakerProduct₂
    rw [hs (y * g), hs g, Finset.prod_congr rfl fun τ _ => hreal τ, finprod_congr hloc, Finset.prod_mul_distrib,
      finprod_mul_distrib hfp hfb, map_one, one_mul, psi_prod B hB.psi T (sup 0 y) hT', additiveCharacter_eq_prod_exp]
    ring

theorem fam_right (T : Finset (Pl k)) (c : k) (W : G k n → ℂ) (h : Fam T c W) (y : G k n) : Fam T c fun g => W (g * y) :=
  ⟨fun g g' e hT => h.1 _ _ (by rw [map_mul, map_mul, e]) fun v hv => by rw [map_mul, map_mul, hT v hv],
    fun u g hu hT => by show W (u * g * y) = _ * W (g * y); rw [mul_assoc]; exact h.2 u _ hu hT⟩

theorem scalar_eq_diagonal_const (t : ℝˣ) : (blockScalarDiagonal n t : GL (Fin n) ℝ) = dg fun _ => t := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  by_cases h : i = j
  · subst h; simp [blockScalarDiagonal, dg]
  · simp [blockScalarDiagonal, dg, h]

theorem cen_wd [IsTotallyReal k] (hB : St_base) (T : Finset (Pl k)) (c : ℤ) (a : Sys k) (sh : G k n → ℂ) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ)
    (hsh : IsSphericalWhittakerOff c T a sh) (hw : ∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) :
    ∃ e : ℕ, ∀ (z : (EE k)ˣ) g, ‖WhittakerProduct₂ w sh (jE (blockScalarDiagonal n z) * g)‖ ≤ (‖z.val‖ + ‖z.inv‖) ^ e * ‖WhittakerProduct₂ w sh g‖ := by
  choose e he using fun τ => (hw τ).2
  refine ⟨∑ τ, e τ, fun z g => ?_⟩
  have hj := (hB.cmp k n).jE (blockScalarDiagonal n z)
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [norm_mul, norm_mul, ← mul_assoc, hsh.dep (jE (blockScalarDiagonal n z) * g) g fun v _ => by rw [map_mul, hj.2, one_mul]]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => ?_
  rw [map_mul, realComponent_eq_map_infinitePart τ (jE (blockScalarDiagonal n z)), hj.1, map_realEval_scalar_eq_diagonalUnit, ← scalar_eq_diagonal_const]
  refine (he τ _ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add ?_ ?_) _) (norm_nonneg _))
  · exact ev_le τ z.val
  · have : ((Units.map (evF τ).toMonoidHom z).val)⁻¹ = evF τ z.inv := by
      rw [← Units.val_inv_eq_inv_val, ← map_inv]; rfl
    rw [← norm_inv, this]
    exact ev_le τ z.inv

end GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
