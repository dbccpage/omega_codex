import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalSections.DecompositionChange

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSectionFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

def localSectionFactor (w : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k))
    (x : Blk (i + 1) 1 → v.adicCompletion k) : ℂ :=
  if ∀ p, ‖x p‖ ≤ ‖t‖ then exp ((Real.log ‖a.val.det‖ - i * Real.log ‖d.val.det‖) / 2 - z * Real.log ‖d.val.det‖) * w a else 0

theorem sv_cel_eq_localSectionFactor (hU : BigCellFactorsUnique) (w : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) (u : Blk (i + 1) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k))
    (d : GL (Fin 1) (v.adicCompletion k)) (x : Blk (i + 1) 1 → v.adicCompletion k) : sv v i w z t (cell₃ u a d x) = localSectionFactor w z t a d x := by
  unfold sv localSectionFactor
  by_cases hx : ∀ p, ‖x p‖ ≤ ‖t‖
  · have h : ∃ (a' : GL (Fin i) (v.adicCompletion k)) (d' : GL (Fin 1) (v.adicCompletion k)), ∃ u' x', cell₃ u a d x = uni (i := i) u' * bl a' d' * wb i 1 * uni (i := 1) x' ∧ ∀ p, ‖x' p‖ ≤ ‖t‖ :=
      ⟨a, d, u, x, rfl, hx⟩
    rw [dif_pos h, if_pos hx]
    obtain ⟨u1, x1, e, -⟩ := h.choose_spec.choose_spec
    have := hU _ i 1 _ _ _ _ _ _ _ _ e
    rw [← this.2.2.1, ← this.2.1]
  · rw [dif_neg, if_neg hx]
    rintro ⟨a', d', u', x', e, h'⟩
    have := (hU _ i 1 _ _ _ _ _ _ _ _ e).2.2.2
    exact hx (this ▸ h')

theorem off_mul (a : G k n) : off v a * finitePlaceEmbedding v (gv v a) = a := by rw [off, map_inv, inv_mul_cancel_right]

theorem logNormDet_eq_off_add_log_norm (hc : AdelicGLComponentProperties k n) (hl : AllIdeleLogNormProperties) (a : G k n) : lnd a = lnd (off v a) + Real.log ‖(gv v a).val.det‖ := by
  conv_lhs => rw [← off_mul (v := v) a]
  rw [logNormDet_mul₄ hl, GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed hc (hl k), Matrix.GeneralLinearGroup.val_det_apply]

theorem off_off_mul_localEmbedding (hc : AdelicGLComponentProperties k n) (a : G k n) (a' : GL (Fin n) (v.adicCompletion k)) : off v (off v a * finitePlaceEmbedding v a') = off v a := by
  conv_lhs => rw [off]
  rw [map_mul, off_v hc, (hc.jF v _).2.1, one_mul, map_inv, mul_inv_cancel_right]

theorem offPlace_offPlace_add_single (hb : AdeleComponentProperties k) (X : Ad k) (x : v.adicCompletion k) : adeleAwayFromPlace v (adeleAwayFromPlace v X + ev v x) = adeleAwayFromPlace v X := by
  conv_lhs => rw [adeleAwayFromPlace]
  rw [map_add, component_offPlace_self hb, (hb.ev v _).2.1, zero_add, add_sub_cancel_right]

def FactorAwayFromPlace (v : Pl k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + 1) 1 → EE k) → ℝ) (κ : G k i → ℂ) (z : ℂ) (D : BigCellDecomposition₂ k i 1) : ℂ :=
  exp ((lnd (off v D.a) - i * lnd (off v D.d)) / 2 - z * lnd (off v D.d)) * κ D.a * rho S M b fun p => adeleAwayFromPlace v (D.x p)

theorem Ef_repl_eq_Ef (hb : AdeleComponentProperties k) (hc : ∀ n, AdelicGLComponentProperties k n) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + 1) 1 → EE k) → ℝ) {κ : G k i → ℂ} (hκ : ∀ x h, κ (h * finitePlaceEmbedding v x) = κ h) (z : ℂ)
    (D : BigCellDecomposition₂ k i 1) (u : Blk (i + 1) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) (x : Blk (i + 1) 1 → v.adicCompletion k) :
    FactorAwayFromPlace v S M b κ z (repl v D u a d x) = FactorAwayFromPlace v S M b κ z D := by
  unfold FactorAwayFromPlace
  show exp ((lnd (off v (off v D.a * finitePlaceEmbedding v a)) - i * lnd (off v (off v D.d * finitePlaceEmbedding v d))) / 2 - z * lnd (off v (off v D.d * finitePlaceEmbedding v d))) * κ (off v D.a * finitePlaceEmbedding v a) *
    rho S M b (fun p => adeleAwayFromPlace v (adeleAwayFromPlace v (D.x p) + ev v (x p))) = _
  simp only [off_off_mul_localEmbedding (hc _), offPlace_offPlace_add_single hb, hκ]
  rw [off, hκ]

theorem rho_split (hb : AdeleComponentProperties k) {S : Finset (Pl k)} (hv : v ∈ S) (M : (Ad k)ˣ) (b : (Blk (i + 1) 1 → EE k) → ℝ) (x : Blk (i + 1) 1 → Ad k) :
    rho S M b x = if ∀ p, ‖pv v (x p)‖ ≤ ‖pv v M.val‖ then rho S M b (fun p => adeleAwayFromPlace v (x p)) else 0 := by
  unfold rho
  simp only [infinitePart_offPlace hb]
  by_cases h1 : ∀ p, ‖pv v (x p)‖ ≤ ‖pv v M.val‖
  · rw [if_pos h1]
    have : (∀ u ∈ S, ∀ p, ‖pv u (x p)‖ ≤ ‖pv u M.val‖) ↔ ∀ u ∈ S, ∀ p, ‖pv u (adeleAwayFromPlace v (x p))‖ ≤ ‖pv u M.val‖ := by
      refine forall₃_congr fun u hu p => ?_
      by_cases hu : u = v
      · subst hu; rw [component_offPlace_self hb, norm_zero]; exact ⟨fun _ => norm_nonneg _, fun _ => h1 p⟩
      · rw [component_offPlace_of_ne hb hu]
    simp only [this]
  · rw [if_neg h1, if_neg fun h => h1 (h v hv)]

theorem vl_eq_localSectionFactor_mul_Ef (hb : AdeleComponentProperties k) (hc : ∀ n, AdelicGLComponentProperties k n) (hl : AllIdeleLogNormProperties) {S : Finset (Pl k)} (hv : v ∈ S) (M : (Ad k)ˣ) (b : (Blk (i + 1) 1 → EE k) → ℝ) {W : G k i → ℂ}
    {w : GL (Fin i) (v.adicCompletion k) → ℂ} {κ : G k i → ℂ} (hW : ∀ h, W h = w (gv v h) * κ h) (z : ℂ) (D : BigCellDecomposition₂ k i 1) :
    D.vl S M b W constOneGLOne z = localSectionFactor w z (pv v M.val) (gv v D.a) (gv v D.d) (pv v ∘ D.x) * FactorAwayFromPlace v S M b κ z D := by
  unfold BigCellDecomposition₂.vl localSectionFactor FactorAwayFromPlace
  rw [rho_split hb hv, hW, logNormDet_eq_off_add_log_norm (v := v) (hc _) hl D.a, logNormDet_eq_off_add_log_norm (v := v) (hc _) hl D.d]
  by_cases h1 : ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖
  · rw [if_pos h1, if_pos (show ∀ p, ‖(pv v ∘ D.x) p‖ ≤ ‖pv v M.val‖ from h1)]
    have : ∀ A B A' B' : ℝ, exp ((((1 : ℕ) : ℂ) * ((A + A' : ℝ) : ℂ) - i * ((B + B' : ℝ) : ℂ)) / 2 - z * ((B + B' : ℝ) : ℂ)) =
        exp ((A' - i * B') / 2 - z * B') * exp ((A - i * B) / 2 - z * B) := fun A B A' B' => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, constOneGLOne]; ring
  · rw [if_neg h1, if_neg (show ¬ ∀ p, ‖(pv v ∘ D.x) p‖ ≤ ‖pv v M.val‖ from h1)]; simp
end GeneralLinearForms.Proofs₂.WhittakerSectionFactorization
