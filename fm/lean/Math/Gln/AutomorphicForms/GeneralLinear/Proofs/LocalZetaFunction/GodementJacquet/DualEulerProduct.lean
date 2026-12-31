import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.DualIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.GodementJacquetMeasurability

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem tcE [AdeleTopologyProperties k] (hstR : TruncatedZetaOperatorStability) (hlevj : LevelIffLocalLevel) (hpi : St_pi) (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) (φ : G k f.n → ℂ)
    (M : (Ad k)ˣ) (c : ℤ → ℂ) (ρ : ℝ) (hρ : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) (hCl : InCuspidalClass f φ) (hG : HasScalarZetaCoefficients v μ f c) (hlt : ‖pv v M.val‖ < 1)
    (hLv : Lev {v} M φ) (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (hAu : Au ω φ) (e : ℤ) :
    tc v μ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) φ e = c e * TranslatedInnerProduct φ φ 1 := by
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have htp : 0 < ‖pv v M.val‖ := norm_pos_iff.2 ht0
  obtain ⟨C, hC⟩ := hAu.1.2
  obtain ⟨R, hR, hRge⟩ := ((hG.2 φ hCl).and (eventually_ge_atTop (ρ / ‖pv v M.val‖))).exists
  have hIo : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖))) φ = (c e - 1) • φ + φ := by
    funext g
    have h1 := hstR k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ _ ρ (pv v M.val) C (ρ / ‖pv v M.val‖) R hρ ht0 hlt ((hlevj k v f.n M φ).1 hLv) hC
      (le_of_eq (by field_simp)) ((div_le_iff₀' htp).1 hRge) e g
    rw [PsL_ball_eq_PsR, PsL_ball_eq_PsR] at h1
    rw [h1, hR e g]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold tc
  rw [hIo, (hpi k f.n ω φ φ φ f.pos hω hAu hAu hAu).2.1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem exists_unitary_centralChar_automorphic [AdeleTopologyProperties k] {S : Finset (Pl k)} {M : (Ad k)ˣ} {g : Sys k} {φ : G k n → ℂ} (h : MatrixZetaIntegrals.Vec S M g φ) : ∃ ω : (Ad k)ˣ → ℂ, (∀ z, ‖ω z‖ = 1) ∧ Au ω φ := by
  choose ω hω using h.cen
  exact ⟨ω, fun z => (hω z).1, h.bc, h.inv, fun z g => (hω z).2 g⟩

theorem exists_hasProd_inv_eulerFactor_ne_zero [AdeleTopologyProperties k] (hlog : RankinSelbergIntegrals.St_log) (hunit : LocalZetaFunction.St_unit) {S : Finset (Pl k)} {M : (Ad k)ˣ} {g : Sys k} {φ : G k n → ℂ} (hn : 0 < n) (h : MatrixZetaIntegrals.Vec S M g φ) (e : Pl k → ℂ)
    (he : ∀ v ∉ S, ‖e v‖ = 1) (s : ℂ) (hs : 2 < s.re) :
    (∃ L : ℂ, L ≠ 0 ∧ HasProd (fun u : {u // u ∉ S} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L) ∧
    ∃ L : ℂ, L ≠ 0 ∧ HasProd (fun u : {u // u ∉ S} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L := by
  refine ⟨lex hlog S g e n (fun v hv => ⟨(h.loc v hv).1.1.le, (h.loc v hv).2.2⟩) he s hs,
    lex hlog S (fun u => (g u).map (·⁻¹)) (fun u => (e u)⁻¹) n (fun v hv => ⟨by rw [Multiset.card_map]; exact (h.loc v hv).1.1.le, fun z hz => ?_⟩)
      (fun v hv => by rw [norm_inv, he v hv, inv_one]) s hs⟩
  rw [← hunit k n S M g φ hn h v hv] at hz
  obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
  rw [RCLike.norm_conj]; exact (h.loc v hv).2.2 z' hz'
