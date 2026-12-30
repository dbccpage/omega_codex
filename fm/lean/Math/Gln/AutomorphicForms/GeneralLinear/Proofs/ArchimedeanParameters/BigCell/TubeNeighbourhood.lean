import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UniformOpenCellSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.PolynomialBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.Sections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exists_open_matrix_nhds_one_subset {k : ℕ} {U : Set (GL (Fin k) 𝕜)} (hU : U ∈ 𝓝 (1 : GL (Fin k) 𝕜)) :
    ∃ V : Set (Matrix (Fin k) (Fin k) 𝕜), IsOpen V ∧ (1 : Matrix (Fin k) (Fin k) 𝕜) ∈ V ∧ ∀ g : GL (Fin k) 𝕜, g.val ∈ V → g ∈ U := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨T, hT, hTU⟩ := hU
  let F : Matrix (Fin k) (Fin k) 𝕜 → Matrix (Fin k) (Fin k) 𝕜 × (Matrix (Fin k) (Fin k) 𝕜)ᵐᵒᵖ := fun M => (M, MulOpposite.op ((M.det)⁻¹ • M.adjugate))
  have hF : ContinuousAt F 1 := by
    refine ContinuousAt.prodMk continuousAt_id (MulOpposite.continuous_op.continuousAt.comp ?_)
    exact ContinuousAt.smul (ContinuousAt.inv₀ (Continuous.matrix_det continuous_id).continuousAt (by simp)) (Continuous.matrix_adjugate continuous_id).continuousAt
  have e : ∀ g : GL (Fin k) 𝕜, F g.val = Units.embedProduct _ g := by
    intro g
    simp only [F, Units.embedProduct_apply]
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : F ⁻¹' T ∈ 𝓝 (1 : Matrix (Fin k) (Fin k) 𝕜) := hF (by have := e 1; rw [Units.val_one] at this; rw [this]; exact hT)
  obtain ⟨V, hVT, hVo, hV1⟩ := mem_nhds_iff.1 h1
  refine ⟨V, hVo, hV1, fun g hg => hTU ?_⟩
  have := hVT hg
  rw [Set.mem_preimage, e] at this
  exact this

theorem bump (δ : ℝ) (hδ : 0 < δ) : ∃ β : (Fin n → 𝕜) → ℂ, IsSmoothCompactlySupported β ∧ (∀ x, ∃ r : ℝ, 0 ≤ r ∧ β x = r) ∧ β 0 ≠ 0 ∧ ∀ x, β x ≠ 0 → ‖x‖ < δ := by
  let φ : ContDiffBump (0 : Fin n → 𝕜) := ⟨δ / 2, δ, by positivity, by linarith⟩
  refine ⟨fun x => ((φ x : ℝ) : ℂ), ⟨Complex.ofRealCLM.contDiff.comp φ.contDiff, ?_⟩, fun x => ⟨φ x, φ.nonneg, rfl⟩, ?_, fun x hx => ?_⟩
  · exact φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  · have : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ]; positivity)
    simp [this]
  · have h : x ∈ Function.support φ := fun h0 => hx (by simp [h0])
    rw [φ.support_eq] at h
    simpa using h

def A (c : Fin n → 𝕜) (ζ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (b : Fin (n + 1)) : 𝕜 := ζ 0 b + ∑ j, c j * ζ j.succ b
def ReducedMinor (c : Fin n → 𝕜) (ζ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun a b => ζ a.succ b.succ - c b * ζ a.succ 0

theorem tube (δ : ℝ) {V : Set (Matrix (Fin n) (Fin n) 𝕜)} (hV : IsOpen V) (h1 : (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ V) :
    ∃ U ∈ 𝓝 (1 : GL (Fin (n + 1)) 𝕜), ∀ η ∈ U, ∀ c : Fin n → 𝕜, ‖c‖ ≤ δ →
      ReducedMinor c η.val ∈ V ∧ 1 / 2 < ‖A c (η⁻¹).val 0‖ ∧ ∀ b : Fin n, ‖A c (η⁻¹).val b.succ‖ < δ + 1 := by
  have he : ∀ a b, Continuous fun p : (Fin n → 𝕜) × GL (Fin (n + 1)) 𝕜 => p.2.val a b := fun a b => (Units.continuous_val.comp continuous_snd).matrix_elem a b
  have hi : ∀ a b, Continuous fun p : (Fin n → 𝕜) × GL (Fin (n + 1)) 𝕜 => (p.2⁻¹).val a b := fun a b =>
    (Units.continuous_val.comp (continuous_inv.comp continuous_snd)).matrix_elem a b
  have hc : ∀ j, Continuous fun p : (Fin n → 𝕜) × GL (Fin (n + 1)) 𝕜 => p.1 j := fun j => (continuous_apply j).comp continuous_fst
  have c1 : Continuous fun p : (Fin n → 𝕜) × GL (Fin (n + 1)) 𝕜 => ReducedMinor p.1 p.2.val := continuous_matrix fun a b => (he _ _).sub ((hc b).mul (he _ _))
  have cA : ∀ b, Continuous fun p : (Fin n → 𝕜) × GL (Fin (n + 1)) 𝕜 => ‖A p.1 (p.2⁻¹).val b‖ := fun b =>
    ((hi 0 b).add (continuous_finset_sum _ fun j _ => (hc j).mul (hi _ _))).norm
  have hW : IsOpen (((fun p : (Fin n → 𝕜) × GL (Fin (n + 1)) 𝕜 => ReducedMinor p.1 p.2.val) ⁻¹' V) ∩ ({p | 1 / 2 < ‖A p.1 (p.2⁻¹).val 0‖} ∩ ⋂ b : Fin n, {p | ‖A p.1 (p.2⁻¹).val b.succ‖ < δ + 1})) :=
    (hV.preimage c1).inter ((isOpen_lt continuous_const (cA 0)).inter (isOpen_iInter_of_finite fun b => isOpen_lt (cA _) continuous_const))
  obtain ⟨u, v, -, hv, hu, hv1, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin n → 𝕜) δ) (isCompact_singleton (x := (1 : GL (Fin (n + 1)) 𝕜))) hW (by
    rintro ⟨c, η⟩ ⟨hc, hη⟩
    have hη : η = 1 := hη
    subst hη
    have hc : ‖c‖ ≤ δ := by simpa using hc
    refine ⟨?_, ?_, Set.mem_iInter.2 fun b => ?_⟩
    · have : ReducedMinor c (1 : GL (Fin (n + 1)) 𝕜).val = 1 := by
        ext a b; simp [ReducedMinor, Matrix.one_apply, Fin.succ_ne_zero]
      rw [Set.mem_preimage]; simp only [this]; exact h1
    · have : A c ((1 : GL (Fin (n + 1)) 𝕜)⁻¹).val 0 = 1 := by simp [A, Matrix.one_apply, Fin.succ_ne_zero]
      simp only [Set.mem_setOf_eq, this]; norm_num
    · have : A c ((1 : GL (Fin (n + 1)) 𝕜)⁻¹).val b.succ = c b := by simp [A, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      simp only [Set.mem_setOf_eq, this]
      have := norm_le_pi_norm c b
      linarith)
  refine ⟨v, hv.mem_nhds (hv1 rfl), fun η hη c hc => ?_⟩
  obtain ⟨m1, m2, m3⟩ := huv (Set.mk_mem_prod (hu (by simpa using hc)) hη)
  exact ⟨m1, m2, fun b => Set.mem_iInter.1 m3 b⟩

end GeneralLinearForms.Proofs₂.BigCellCompactSupport
