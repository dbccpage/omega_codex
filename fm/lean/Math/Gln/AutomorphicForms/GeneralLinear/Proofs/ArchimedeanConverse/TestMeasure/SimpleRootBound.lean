import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.LocalLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.GaugeEstimate
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.UniformiserExists
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.ResidueCardinality
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.AdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalWhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.SmoothVectorGaugeEstimate (el elementary_val_inv)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (lst_eq_apply_last₂)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem unif_norm (hb : AdeleComponentProperties k) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (h : Unif u ϖ) : 0 < ‖ϖ.val‖ ∧ ‖ϖ.val‖ < 1 := by
  have e : ‖ϖ.val‖ = q u ^ (-(1 : ℤ)) := ((hb.nrm u ϖ.val).2.1 1).1 h
  have hq := GeneralLinearForms.Proofs₂.ResidueCardinalityGtOne.one_lt_q u
  rw [e, _root_.zpow_neg, zpow_one]
  exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hq⟩

theorem exists_psi_ne_one (B : St_base) (u : Pl k) : ∃ x₁ : u.adicCompletion k, psi (ev u x₁) ≠ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨D, hD⟩ := B.dif k
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserExistence.unif_ex u
  have h1 := (hD.2.2 u (ϖ⁻¹).val).1 fun x _ => by rw [GeneralLinearForms.Proofs₂.LocalAdditiveCharacter₃.mul_ev (B.bas k)]; exact hc _
  have h2 := unif_norm (B.bas k) u ϖ hϖ
  rw [Units.val_inv_eq_inv_val, norm_inv] at h1
  have := (one_lt_inv₀ h2.1).2 h2.2
  linarith

section
variable {K : Type} [Field K]
theorem unipotent_and_superdiagonal_elementary (M : MatApi K n) (i : Fin n) (b : i.val + 1 < n) (x : K) : Uni (el i x) ∧ sup 0 (el i x) = x := by
  obtain ⟨d1, -, d2⟩ := M.col (i + 1) (Pi.single (.last _) x) 0
  refine ⟨d1.1, ?_⟩
  have := d2 0
  rw [if_pos ⟨by omega, b⟩, lst_eq_apply_last₂, Pi.single_eq_same] at this
  exact this

theorem diagonal_mul_elementary₂ (t : Fin n → Kˣ) (i : Fin n) (b : i.val + 1 < n) (x : K) : dg t * el i x = el i ((rt t i).val * x) * dg t := Units.ext (by
  rw [Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, (elementary_val_inv i b _).1]
  rw [mul_add, add_mul, mul_one, one_mul, add_right_inj]
  refine Matrix.ext fun a' b' => ?_
  simp only [dg, diagonal_mul, mul_diagonal, Matrix.single_apply]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e
    simp [rt, b, mul_right_comm _ x]
  · simp)
end

theorem mul_mul_conj_conj_eq {H : Type} [Group H] (d κ b e : H) : d * (κ * b) * (b⁻¹ * (κ⁻¹ * e * κ) * b) = d * e * (κ * b) := by group

theorem x_pos (B : St_base) (u : Pl k) (x₁ : u.adicCompletion k) (hx₁ : psi (ev u x₁) ≠ 1) : 0 < ‖x₁‖ := by
  rw [norm_pos_iff]
  rintro rfl
  apply hx₁
  rw [GeneralLinearForms.Proofs₂.LocalWhittakerTest.ev_zero]
  exact GeneralLinearForms.Proofs₂.LocalWhittakerTest.psi_zero B.psi

theorem conj_preimage_mem_nhds_one (u : Pl k) (b : GL (Fin n) (u.adicCompletion k)) (J₀ : Subgroup (GL (Fin n) (u.adicCompletion k))) (j2 : IsOpen (J₀ : Set (GL (Fin n) (u.adicCompletion k)))) :
    {x : GL (Fin n) (u.adicCompletion k) | b⁻¹ * x * b ∈ J₀} ∈ 𝓝 1 := by
  have hc : Continuous fun x : GL (Fin n) (u.adicCompletion k) => b⁻¹ * x * b := (continuous_const.mul continuous_id).mul continuous_const
  exact (j2.preimage hc).mem_nhds (by show b⁻¹ * 1 * b ∈ J₀; rw [mul_one, inv_mul_cancel]; exact J₀.one_mem)

theorem kc_el_of_norm_le (u : Pl k) (i : Fin n) (bi : i.val + 1 < n) (s : u.adicCompletion k) (ε : ℝ) (e0 : 0 ≤ ε) (ns : ‖s‖ ≤ ε) : IsCongruentOneWithin u ε (el i s) := fun a c => by
  rw [(elementary_val_inv i bi s).1, add_sub_cancel_left, Matrix.single_apply]
  split_ifs
  · exact ns
  · rw [norm_zero]; exact e0

theorem whittaker_diagonal_mul_elementary (B : St_base) (u : Pl k) (W : GL (Fin n) (u.adicCompletion k) → ℂ) (hW : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ 1 * ev u (sup 0 y)) * W g)
    (t : Fin n → (u.adicCompletion k)ˣ) (g : GL (Fin n) (u.adicCompletion k)) (i : Fin n) (bi : i.val + 1 < n) (s : u.adicCompletion k) :
    W (dg t * el i s * g) = psi (ev u ((rt t i).val * s)) * W (dg t * g) := by
  rw [diagonal_mul_elementary₂ t i bi, mul_assoc, hW _ _ (unipotent_and_superdiagonal_elementary (B.mat _ n) i bi _).1, (unipotent_and_superdiagonal_elementary (B.mat _ n) i bi _).2, map_one, one_mul]

theorem exists_conj_mem_congruence (hf : ConverseTheoremPreliminaries.St_f1) (u : Pl k) (ε₀ : ℝ) (h0 : 0 < ε₀) (h1 : ε₀ < 1) (b : GL (Fin n) (u.adicCompletion k)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 ∧ ∀ x : GL (Fin n) (u.adicCompletion k), IsCongruentOneWithin u ε₁ x → b⁻¹ * x * b ∈ KO u n ∧ IsCongruentOneWithin u ε₀ (b⁻¹ * x * b) := by
  obtain ⟨f1, -, f3⟩ := hf k u n
  obtain ⟨J₀, j1, j2, j3, -, -⟩ := f3 ε₀ h0 h1
  obtain ⟨ε₁, e0, e1, e2⟩ := f1 _ (conj_preimage_mem_nhds_one u b J₀ j2)
  refine ⟨ε₁, e0, e1, fun x hx => ?_⟩
  have h := e2 x hx
  rw [Set.mem_ofPred_eq] at h
  exact ⟨j3 h, (j1 _).1 h⟩

theorem congruence_conj_maximalCompact (hf : ConverseTheoremPreliminaries.St_f1) (u : Pl k) (ε₁ : ℝ) (h0 : 0 < ε₁) (h1 : ε₁ < 1) (κ x : GL (Fin n) (u.adicCompletion k)) (hκ : κ ∈ KO u n) (hx : IsCongruentOneWithin u ε₁ x) : IsCongruentOneWithin u ε₁ (κ⁻¹ * x * κ) := by
  obtain ⟨-, -, f3⟩ := hf k u n
  obtain ⟨J₁, i1, -, -, i4, -⟩ := f3 ε₁ h0 h1
  have k2 := i4 κ⁻¹ (inv_mem hκ) _ ((i1 _).2 hx)
  rw [inv_inv] at k2
  exact (i1 _).1 k2

theorem norm_simpleRoot_le_of_ne_zero (B : St_base) (hf : ConverseTheoremPreliminaries.St_f1) (u : Pl k) (ε₀ : ℝ) (h0 : 0 < ε₀) (h1 : ε₀ < 1) (b : GL (Fin n) (u.adicCompletion k)) :
    ∃ R : ℝ, 0 < R ∧ ∀ W : GL (Fin n) (u.adicCompletion k) → ℂ, (∀ y g, Uni y → W (y * g) = psi (algebraMap k _ 1 * ev u (sup 0 y)) * W g) →
      (∀ x ∈ KO u n, (∀ a c, ‖(x.val - 1) a c‖ ≤ ε₀) → ∀ g, W (g * x) = W g) → ∀ (t : Fin n → (u.adicCompletion k)ˣ), ∀ κ ∈ KO u n, W (dg t * (κ * b)) ≠ 0 →
      ∀ i : Fin n, i.val + 1 < n → ‖(rt t i).val‖ ≤ R := by
  obtain ⟨ε₁, e0, e1, e2⟩ := exists_conj_mem_congruence hf u ε₀ h0 h1 b
  obtain ⟨x₁, hx₁⟩ := exists_psi_ne_one B u
  have hx0 : 0 < ‖x₁‖ := x_pos B u x₁ hx₁
  refine ⟨‖x₁‖ / ε₁, div_pos hx0 e0, fun W hW hL t κ hκ ne i bi => ?_⟩
  by_contra hc
  push Not at hc
  have hr : 0 < ‖(rt t i).val‖ := norm_pos_iff.2 (rt t i).ne_zero
  obtain ⟨s, hs⟩ : ∃ s : u.adicCompletion k, s = ((rt t i)⁻¹).val * x₁ := ⟨_, rfl⟩
  have ns : ‖s‖ ≤ ε₁ := by
    rw [hs, norm_mul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ hr]
    rw [div_lt_iff₀ e0] at hc
    linarith
  have k3 := e2 _ (congruence_conj_maximalCompact hf u ε₁ e0 e1 κ _ hκ (kc_el_of_norm_le u i bi s ε₁ e0.le ns))
  have k4 := hL _ k3.1 k3.2 (dg t * (κ * b))
  have k5 : (rt t i).val * s = x₁ := by rw [hs, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [mul_mul_conj_conj_eq, whittaker_diagonal_mul_elementary B u W hW t _ i bi, k5] at k4
  exact hx₁ (mul_right_cancel₀ ne (by rw [one_mul]; exact k4))

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
