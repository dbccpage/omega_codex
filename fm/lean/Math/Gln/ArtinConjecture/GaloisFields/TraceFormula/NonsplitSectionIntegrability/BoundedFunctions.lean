import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIntegrability
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaConvergence.SupportBound
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem sig_e (b : Q.y.K) : Q.σ (Q.e.f b) = Q.e.f b := (Q.fix _).2 ⟨b, rfl⟩
theorem sig_d : Q.σ Q.δv = -Q.δv := by rw [QL.δv, Q.ext, G.δσ, map_neg]
theorem delta_ne_zero₂ : Q.δv ≠ 0 := by
  rw [QL.δv]; exact (map_ne_zero (algebraMap k Q.x.K)).2 G.δne

theorem act_mul {n : ℕ} (s g g' : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act s (g * g') = Q.act (Q.act s g) g' := by
  simp only [QL.act, QL.entrywiseConjugate, Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc]

theorem exists_norm_le_of_norm_embedding_le (M : ℝ) : ∃ B : ℝ, ∀ b : Q.y.K, ‖Q.e.f b‖ ≤ M → ‖b‖ ≤ B := by
  have hc : ContinuousAt Q.e.f 0 := Q.e.cont.continuousAt
  have hM : (0:ℝ) < 1 / (max M 1 + 1) := by positivity
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hc _ hM
  refine ⟨ε⁻¹, fun b hb => ?_⟩
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hbpos : 0 < ‖b‖ := lt_trans (inv_pos.2 hε) hlt
  have hb0 : b ≠ 0 := norm_pos_iff.1 hbpos
  have h1 : dist b⁻¹ 0 < ε := by
    rw [dist_zero_right, norm_inv]; exact (inv_lt_comm₀ hε hbpos).1 hlt
  have h2 := hball h1
  rw [map_zero, dist_zero_right, map_inv₀, norm_inv] at h2
  have hf0 : 0 < ‖Q.e.f b‖ := norm_pos_iff.2 ((map_ne_zero Q.e.f).2 hb0)
  rw [one_div, inv_lt_inv₀ hf0 (by positivity)] at h2
  linarith [le_max_left M 1]

theorem loc_const {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {E : Type} [TopologicalSpace E] (f : E → Matrix (Fin n) (Fin n) Q.x.K) (hf : Continuous f)
    (hu : ∀ q, IsUnit (f q).det) (s : Matrix (Fin n) (Fin n) Q.x.K) :
    Continuous fun q => Φ (Q.act s (f q)) := by
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  rw [continuous_iff_continuousAt]; intro q0
  have hc : Continuous fun q => (f q0)⁻¹ * f q := continuous_const.mul hf
  have h1 : (f q0)⁻¹ * f q0 = 1 := Matrix.nonsing_inv_mul _ (hu q0)
  have hev : ∀ᶠ q in 𝓝 q0, (f q0)⁻¹ * f q ∈ V := by
    have h2 : Tendsto (fun q => (f q0)⁻¹ * f q) (𝓝 q0) (𝓝 1) := by
      have := hc.continuousAt (x := q0); rw [ContinuousAt, h1] at this; exact this
    exact h2 hV
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hev] with q hq
  have e : f q = f q0 * ((f q0)⁻¹ * f q) := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu q0), Matrix.one_mul]
  rw [e, act_mul, hinv _ _ hq]

theorem supp_bdd {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ∃ M : ℝ, ∀ s, Φ s ≠ 0 → ∀ a b, ‖s a b‖ ≤ M := by
  have hcont : Continuous fun s : Matrix (Fin n) (Fin n) Q.x.K => ∑ a, ∑ b, ‖s a b‖ := by fun_prop
  obtain ⟨M, hM⟩ := hΦ.2.2.1.isCompact.bddAbove_image hcont.continuousOn
  refine ⟨M, fun s hs a b => ?_⟩
  have h1 : ∑ a, ∑ b, ‖s a b‖ ≤ M := hM ⟨s, subset_tsupport _ hs, rfl⟩
  have h2 : ‖s a b‖ ≤ ∑ b, ‖s a b‖ :=
    Finset.single_le_sum (f := fun b => ‖s a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have h3 : ∑ b, ‖s a b‖ ≤ ∑ a, ∑ b, ‖s a b‖ :=
    Finset.single_le_sum (f := fun a => ∑ b, ‖s a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  linarith

theorem box_cpt {a b : ℕ} {K : Type} [NormedField K] [ProperSpace K] (M : ℝ) :
    IsCompact {S : Matrix (Fin a) (Fin b) K | ∀ i j, ‖S i j‖ ≤ M} := by
  have e : {S : Matrix (Fin a) (Fin b) K | ∀ i j, ‖S i j‖ ≤ M} =
      Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall (0 : K) M)) := by
    ext S
    show (∀ i j, ‖S i j‖ ≤ M) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, S i j ∈ Metric.closedBall (0 : K) M
    simp only [Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  rw [e]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem box_bound {a b : ℕ} {K : Type} [NormedField K] [ProperSpace K] {E : Type} [SeminormedAddCommGroup E]
    (f : Matrix (Fin a) (Fin b) K → E) (hf : Continuous f) (M : ℝ) :
    ∃ B : ℝ, ∀ S, (∀ i j, ‖S i j‖ ≤ M) → ‖f S‖ ≤ B := by
  obtain ⟨B, hB⟩ := (box_cpt M).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun S hS => hB S hS⟩

theorem integ_of {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (s : Matrix (Fin n) (Fin n) Q.x.K)
    (f : E → Matrix (Fin n) (Fin n) Q.x.K) (hf : Continuous f) (hu : ∀ q, IsUnit (f q).det)
    (c : E → ℂ) (hc : Continuous c)
    (hprop : ∀ M : ℝ, ∃ C : Set E, IsCompact C ∧ ∀ q, (∀ a b, ‖Q.act s (f q) a b‖ ≤ M) → q ∈ C) :
    Integrable (fun q => Φ (Q.act s (f q)) * c q) μ := by
  obtain ⟨M, hM⟩ := supp_bdd Q hΦ
  obtain ⟨C, hC, hq⟩ := hprop M
  refine ((loc_const Q hΦ f hf hu s).mul hc).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro hC (fun q hq' => ?_)
  by_contra hne
  exact hq' (hq q (hM _ (left_ne_zero_of_mul hne)))


theorem exists_norm_le_of_norm_ringHom_le {K L : Type} [NormedField K] [NormedField L] (g : K →+* L) (hg : Continuous g) (M : ℝ) :
    ∃ B : ℝ, ∀ b : K, ‖g b‖ ≤ M → ‖b‖ ≤ B := by
  have hc : ContinuousAt g 0 := hg.continuousAt
  have hM : (0:ℝ) < 1 / (max M 1 + 1) := by positivity
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hc _ hM
  refine ⟨ε⁻¹, fun b hb => ?_⟩
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hbpos : 0 < ‖b‖ := lt_trans (inv_pos.2 hε) hlt
  have hb0 : b ≠ 0 := norm_pos_iff.1 hbpos
  have h1 : dist b⁻¹ 0 < ε := by
    rw [dist_zero_right, norm_inv]; exact (inv_lt_comm₀ hε hbpos).1 hlt
  have h2 := hball h1
  rw [map_zero, dist_zero_right, map_inv₀, norm_inv] at h2
  have hf0 : 0 < ‖g b‖ := norm_pos_iff.2 ((map_ne_zero g).2 hb0)
  rw [one_div, inv_lt_inv₀ hf0 (by positivity)] at h2
  linarith [le_max_left M 1]

def Bd {P E : Type} [SeminormedAddCommGroup E] (S : Set P) (φ : P → E) : Prop := ∃ B : ℝ, ∀ q ∈ S, ‖φ q‖ ≤ B

section bd
variable {P E : Type} [SeminormedAddCommGroup E] {S : Set P}
theorem Bd_const (c : E) : Bd S (fun _ => c) := ⟨‖c‖, fun _ _ => le_rfl⟩
theorem Bd_zero : Bd S (fun _ => (0 : E)) := Bd_const 0
theorem Bd_congr {φ ψ : P → E} (h : ∀ q ∈ S, φ q = ψ q) (hψ : Bd S ψ) : Bd S φ := by
  obtain ⟨B, hB⟩ := hψ; exact ⟨B, fun q hq => (h q hq) ▸ hB q hq⟩
theorem Bd_add {φ ψ : P → E} (h1 : Bd S φ) (h2 : Bd S ψ) : Bd S (fun q => φ q + ψ q) := by
  obtain ⟨B1, h1⟩ := h1; obtain ⟨B2, h2⟩ := h2
  exact ⟨B1 + B2, fun q hq => (norm_add_le _ _).trans (add_le_add (h1 q hq) (h2 q hq))⟩
theorem Bd_neg {φ : P → E} (h1 : Bd S φ) : Bd S (fun q => -φ q) := by
  obtain ⟨B1, h1⟩ := h1; exact ⟨B1, fun q hq => by rw [norm_neg]; exact h1 q hq⟩
theorem Bd_sub {φ ψ : P → E} (h1 : Bd S φ) (h2 : Bd S ψ) : Bd S (fun q => φ q - ψ q) := by
  simp only [sub_eq_add_neg]; exact Bd_add h1 (Bd_neg h2)
theorem Bd_sum {ι : Type} (s : Finset ι) (φ : ι → P → E) (h : ∀ i ∈ s, Bd S (φ i)) :
    Bd S (fun q => ∑ i ∈ s, φ i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bd_zero (S := S) (E := E))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Bd_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end bd

section bdk
variable {P K : Type} [NormedRing K] {S : Set P}
theorem Bd_mul {φ ψ : P → K} (h1 : Bd S φ) (h2 : Bd S ψ) : Bd S (fun q => φ q * ψ q) := by
  obtain ⟨B1, h1⟩ := h1; obtain ⟨B2, h2⟩ := h2
  refine ⟨max B1 0 * max B2 0, fun q hq => (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul ((h1 q hq).trans (le_max_left _ _)) ((h2 q hq).trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)
end bdk

theorem Bd_cancel {P K : Type} [NormedField K] {S : Set P} {φ : P → K} (c : K) (hc : c ≠ 0)
    (h : Bd S (fun q => c * φ q)) : Bd S φ :=
  Bd_congr (fun q _ => by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]) (Bd_mul (Bd_const c⁻¹) h)

theorem Bd_map {P K L : Type} [NormedField K] [ProperSpace K] [NormedField L] {S : Set P} {φ : P → K}
    (g : K → L) (hg : Continuous g) (h : Bd S φ) : Bd S (fun q => g (φ q)) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : K) B).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun q hq => hC _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hB q hq)⟩

theorem bounded_of_bounded_ringHom_comp {P K L : Type} [NormedField K] [NormedField L] {S : Set P} {φ : P → K}
    (g : K →+* L) (hg : Continuous g) (h : Bd S (fun q => g (φ q))) : Bd S φ := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨B, hB⟩ := exists_norm_le_of_norm_ringHom_le g hg M
  exact ⟨B, fun q hq => hB _ (hM q hq)⟩

theorem Bd_cont {P K E : Type} [NormedField K] [ProperSpace K] [SeminormedAddCommGroup E] {S : Set P} {a b : ℕ}
    (F : Matrix (Fin a) (Fin b) K → E) (hF : Continuous F) (Ψ : P → Matrix (Fin a) (Fin b) K)
    (h : ∀ i j, Bd S (fun q => Ψ q i j)) : Bd S (fun q => F (Ψ q)) := by
  choose B hB using h
  obtain ⟨C, hC⟩ := box_bound F hF (∑ i, ∑ j, max (B i j) 0)
  refine ⟨C, fun q hq => hC _ (fun i j => (hB i j q hq).trans ?_)⟩
  refine (le_max_left _ 0).trans ?_
  have h1 : max (B i j) 0 ≤ ∑ j, max (B i j) 0 :=
    Finset.single_le_sum (f := fun j => max (B i j) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
  have h2 : ∑ j, max (B i j) 0 ≤ ∑ i, ∑ j, max (B i j) 0 :=
    Finset.single_le_sum (f := fun i => ∑ j, max (B i j) 0) (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
      (Finset.mem_univ i)
  linarith

local instance bxK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 400000 in
theorem isFiniteMeasureOnCompacts_muJ_prod_pi (n r j : ℕ) : IsFiniteMeasureOnCompacts ((Q.muJ n r j).prod (Measure.pi fun _ : Fin r => Q.Dx.dx)) := by
  haveI := Q.Dx.haar; haveI := Q.Dy.haar
  haveI h1 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx) := inferInstance
  haveI h2 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : TYd n r j => Q.Dy.dx) := inferInstance
  haveI h3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : TYk n r j => Q.Dx.dx) := inferInstance
  haveI h4 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx) := inferInstance
  haveI h5 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin r => Q.Dx.dx) := inferInstance
  haveI h34 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx)) := inferInstance
  haveI h234 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : TYd n r j => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx))) := inferInstance
  haveI h1234 : IsFiniteMeasureOnCompacts (Q.muJ n r j) := by unfold QL.muJ; infer_instance
  infer_instance
set_option synthInstance.maxHeartbeats 400000 in
theorem opM (n r j : ℕ) : OpensMeasurableSpace (Q.SectionCoordinates n r j × (Fin r → Q.x.K)) := by
  haveI h1 : OpensMeasurableSpace (Fin (j - r) × Fin r → Q.y.K) := inferInstance
  haveI h2 : OpensMeasurableSpace (TYd n r j → Q.y.K) := inferInstance
  haveI h3 : OpensMeasurableSpace (TYk n r j → Q.x.K) := inferInstance
  haveI h4 : OpensMeasurableSpace (Fin r × Fin (n - j - 1) → Q.x.K) := inferInstance
  haveI h5 : OpensMeasurableSpace (Fin r → Q.x.K) := inferInstance
  haveI h34 : OpensMeasurableSpace ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) := inferInstance
  haveI h234 : OpensMeasurableSpace ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) := inferInstance
  haveI h1234 : OpensMeasurableSpace (Q.SectionCoordinates n r j) := by unfold QL.SectionCoordinates; infer_instance
  infer_instance
end ArtinGaloisProofs.CoreIntegrability
