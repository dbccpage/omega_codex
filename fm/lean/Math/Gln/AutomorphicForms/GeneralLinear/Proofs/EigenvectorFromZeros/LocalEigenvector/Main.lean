import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.SquareZeroUnipotents
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.LocalGodementJacquetIntegral
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem lc_ite {X : Type} [TopologicalSpace X] {A : Set X} [∀ x, Decidable (x ∈ A)] (hA : IsClopen A) (c : ℂ) : IsLocallyConstant fun x => if x ∈ A then c else 0 :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases hx : x ∈ A
    · filter_upwards [hA.isOpen.mem_nhds hx] with y hy
      rw [if_pos hx, if_pos hy]
    · filter_upwards [hA.compl.isOpen.mem_nhds hx] with y hy
      rw [if_neg hx, if_neg hy]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ball (v : Pl k) (a b : Fin (m + 1)) (c : v.adicCompletion k) {r : ℝ} (hr : r ≠ 0) : IsClopen {x : Mx (m + 1) (v.adicCompletion k) | ‖x a b - c‖ ≤ r} := by
  have h : {x : Mx (m + 1) (v.adicCompletion k) | ‖x a b - c‖ ≤ r} = (fun x : Mx (m + 1) (v.adicCompletion k) => x a b) ⁻¹' Metric.closedBall c r := by
    ext x; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [h]
  exact (IsUltrametricDist.isClopen_closedBall c hr).preimage (continuous_apply_apply a b)

theorem ps1_mem (hB : AdeleComponentProperties k) (v : Pl k) (M : (Ad k)ˣ) (c : ℂ) : (fun x => c * IntegralLastRowIndicator (m := m) v M x) ∈ TsF (v.adicCompletion k) (m + 1) := by
  haveI := GeneralLinearForms.Proofs₂.SupportCuttingStep.proper hB v
  have r0 : ‖pv v M.val‖ ≠ 0 := norm_ne_zero_iff.2 fun e => by
    have h2 : pv v M.val * pv v M.inv = 1 := by rw [← map_mul, M.val_inv, map_one]
    rw [e, zero_mul] at h2; exact zero_ne_one h2
  set A : Set (Mx (m + 1) (v.adicCompletion k)) := {x | (∀ a b, ‖x a b‖ ≤ 1) ∧ ∀ b, ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ ‖pv v M.val‖} with hA
  have cA : IsClopen A := by
    have : A = (⋂ a, ⋂ b, {x | ‖x a b - 0‖ ≤ 1}) ∩ ⋂ b, {x | ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ ‖pv v M.val‖} := by
      ext x; simp [hA]
    rw [this]
    exact (isClopen_iInter_of_finite fun a => isClopen_iInter_of_finite fun b => ball v a b 0 one_ne_zero).inter
      (isClopen_iInter_of_finite fun b => ball v _ b _ r0)
  have e : (fun x => c * IntegralLastRowIndicator (m := m) v M x) = fun x => if x ∈ A then c else 0 := funext fun x => by
    unfold IntegralLastRowIndicator
    by_cases hx : x ∈ A
    · have hx' : (∀ a b, ‖x a b‖ ≤ 1) ∧ ∀ b, ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ ‖pv v M.val‖ := hx
      rw [if_pos hx', mul_one, if_pos hx]
    · have hx' : ¬ ((∀ a b, ‖x a b‖ ≤ 1) ∧ ∀ b, ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ ‖pv v M.val‖) := hx
      rw [if_neg hx', mul_zero, if_neg hx]
  rw [e]
  refine ⟨lc_ite cA c, HasCompactSupport.intro (K := Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1)
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _) fun x hx => ?_⟩
  rw [if_neg fun h => hx fun a _ b _ => by simpa using h.1 a b]

theorem localMatrixSize_le_size (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) : localMatrixSize v x ≤ sz x := by
  have h0 : ∀ a b, 0 ≤ ‖x.val a b‖ + ‖x.inv a b‖ := fun a b => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs : ∀ a b, ‖x.val a b‖ + ‖x.inv a b‖ ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖x.val a b‖ + ‖x.inv a b‖) (fun b _ => h0 a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖x.val a b‖ + ‖x.inv a b‖)) (fun a _ => Finset.sum_nonneg fun b _ => h0 a b) (Finset.mem_univ a))
  have hS : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h0 a b
  unfold localMatrixSize sz
  refine max_le (by linarith) (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun p => ?_
    have := hs p.1 p.2; have := norm_nonneg (x.inv p.1 p.2); linarith
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun p => ?_
    have := hs p.1 p.2; have := norm_nonneg (x.val p.1 p.2); linarith

theorem main : AdelicBasicFactsHold → GodementJacquet.FinitePlaceAdelicEmbedding → GodementJacquet.St_lcF2 → St_herm → FixedByMirabolicCongruenceSubgroup → CongruenceCosetSumEigenvalue → LocalGodementJacquetCosetSum → LocalZetaOfWhittakerRayVector := by
  intro kit glF _ _ m7k m7t m7s k _ _ _ _ m S v ϖ M c α a Φ hW hne hmg hsat μ _
  obtain ⟨r, hmg⟩ := hmg
  obtain ⟨C, hC⟩ := hmg.2
  have K1i := m7k k m S v ϖ M c α Φ hW
  have sums := m7t k m S v ϖ M c α Φ hW K1i
  obtain ⟨vol, σ, hvol, H⟩ := m7s k m v ϖ M μ r α hW.unif hW.deep
  obtain ⟨ι, hι, hGl⟩ := glF k v
  have cj : Continuous (finitePlaceEmbedding v : GL (Fin (m + 1 + 1)) (v.adicCompletion k) → G k (m + 1 + 1)) := by
    have := (hGl.hm (m + 1 + 1)).1
    rwa [hι] at this
  have ht := kit.ht k (m + 1 + 1)
  refine ⟨S, Φ, r, M, σ, fun x => ((vol : ℂ)⁻¹) * IntegralLastRowIndicator v M x, ps1_mem (kit.bas k) v M _, hne, hmg, hW.inv,
    fun y g hy => hW.lev y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩, hsat, fun s hs g => ?_⟩
  have h1 := H (fun x => Φ (g * finitePlaceEmbedding v x)) (hmg.1.comp (continuous_const.mul cj))
    ⟨|C| * (hh g * 3) ^ r, fun x => by
      have a1 : hh (g * finitePlaceEmbedding v x) ≤ hh g * 3 * sz x := by
        refine ((ht.one g).2.2.2 _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((ht.jF v x).trans (mul_le_mul_of_nonneg_left (localMatrixSize_le_size v x) (by norm_num))) (zero_le_one.trans (ht.one g).1)
      have a0 : 0 ≤ hh (g * finitePlaceEmbedding v x) := zero_le_one.trans (ht.one _).1
      calc ‖Φ (g * finitePlaceEmbedding v x)‖ ≤ C * hh (g * finitePlaceEmbedding v x) ^ r := hC _
        _ ≤ |C| * (hh g * 3 * sz x) ^ r := mul_le_mul (le_abs_self C) (pow_le_pow_left₀ a0 a1 r) (pow_nonneg a0 r) (abs_nonneg C)
        _ = |C| * (hh g * 3) ^ r * sz x ^ r := by rw [mul_pow, mul_assoc]⟩
    (fun x κ hκ => by rw [map_mul, ← mul_assoc, K1i κ hκ])
    (fun j R hR => by rw [sums j R hR g, map_one, mul_one]) s hs
  rw [map_one, mul_one] at h1
  have e : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => ((vol : ℂ)⁻¹) * IntegralLastRowIndicator v M x) Φ s g = (vol : ℂ)⁻¹ * LocalGodementJacquetZeta μ (MonoidHom.id _) (IntegralLastRowIndicator v M) (fun x => Φ (g * finitePlaceEmbedding v x)) s 1 := by
    unfold LocalGodementJacquetZeta
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [one_mul, MonoidHom.id_apply]
    ring
  rw [e, mul_left_comm, h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hvol.ne'), one_mul]

end GeneralLinearForms.Proofs₂.LocalEigenvectorTheorem
