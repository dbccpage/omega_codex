import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.ValueAtIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteSeriesCharacterTriviality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (sup_uni_eq)
open GeneralLinearForms.Proofs₂.EisensteinCutoff (near_mono)

variable {k : Type} [Field k] [NumberField k]

theorem modulus_mul₉ {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, one_mul], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem additiveChar_mul_eq_one_of_unramified (B : AdeleComponentProperties k) (hp : St_psi) (c : k) (S : Finset (Pl k)) (hU : IsUnramifiedCharacterOff c S) (D : (Ad k)ˣ) (hD : IsDif D) (M : (Ad k)ˣ) (hM : ∀ v ∈ S, ‖pv v (algebraMap k (Ad k) c)‖ * ‖pv v M.val‖ ≤ 1)
    (x : Ad k) (x0 : pinf x = 0) (hx : ∀ v, ‖pv v x‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) : psi (algebraMap k _ c * x) = 1 := by
  have hψ := ps_of hp k
  have fT : {v : Pl k | ¬ ‖pv v (algebraMap k (Ad k) c)‖ ≤ 1}.Finite := B.ae (algebraMap k (Ad k) c)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl k), ∀ v, v ∈ T ↔ (¬ ‖pv v (algebraMap k (Ad k) c)‖ ≤ 1 ∧ v ∉ S) := ⟨fT.toFinset.filter (· ∉ S), fun v => by simp⟩
  have one : ∀ v ∉ S, ∀ t : v.adicCompletion k, ‖t‖ ≤ 1 → psi (algebraMap k _ c * ev v t) = 1 := by
    intro v hv t ht
    have d0 : pv v D.val ≠ 0 := by
      intro h0
      have : pv v D.val * pv v (D⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [h0, zero_mul] at this; exact zero_ne_one this
    have e : algebraMap k (Ad k) c * ev v t = D.val * ev v (pv v (algebraMap k (Ad k) c) / pv v D.val * t) := by
      refine B.ext _ _ ?_ fun w => ?_
      · rw [map_mul, map_mul, (B.ev v _).1, (B.ev v _).1, mul_zero, mul_zero]
      · by_cases hw : w = v
        · subst hw
          rw [map_mul, map_mul, (B.ev w _).2.1, (B.ev w _).2.1]; field_simp
        · rw [map_mul, map_mul, (B.ev v _).2.2 w hw, (B.ev v _).2.2 w hw, mul_zero, mul_zero]
    rw [e]
    refine (hD.2.2 v _).2 ?_ t ht
    rw [norm_div, hU.2 D hD v (by simpa using hv), div_self (norm_ne_zero_iff.2 d0)]
  have s1 : ∀ T' : Finset (Pl k), (∀ v ∈ T', v ∉ S) → psi (algebraMap k _ c * ∑ v ∈ T', ev v (pv v x)) = 1 := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => intro _; simp [hψ.zero]
    | insert v T' hv ih =>
      intro h
      rw [Finset.sum_insert hv, mul_add, hψ.add, ih fun w hw => h w (Finset.mem_insert_of_mem hw), mul_one]
      have hvS := h v (Finset.mem_insert_self _ _)
      refine one v hvS _ ?_
      have := hx v; rwa [if_neg hvS] at this
  have pvs : ∀ w, pv w (∑ v ∈ T, ev v (pv v x)) = if w ∈ T then pv w x else 0 := by
    intro w
    rw [map_sum]
    split_ifs with hw
    · rw [Finset.sum_eq_single w]
      · exact (B.ev w _).2.1
      · intro v _ hv; exact (B.ev v _).2.2 w (Ne.symm hv)
      · intro h; exact absurd hw h
    · exact Finset.sum_eq_zero fun v hv => (B.ev v _).2.2 w fun e => hw (e ▸ hv)
  have e : x = ∑ v ∈ T, ev v (pv v x) + (x - ∑ v ∈ T, ev v (pv v x)) := by ring
  rw [e, mul_add, hψ.add, s1 T (fun v hv => ((hT v).1 hv).2), one_mul]
  have it : IsIntegralAdele₂ (algebraMap k (Ad k) c * (x - ∑ v ∈ T, ev v (pv v x))) := by
    intro w
    rw [map_mul, map_sub, pvs, norm_mul]
    split_ifs with hw
    · simp
    · rw [sub_zero]
      by_cases hS : w ∈ S
      · have := hx w; rw [if_pos hS] at this
        exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (hM w hS)
      · have h1 : ‖pv w (algebraMap k (Ad k) c)‖ ≤ 1 := by
          by_contra hc; exact hw ((hT w).2 ⟨hc, hS⟩)
        have := hx w; rw [if_neg hS] at this
        exact mul_le_one₀ h1 (norm_nonneg _) this
  rw [(hp k).2.2.2.2 _ it]
  have p0 : pinf (algebraMap k (Ad k) c * (x - ∑ v ∈ T, ev v (pv v x))) = 0 := by
    rw [map_mul, map_sub, x0, map_sum, Finset.sum_eq_zero fun v _ => (B.ev v _).1]; simp
  rw [p0]
  have := (hp k).2.2.2.2 (0 : Ad k) (fun v => by simp)
  rw [map_zero, hψ.zero] at this; exact this.symm

variable [AdeleTopologyProperties k]

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → FourierCoefficientSlowlyIncreasing → EisensteinWhittakerDataExists := by
  intro _ hb _ _ hp hdif _ _ hcoM k _ _ _ i l c S a a' Φ Φ' _ hU hA hA'
  have B := hb k
  have hψ := ps_of hp k
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨M₁, m1, l1⟩ := hA.lev
  obtain ⟨M₂, m2, l2⟩ := hA'.lev
  obtain ⟨r₁, g1⟩ := hA.mg
  obtain ⟨r₂, g2⟩ := hA'.mg
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ v ∈ S, ‖pv v (algebraMap k (Ad k) c)‖ := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; exact Finset.sum_nonneg fun v _ => norm_nonneg _
  obtain ⟨M₃, m3, l3⟩ := GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.exists_modulus_norm_le B S (1 / (2 + σ)) (by positivity)
  have n3 : ∀ v, ‖pv v (M₁ * M₂ * M₃).val‖ = ‖pv v M₁.val‖ * ‖pv v M₂.val‖ * ‖pv v M₃.val‖ := fun v => by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul]
  have le3 : ∀ v, ‖pv v (M₁ * M₂ * M₃).val‖ ≤ ‖pv v M₃.val‖ := fun v => by
    rw [n3]; exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (m1.2.1 v) (norm_nonneg _) (m2.2.1 v))
  have le1 : ∀ v, ‖pv v (M₁ * M₂ * M₃).val‖ ≤ ‖pv v M₁.val‖ := fun v => by
    rw [n3, mul_assoc]; exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (m2.2.1 v) (norm_nonneg _) (m3.2.1 v))
  have le2 : ∀ v, ‖pv v (M₁ * M₂ * M₃).val‖ ≤ ‖pv v M₂.val‖ := fun v => by
    rw [n3, mul_comm ‖pv v M₁.val‖, mul_assoc]; exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (m1.2.1 v) (norm_nonneg _) (m3.2.1 v))
  have L1 : Lev Set.univ (M₁ * M₂ * M₃) Φ := fun y g hy => l1 y g (near_mono hy le1)
  have L2 : Lev Set.univ (M₁ * M₂ * M₃) Φ' := fun y g hy => l2 y g (near_mono hy le2)
  have lt : ∀ v ∈ S, ‖pv v (M₁ * M₂ * M₃).val‖ < 1 := fun v hv => lt_of_le_of_lt ((le3 v).trans (l3 v hv)) (by
    rw [div_lt_one (by positivity)]; linarith)
  have cM : ∀ v ∈ S, ‖pv v (algebraMap k (Ad k) c)‖ * ‖pv v (M₁ * M₂ * M₃).val‖ ≤ 1 := by
    intro v hv
    have h1 : ‖pv v (algebraMap k (Ad k) c)‖ ≤ σ := by rw [hσ]; exact Finset.single_le_sum (f := fun v => ‖pv v (algebraMap k (Ad k) c)‖) (fun _ _ => norm_nonneg _) hv
    calc _ ≤ σ * (1 / (2 + σ)) := mul_le_mul h1 ((le3 v).trans (l3 v hv)) (norm_nonneg _) σ0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have cs : Continuous fun x : Blk (i + l) l → EE k => (psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni x : GL (Fin (i + l)) (EE k))))).re := by
    refine Complex.continuous_re.comp (hψ.cont.comp (continuous_const.mul (B.cont.2.1.comp ?_)))
    simp only [sup_uni_eq]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have o0 : {x : Blk (i + l) l → EE k | 0 < (psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni x : GL (Fin (i + l)) (EE k))))).re} ∈ 𝓝 (0 : Blk (i + l) l → EE k) := by
    refine (isOpen_lt continuous_const cs).mem_nhds ?_
    show 0 < (psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni (0 : Blk (i + l) l → EE k) : GL (Fin (i + l)) (EE k))))).re
    rw [GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.unipotentBlock_zero, GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices.sup_one, map_zero, mul_zero, hψ.zero]; simp
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 o0
  obtain ⟨b, hb'⟩ : ∃ b : (Blk (i + l) l → EE k) → ℝ, ∀ x, b x = max 0 (1 - ‖x‖ / δ) := ⟨_, fun _ => rfl⟩
  have cb : Continuous b := by
    have : b = fun x => max 0 (1 - ‖x‖ / δ) := funext hb'
    rw [this]; exact continuous_const.max (continuous_const.sub (continuous_norm.div_const _))
  have bne : ∀ x, b x ≠ 0 → ‖x‖ < δ := by
    intro x hx
    by_contra hc
    apply hx
    rw [hb', max_eq_left]
    have : 1 ≤ ‖x‖ / δ := by rw [le_div_iff₀ δ0]; linarith [not_lt.1 hc]
    linarith
  have kb : HasCompactSupport b := HasCompactSupport.intro (isCompact_closedBall (0 : Blk (i + l) l → EE k) δ) fun x hx => by
    by_contra hc
    exact hx (by rw [Metric.mem_closedBall, dist_zero_right]; exact (bne x hc).le)
  have pb : ∀ x, 0 ≤ b x := fun x => by rw [hb']; exact le_max_left _ _
  have b0 : b 0 = 1 := by rw [hb']; simp
  have sm : ∀ x, b x ≠ 0 → 0 < (psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni x : GL (Fin (i + l)) (EE k))))).re := fun x hx =>
    hδ (by rw [Metric.mem_ball, dist_zero_right]; exact bne x hx)
  have md := modulus_mul₉ (modulus_mul₉ m1 m2) m3
  have pm := additiveChar_mul_eq_one_of_unramified B hp c S hU D hD (M₁ * M₂ * M₃) cM
  have w1 := hcoM k i r₁ c Φ 0 g1
  have w2 := hcoM k l r₂ c Φ' 0 g2
  exact ⟨M₁ * M₂ * M₃, b, ⟨⟨md, lt, ⟨L1, L2⟩, ⟨g1.1, g2.1, cb⟩, kb, pb⟩, b0, pm, sm⟩, ⟨⟨md, lt, ⟨w1.2 _ L1, w2.2 _ L2⟩, ⟨w1.1.1, w2.1.1, cb⟩, kb, pb⟩, b0, pm, sm⟩⟩

end GeneralLinearForms.Proofs₂.FiniteSeriesCharacterTriviality
