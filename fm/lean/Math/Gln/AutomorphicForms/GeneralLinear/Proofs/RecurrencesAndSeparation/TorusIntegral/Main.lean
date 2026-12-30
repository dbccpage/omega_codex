import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.ShellIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Ctx ScaleCoordinate int_D norm_eq_of_norm_sub_lt₅)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

theorem part2_eq [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [μ.IsAddHaarMeasure] (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n)
    {ϖ : (v.adicCompletion k)ˣ} (hc : Ctx μ ϖ.val (q v)⁻¹) (hq : 1 < q v) (hn : 0 < n)
    {t : v.adicCompletion k} (ht : t ≠ 0) {θ : (Fin n → v.adicCompletion k) → ℂ} (hθ : IsUniformlyLocallyConstantBounded θ)
    {δ : ℝ} (h1 : ∀ x x', dist x x' < δ → θ x = θ x') {e : ℤ} (he : q v ^ (-e) < δ)
    {ε : GL (Fin n) (v.adicCompletion k) →₀ ℂ} (hε1 : ∀ (F : GL (Fin n) (v.adicCompletion k) → ℂ) g, (∀ u : (v.adicCompletion k)ˣ, Valued.v u.val = 1 → F (g * blockScalarDiagonal 1 u) = F g) → act ε F g = F g)
    {N : ℕ} {c : Fin N → ℂ} {m : Fin N → ℤ} {w : Fin N → Fin n → (v.adicCompletion k)ˣ}
    (hF : ∀ L, HasLevelAlong v (MonoidHom.id _) t L → ∀ s : ℂ, ∫ d, dL L d * th2 θ ⟨0, hn⟩ d * fac s d ∂(Measure.pi fun _ => μ) = ∑ j, c j * qs v s ^ m j * L (dg (w j)))
    {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} {B : ℝ} (hB : ∀ g, ‖Λ g‖ ≤ B) (hΛ : HasLevelAlong v (MonoidHom.id _) t Λ) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 < s.re) :
    ∫ d, f2 θ ⟨0, hn⟩ (q v ^ (-e)) Λ s d ∂(Measure.pi fun _ => μ) = ∑ r, (exp (e * ((n : ℂ) - 1) / 2 * (Real.log (q v) : ℂ)) * c r) * qs v s ^ (e + m r) *
      ∑' j : ℕ, qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act (ε.mapDomain fun y => blockScalarDiagonal 1 (ϖ ^ e) * y * dg (w r)) Λ (blockScalarDiagonal 1 (ϖ ^ j))) := by
  have q0 : 0 < q v := by linarith
  have qs0 : qs v s ≠ 0 := by rw [normCpow_eq_exp hq]; exact Complex.exp_ne_zero _
  have hi : Integrable (f2 θ ⟨0, hn⟩ (q v ^ (-e)) Λ s) (Measure.pi fun _ => μ) :=
    f_int hc C ht hΛ hB (UL_ite_of_UL hθ (fun d => ‖d ⟨0, hn⟩‖ ≤ q v ^ (-e)) (zpow_pos q0 _) fun x x' h p => ball_of hc ((co_dist x x' _).trans_lt h) p) hs.le
  rw [← (tail_sum hc hq ⟨0, hn⟩ θ e Λ s hi).tsum_eq]
  have term : ∀ j : ℕ, ∫ d in {d : Fin n → v.adicCompletion k | ‖d ⟨0, hn⟩‖ = q v ^ (-(e + j))}, f2 θ ⟨0, hn⟩ (q v ^ (-e)) Λ s d ∂(Measure.pi fun _ => μ) =
      ∑ r, (exp (e * ((n : ℂ) - 1) / 2 * (Real.log (q v) : ℂ)) * c r) * qs v s ^ (e + m r) *
        (qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act (ε.mapDomain fun y => blockScalarDiagonal 1 (ϖ ^ e) * y * dg (w r)) Λ (blockScalarDiagonal 1 (ϖ ^ j)))) := fun j => by
    rw [shell hc hq rfl h1 he Λ s j, kap hq hn s e j (norm_a hc (e + j)),
      shellIntegral_eq_sum (i0 := ⟨0, hn⟩) (c := fun r => c r * qs v s ^ m r) hε1 (fun g u hu => shellIntegral_invariant hc Bs rfl θ Λ s g hu) (fun g => hF _ (Lj_translate_left hΛ g) s) ϖ e j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [zpow_add₀ qs0]; ring
  rw [tsum_congr term, Summable.tsum_finsetSum fun r _ => (summable_shell_series hq hn hs ϖ _ hB).mul_left _]
  exact Finset.sum_congr rfl fun r _ => tsum_mul_left

theorem part2 [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [μ.IsAddHaarMeasure] (hA : RaySeriesSumClosure) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n)
    (hK : IsCompact (KO v n : Set (GL (Fin n) (v.adicCompletion k)))) {ϖ : (v.adicCompletion k)ˣ} (hc : Ctx μ ϖ.val (q v)⁻¹) (hq : 1 < q v) (hn : 0 < n)
    {t : v.adicCompletion k} (ht : t ≠ 0) {θ : (Fin n → v.adicCompletion k) → ℂ} (hθ : IsUniformlyLocallyConstantBounded θ) {r₀ : ℝ} (r0 : 0 < r₀) (hr : ∀ d, θ d ≠ 0 → ∀ i : Fin n, i.val ≠ 0 → r₀ ≤ ‖d i‖)
    {δ : ℝ} (h1 : ∀ x x', dist x x' < δ → θ x = θ x') {e : ℤ} (he : q v ^ (-e) < δ) :
    IsFiniteSumOfRaySeries v ϖ t fun Λ s => ∫ d, f2 θ ⟨0, hn⟩ (q v ^ (-e)) Λ s d ∂(Measure.pi fun _ => μ) := by
  obtain ⟨ε, hε1, hε2⟩ := avg_ex Bs C ht hK
  obtain ⟨N, c, m, w, hF⟩ := fin_sum2 hc hq C ht (shellSum_auxiliary_lemma hc hθ ⟨0, hn⟩) (r := min 1 r₀) (lt_min one_pos r0) (fun d hd i => by
    unfold th2 at hd
    by_cases p : ‖d ⟨0, hn⟩‖ = 1
    · rw [if_pos p] at hd
      by_cases ei : i = ⟨0, hn⟩
      · subst ei; rw [p]; exact min_le_left _ _
      · have := hr _ hd i (fun z => ei (Fin.ext z))
        rw [Function.update_of_ne ei] at this
        exact (min_le_right _ _).trans this
    · rw [if_neg p] at hd; exact absurd rfl hd)
  have R := raySeries_sum hA ϖ t Finset.univ (fun r Λ s => (exp (e * ((n : ℂ) - 1) / 2 * (Real.log (q v) : ℂ)) * c r) * qs v s ^ (e + m r) *
      ∑' j : ℕ, qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act (ε.mapDomain fun y => blockScalarDiagonal 1 (ϖ ^ e) * y * dg (w r)) Λ (blockScalarDiagonal 1 (ϖ ^ j))))
      fun r _ => (hA k v n ϖ t).2.2.1 (fun Λ s => ∑' j : ℕ, qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act (ε.mapDomain fun y => blockScalarDiagonal 1 (ϖ ^ e) * y * dg (w r)) Λ (blockScalarDiagonal 1 (ϖ ^ j))))
        (exp (e * ((n : ℂ) - 1) / 2 * (Real.log (q v) : ℂ)) * c r) (e + m r) (Rs_tsum_qs_pow_mul_act ϖ t (ε.mapDomain fun y => blockScalarDiagonal 1 (ϖ ^ e) * y * dg (w r)) (hε2 (ϖ ^ e) (w r)))
  refine (hA k v n ϖ t).2.2.2.2 _ (fun Λ s => ∫ d, f2 θ ⟨0, hn⟩ (q v ^ (-e)) Λ s d ∂(Measure.pi fun _ => μ)) (((n : ℝ) + 1) / 2) ?_ R
  intro Λ hW hΛ s hs
  obtain ⟨B, hB⟩ := hW.2
  exact part2_eq Bs C hc hq hn ht hθ h1 he hε1 hF hB hΛ hs

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_chr → GodementJacquet.ZetaIntegrandIntegrable → RaySeriesSumClosure → TorusIntegralRaySeries := by
  intro hbas hcmp _ hl hl2 _ _ _ hA k _ _ v μ _ n ϖ t θ hn hϖ ht hG
  obtain ⟨hprop, -, hall⟩ := hl k v
  obtain ⟨hz, hsc, -⟩ := hall μ inferInstance
  have Bs : AdeleComponentProperties k := hbas k
  have C : AdelicGLComponentProperties k n := hcmp k n
  have hK := ((hl2 k v μ inferInstance).cpt n).1
  have hq := q_gt v
  have q0 : 0 < q v := by linarith
  have hc : Ctx μ ϖ.val (q v)⁻¹ :=
    { r0 := inv_pos.2 q0
      r1 := inv_lt_one_of_one_lt₀ hq
      pi := by rw [((Bs.nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
      um := fun a b => ((Bs.nrm v a).2.2 b).2
      disc := fun t ht => by
        have hv0 : Valued.v t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
        refine ⟨-WithZero.log (Valued.v t), ?_⟩
        rw [((Bs.nrm v t).2.1 (-WithZero.log (Valued.v t))).1 (by rw [neg_neg, WithZero.exp_log hv0]), _root_.inv_zpow']
      zero := hz
      sc := hsc }
  obtain ⟨lc, cs, r₀, r0, hr⟩ := hG
  have hθ := uniformlyLocallyConstant_of_aux lc cs
  obtain ⟨δ, δ0, h1⟩ := hθ.1
  obtain ⟨e, he⟩ : ∃ e : ℤ, q v ^ (-e) < δ := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one δ0 hc.r1
    exact ⟨N, by rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow]⟩
  have c0 : 0 < q v ^ (-e) := zpow_pos q0 _
  have u1 : IsUniformlyLocallyConstantBounded fun d : Fin n → v.adicCompletion k => if q v ^ (-e) < ‖d ⟨0, hn⟩‖ then θ d else 0 :=
    UL_ite_of_UL hθ (fun d => q v ^ (-e) < ‖d ⟨0, hn⟩‖) c0 fun x x' h p => not_le.1 fun p' => not_le.2 p (ball_of hc ((co_dist x' x _).trans_lt (by rwa [dist_comm])) p')
  have u2 : IsUniformlyLocallyConstantBounded fun d : Fin n → v.adicCompletion k => if ‖d ⟨0, hn⟩‖ ≤ q v ^ (-e) then θ d else 0 :=
    UL_ite_of_UL hθ (fun d => ‖d ⟨0, hn⟩‖ ≤ q v ^ (-e)) c0 fun x x' h p => ball_of hc ((co_dist x x' _).trans_lt h) p
  have P1 := part1 hA hc hq C ht u1 (r := min (q v ^ (-e)) r₀) (lt_min c0 r0) (fun d hd i => by
    by_cases p : ‖d ⟨0, hn⟩‖ ≤ q v ^ (-e)
    · exact absurd (if_neg (not_lt.2 p)) hd
    · rw [if_pos (not_le.1 p)] at hd
      by_cases ei : i = ⟨0, hn⟩
      · subst ei; exact (min_le_left _ _).trans (not_le.1 p).le
      · exact (min_le_right _ _).trans (hr d hd i fun z => ei (Fin.ext z)))
  have P2 := part2 hA Bs C hK hc hq hn ht hθ r0 hr h1 he
  refine (hA k v n ϖ t).2.2.2.2 _ _ (((n : ℝ) + 1) / 2) (fun Λ hW hΛ s hs => ?_) ((hA k v n ϖ t).2.1 _ _ P1 P2)
  obtain ⟨B, hB⟩ := hW.2
  show _ = (∫ d, dL Λ d * (if q v ^ (-e) < ‖d ⟨0, hn⟩‖ then θ d else 0) * fac s d ∂(Measure.pi fun _ => μ)) + ∫ d, dL Λ d * (if ‖d ⟨0, hn⟩‖ ≤ q v ^ (-e) then θ d else 0) * fac s d ∂(Measure.pi fun _ => μ)
  rw [← integral_add (f_int hc C ht hΛ hB u1 hs.le) (f_int hc C ht hΛ hB u2 hs.le)]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  show dL Λ d * θ d * fac s d = dL Λ d * (if q v ^ (-e) < ‖d ⟨0, hn⟩‖ then θ d else 0) * fac s d + dL Λ d * (if ‖d ⟨0, hn⟩‖ ≤ q v ^ (-e) then θ d else 0) * fac s d
  by_cases p : ‖d ⟨0, hn⟩‖ ≤ q v ^ (-e)
  · rw [if_neg (not_lt.2 p), if_pos p]; ring
  · rw [if_pos (not_le.1 p), if_neg p]; ring

end GeneralLinearForms.Proofs₂.LocalTorusIntegral
