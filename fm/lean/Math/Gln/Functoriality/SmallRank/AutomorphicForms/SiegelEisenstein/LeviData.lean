import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelLeviData
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [T2Space H] {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} {μ : Measure H} {D : Set H}
theorem C2_zero : (0 : H → ℂ) ∈ C2 Γ 𝒩 μ D :=
  ⟨continuous_const, fun _ _ _ => rfl, MemLp.zero, fun _ _ _ _ _ _ => by simp⟩
theorem C2_smul {c : H → ℂ} (h : c ∈ C2 Γ 𝒩 μ D) (a : ℂ) : a • c ∈ C2 Γ 𝒩 μ D :=
  ⟨h.1.const_smul a, fun γ hγ g => by simp [h.2.1 γ hγ g], h.2.2.1.const_smul a, fun U hU ν E hq g => by
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h.2.2.2 U hU ν E hq g, mul_zero]⟩
theorem C2_add {A B : H → ℂ} (hA : A ∈ C2 Γ 𝒩 μ D) (hB : B ∈ C2 Γ 𝒩 μ D) : A + B ∈ C2 Γ 𝒩 μ D := by
  have := AbstractUnfolding.C2_sub hA (C2_smul hB (-1))
  simpa [sub_eq_add_neg] using this
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem rapid_zero : Rapid (0 : L1 E n → ℂ) := fun r => ⟨0, fun a => by simp⟩
theorem rapid_smul {c : L1 E n → ℂ} (h : Rapid c) (a : ℂ) : Rapid (a • c) := fun r =>
  let ⟨B, hB⟩ := h r
  ⟨‖a‖ * B, fun x => by rw [Pi.smul_apply, norm_smul, mul_assoc]; gcongr; exact hB x⟩
theorem rapid_add {c c' : L1 E n → ℂ} (h : Rapid c) (h' : Rapid c') : Rapid (c + c') := fun r => by
  obtain ⟨A, hA⟩ := h r
  obtain ⟨B, hB⟩ := h' r
  exact ⟨A + B, fun t => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hA t) (hB t))⟩
theorem resM_add (a b : AdelicUnitaryNN E n → ℂ) (x) : restrictToSiegelLevi (a + b) x = restrictToSiegelLevi a x + restrictToSiegelLevi b x := rfl
theorem resM_smul (c : ℂ) (a : AdelicUnitaryNN E n → ℂ) (x) : restrictToSiegelLevi (c • a) x = c • restrictToSiegelLevi a x := rfl
theorem resM_zero (x : AdelicUnitaryNN E n) : restrictToSiegelLevi (0 : AdelicUnitaryNN E n → ℂ) x = 0 := rfl
theorem resM_sub (a b : AdelicUnitaryNN E n → ℂ) (x) : restrictToSiegelLevi (a - b) x = restrictToSiegelLevi a x - restrictToSiegelLevi b x := rfl
theorem D_props {S : Setup π} {f Φ : AdelicUnitaryNN E n → ℂ} (h : Φ ∈ S.𝒟 f) : Φ ∈ 𝒢 f ∧
    (∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, Φ (u * x) = Φ x) ∧ ∀ x, restrictToSiegelLevi Φ x ∈ S.C2L ∧ Rapid (restrictToSiegelLevi Φ x) := by
  refine Submodule.span_induction (fun Φ h => h) ?_ ?_ ?_ h
  · exact ⟨zero_mem _, fun _ _ _ => rfl, fun x => ⟨C2_zero, rapid_zero⟩⟩
  · rintro a b - - ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact ⟨add_mem a1 b1, fun u hu x => by simp [a2 u hu x, b2 u hu x], fun x =>
      ⟨C2_add (a3 x).1 (b3 x).1, rapid_add (a3 x).2 (b3 x).2⟩⟩
  · rintro c a - ⟨a1, a2, a3⟩
    exact ⟨Submodule.smul_mem _ c a1, fun u hu x => by simp [a2 u hu x], fun x =>
      ⟨C2_smul (a3 x).1 c, rapid_smul (a3 x).2 c⟩⟩
theorem fin (S : Setup π) : IsFiniteMeasure (S.μL.restrict S.DL) :=
  isFiniteMeasure_restrict.2 ((LocalHarmonicAnalysis.reductionTheoryStatement_numberField E n) S.μL S.DL S.haarL S.fdL).1.ne
theorem one_le_nrmL (h1 : ∀ g : GL (EvenUnitaryIndex n) (AdeleRingProduct E), 1 ≤ ht g) (a : L1 E n) : 1 ≤ leviQuotientHeight a := le_ciInf fun γ => h1 _
theorem measurable_nrmL (hc : Continuous (ht (E := E) (ι := EvenUnitaryIndex n))) : Measurable (leviQuotientHeight (E := E) (n := n)) :=
  Measurable.iInf fun γ => (hc.comp (continuous_subtype_val.comp (continuous_adelicSiegelLevi₂.comp (continuous_subtype_val.comp
    (continuous_const.mul continuous_id))))).measurable
theorem adL_val_eq_one {a : L1 E n} : adL a.1 = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 a.2
theorem hH_mul_left_of_mem_UH₂ (sH : SiegelHeightProperties E n) {u} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (x : AdelicUnitaryNN E n) : hH (u * x) = hH x := by
  have := sH.2.2.2.1 1 u hu x
  rwa [map_one, one_mul, show adL (1 : LA E n) = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (one_mem _), one_mul] at this
theorem siegelHeight_normOne_levi_mul (sH : SiegelHeightProperties E n) (a : L1 E n) (x : AdelicUnitaryNN E n) : hH (mA a.1 * x) = hH x := by
  have := sH.2.2.2.1 a.1 1 (one_mem _) x
  rwa [mul_one, adL_val_eq_one, one_mul] at this
theorem resM_comp_log_siegelHeight_mul (sH : SiegelHeightProperties E n) (b : ℝ → ℂ) (Φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) :
    restrictToSiegelLevi (fun y => b (Real.log (hH y)) * Φ y) x = b (Real.log (hH x)) • restrictToSiegelLevi Φ x := funext fun a => by
  simp only [restrictToSiegelLevi, siegelHeight_normOne_levi_mul sH, Pi.smul_apply, smul_eq_mul]
theorem log_siegelHeight_mul_mem (sH : SiegelHeightProperties E n) {b : ℝ → ℂ} (hb : Continuous b) {f Φ : AdelicUnitaryNN E n → ℂ} (h : Φ ∈ 𝒢 f) :
    (fun y => b (Real.log (hH y)) * Φ y) ∈ 𝒢 f := by
  refine ⟨(hb.comp (Real.continuousOn_log.comp_continuous sH.1 fun x => (sH.2.1 x).ne')).mul h.1, fun x => ?_⟩
  have : onK (fun y => b (Real.log (hH y)) * Φ y) x = b (Real.log (hH x)) • onK Φ x := funext fun k => by
    simp only [onK, Pi.smul_apply, smul_eq_mul, sH.2.2.2.2.1 x k.1 k.2]
  rw [this]; exact Submodule.smul_mem _ _ (h.2 x)
theorem log_siegelHeight_mul_mem_setup (sH : SiegelHeightProperties E n) {S : Setup π} {b : ℝ → ℂ} (hb : Continuous b) {f Φ : AdelicUnitaryNN E n → ℂ} (h : Φ ∈ S.𝒟 f) :
    (fun y => b (Real.log (hH y)) * Φ y) ∈ S.𝒟 f := by
  refine Submodule.span_induction (fun Φ h => Submodule.subset_span ⟨log_siegelHeight_mul_mem sH hb h.1, fun u hu x => ?_, fun x => ?_⟩)
    (by simp only [Pi.zero_apply, mul_zero]; exact zero_mem _)
    (fun a b _ _ ha hb => by simp only [Pi.add_apply, mul_add]; exact add_mem ha hb)
    (fun c a _ ha => by simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ c ha) h
  · dsimp only; rw [h.2.1 u hu, hH_mul_left_of_mem_UH₂ sH hu]
  · rw [resM_comp_log_siegelHeight_mul sH]; exact ⟨C2_smul (h.2.2 x).1 _, rapid_smul (h.2.2 x).2 _⟩
theorem D_inj {S : Setup π} {f Φ : AdelicUnitaryNN E n → ℂ} (h : Φ ∈ S.𝒟 f) (h0 : ∀ x, restrictToSiegelLevi Φ x =ᵐ[S.μL.restrict S.DL] 0) :
    Φ = 0 := by
  have := S.haarL
  funext x
  have hp := (D_props h).2.2 x
  have hc := hp.1.1
  have h1 : ∫⁻ g, ‖restrictToSiegelLevi Φ x g‖ₑ ∂S.μL = 0 := by
    rw [IsFundamentalDomain.lintegral_eq_tsum'' S.fdL]
    refine ENNReal.tsum_eq_zero.2 fun γ => (lintegral_congr_ae ((h0 x).mono fun y hy => ?_)).trans lintegral_zero
    show ‖restrictToSiegelLevi Φ x (γ.1 * y)‖ₑ = 0
    rw [hp.1.2.1 _ γ.2, hy]; simp
  have h2 : restrictToSiegelLevi Φ x = 0 := by
    refine (hc.ae_eq_iff_eq S.μL continuous_zero).1 ?_
    filter_upwards [(lintegral_eq_zero_iff hc.measurable.enorm).1 h1] with g hg
    exact enorm_eq_zero.1 hg
  simpa [restrictToSiegelLevi] using congrFun h2 1
end UnitaryWhittaker.SiegelLeviData
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelLeviData
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem le_inf_pow {ι : Type} [Nonempty ι] {g : ι → ℝ} (g1 : ∀ i, 1 ≤ g i) {y C r : ℝ} (r0 : 0 ≤ r)
    (h : ∀ i, y ≤ C * g i ^ r) : y ≤ C * (⨅ i, g i) ^ r := by
  have bb : BddBelow (Set.range g) := ⟨1, by rintro _ ⟨i, rfl⟩; exact g1 i⟩
  have m1 : 1 ≤ ⨅ i, g i := le_ciInf g1
  by_contra hlt
  push Not at hlt
  have hc : ContinuousAt (fun t : ℝ => C * t ^ r) (⨅ i, g i) :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith)))
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds hlt))
  obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ i, g i) ε0)
  have := ciInf_le bb i
  have d : dist (g i) (⨅ i, g i) < ε := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  exact absurd (h i) (not_le.2 (hε d))
theorem mA_ratG_mem_rational (γ : GL (Fin n) E) : mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) ∈ ΓH E n := by
  refine mem_ΓU.2 ⟨(UnitaryLift.mH γ).1, Units.ext ?_⟩
  show (fromBlocks γ.val 0 0 (γ⁻¹).valᴴ).map (φK E) = fromBlocks (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ)).val 0 0
    ((jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ))⁻¹).valᴴ
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, fromBlocks_map]
  congr 1
  · simp
  · simp
  · rw [conjTranspose_map _ (fun x => φK_star x), ← map_inv]; rfl
theorem mA_inv_mul_mul_mem_UH (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : (mA a)⁻¹ * u * mA a ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  have := Hh.mA_conj_mem_UH a⁻¹ hu
  rwa [map_inv, inv_inv] at this
def siegelConstantTerm (S : Setup π) (φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : ℂ :=
  ∫ u in S.F ⟨n, S.hn, le_rfl⟩, φ (u.1 * x) ∂S.ν ⟨n, S.hn, le_rfl⟩
theorem constantTerm_eq_cP (S : Setup π) (f φ : AdelicUnitaryNN E n → ℂ) : (S.data f).constantTerm₂ (S.data f).p φ = siegelConstantTerm S φ := funext fun x => by
  simp only [EisensteinContinuation.Data.constantTerm₂, siegelConstantTerm, Setup.data, one_mul]; rfl
theorem cP_mA_rational_mul (S : Setup π) {φ : AdelicUnitaryNN E n → ℂ} (hφ : ∀ γ ∈ ΓH E n, ∀ x, φ (γ * x) = φ x) (γ : GL (Fin n) E) (y) :
    siegelConstantTerm S φ (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) * y) = siegelConstantTerm S φ y := by
  have q := S.q ⟨n, S.hn, le_rfl⟩
  have e := ConstantTermBlocks.SymplecticTransfer.IsQ.conj q (f := fun v => φ (v * y)) (x := mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ)) (fun δ hδ _ v => by simp [mul_assoc, hφ δ hδ])
    (mA_ratG_mem_rational γ) (fun u hu => mA_inv_mul_mul_mem_UH _ hu) (fun u hu => Hh.mA_conj_mem_UH _ hu)
  simp only [siegelConstantTerm]
  rw [← e]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have := hφ _ (inv_mem (mA_ratG_mem_rational γ)) (u.1 * (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) * y))
  simp only [mul_assoc] at this ⊢
  exact this.symm
theorem continuous_cP_mA_mul (S : Setup π) {φ : AdelicUnitaryNN E n → ℂ} (hφ : Continuous φ) (x : AdelicUnitaryNN E n) :
    Continuous fun a : L1 E n => siegelConstantTerm S φ (mA a.1 * x) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (S.q ⟨n, S.hn, le_rfl⟩) (f := fun (a : L1 E n) (u : SiegelUnipotentRadical n (AdeleRingProduct E)) => φ (u.1 * (mA a.1 * x)))
    (hφ.comp ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_adelicSiegelLevi₂.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const)))
theorem nrmH_le_ht (g : AdelicUnitaryNN E n) : unitaryQuotientHeight g ≤ ht g.1 :=
  calc unitaryQuotientHeight g = ⨅ γ : ΓH E n, ht (γ.1 * g).1 := rfl
    _ ≤ ht ((1 : ΓH E n).1 * g).1 :=
      ciInf_le ⟨1, by rintro _ ⟨γ, rfl⟩; exact AdelicUnitaryHeight.one_le_ht _⟩ (1 : ΓH E n)
    _ = ht g.1 := by simp
theorem one_le_nrmH (g : AdelicUnitaryNN E n) : 1 ≤ unitaryQuotientHeight g := le_ciInf fun γ => AdelicUnitaryHeight.one_le_ht _
theorem norm_cP_mA_mul_le (S : Setup π) (x : AdelicUnitaryNN E n) (r : ℝ) : ∃ C r' : ℝ, ∀ φ : AdelicUnitaryNN E n → ℂ, Continuous φ →
    (∀ γ ∈ ΓH E n, ∀ x, φ (γ * x) = φ x) → ∀ B, (∀ y, ‖φ y‖ ≤ B * unitaryQuotientHeight y ^ r) →
    ∀ a : L1 E n, ‖siegelConstantTerm S φ (mA a.1 * x)‖ ≤ C * B * leviQuotientHeight a ^ r' := by
  have q := S.q ⟨n, S.hn, le_rfl⟩
  obtain ⟨K, hK, hFK⟩ := q.2.2.2
  obtain ⟨M, hM⟩ := (hK.image continuous_subtype_val).exists_bound_of_continuousOn
    (AdelicUnitaryHeight.ht_cont.comp continuous_subtype_val).continuousOn
  have := ConstantTermBlocks.SymplecticTransfer.IsQ.fin q
  have B0 : ∀ φ : AdelicUnitaryNN E n → ℂ, ∀ B, (∀ y, ‖φ y‖ ≤ B * unitaryQuotientHeight y ^ r) → 0 ≤ B := fun φ B h => by
    have := (norm_nonneg _).trans (h 1)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (one_pos.trans_le (one_le_nrmH 1)) r)
  rcases le_or_gt r 0 with r0 | r0
  · refine ⟨1, 0, fun φ hc hφ B h a => ?_⟩
    rw [Real.rpow_zero, one_mul, mul_one]
    refine ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le q (.of_forall fun u => (h _).trans ?_)
    exact mul_le_of_le_one_right (B0 φ B h) (Real.rpow_le_one_of_one_le_of_nonpos (one_le_nrmH _) r0)
  · set c1 := |M| * ht x.1
    refine ⟨c1 ^ r, r, fun φ hc hφ B h a => ?_⟩
    have b0 := B0 φ B h
    have key : ∀ γ : AutomorphicRepresentationsGL.Γ1 E (Fin n), ‖siegelConstantTerm S φ (mA a.1 * x)‖ ≤ (c1 ^ r * B) * ht (mA (γ.1 * a).1).1 ^ r := fun γ => by
      obtain ⟨δ, hδ⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 γ.2
      have e : siegelConstantTerm S φ (mA a.1 * x) = siegelConstantTerm S φ (mA (γ.1 * a).1 * x) := by
        rw [Subgroup.coe_mul, ← hδ, map_mul, mul_assoc, cP_mA_rational_mul S hφ]
      rw [e]
      refine ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le q ((ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono fun u hu => (h _).trans ?_)
      have h1 : ht u.1.1 ≤ |M| := (le_trans (le_abs_self _) (by simpa using hM _ ⟨u, hFK hu, rfl⟩)).trans (le_abs_self _)
      have h2 := AdelicUnitaryHeight.ht_mul (u.1 * mA (γ.1 * a).1).1 x.1
      have h3 := AdelicUnitaryHeight.ht_mul u.1.1 (mA (γ.1 * a).1).1
      have e3 : unitaryQuotientHeight (u.1 * (mA (γ.1 * a).1 * x)) ≤ c1 * ht (mA (γ.1 * a).1).1 := by
        refine (nrmH_le_ht _).trans ?_
        rw [← mul_assoc]
        have k1 := AdelicUnitaryHeight.one_le_ht (mA (γ.1 * a).1).1
        have k2 := AdelicUnitaryHeight.one_le_ht x.1
        calc ht (u.1 * mA (γ.1 * a).1 * x).1 ≤ ht (u.1 * mA (γ.1 * a).1).1 * ht x.1 := h2
          _ ≤ (ht u.1.1 * ht (mA (γ.1 * a).1).1) * ht x.1 := mul_le_mul_of_nonneg_right h3 (by linarith)
          _ ≤ (|M| * ht (mA (γ.1 * a).1).1) * ht x.1 := by gcongr
          _ = c1 * ht (mA (γ.1 * a).1).1 := by ring
      calc B * unitaryQuotientHeight (u.1 * (mA (γ.1 * a).1 * x)) ^ r ≤ B * (c1 * ht (mA (γ.1 * a).1).1) ^ r :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [one_le_nrmH (u.1 * (mA (γ.1 * a).1 * x))]) e3 r0.le) b0
        _ = _ := by rw [Real.mul_rpow (by have := AdelicUnitaryHeight.one_le_ht x.1; positivity) (by linarith [AdelicUnitaryHeight.one_le_ht (mA (γ.1 * a).1).1])]; ring
    exact le_inf_pow (fun γ => AdelicUnitaryHeight.one_le_ht _) r0.le key
end UnitaryWhittaker.SiegelLeviData
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelLeviData
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K UnitaryWhittaker.UnitaryCuspidalDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ matL pF pI d1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem iteratedDifference_add₆ {α : Type} (f g : α → ℂ) (l : List (α → α)) (x : α) :
    IteratedDifference₅ l (fun y => f y + g y) x = IteratedDifference₅ l f x + IteratedDifference₅ l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => simp only [IteratedDifference₅, ih]; ring
theorem GD_const_mul {α : Type} (c : ℂ) (f : α → ℂ) (l : List (α → α)) (x : α) :
    IteratedDifference₅ l (fun y => c * f y) x = c * IteratedDifference₅ l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => simp only [IteratedDifference₅, ih]; ring
variable (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure]
def HasDifferenceKernelEstimate (h : AdelicUnitaryNN E n → ℂ) : Prop := Continuous h ∧ HasCompactSupport h ∧
  (∃ V ∈ 𝓝 (1 : GL (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ∀ y : AdelicUnitaryNN E n, pI y.1 = 1 → pF y.1 ∈ V → ∀ z, h (y⁻¹ * z) = h z) ∧
  ∃ K2 : Set (AdelicUnitaryNN E n), IsCompact K2 ∧ ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∀ φ : AdelicUnitaryNN E n → ℂ, Continuous φ → ∀ g (A : ℝ), 0 ≤ A → ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A →
    ∀ (ε : ℝ) (l : List (AdelicUnitaryNN E n)), 0 ≤ ε → ε ≤ ε0 → l.length = j → (∀ y ∈ l, y ∈ ArchimedeanSubgroup (EvenFormMatrix n (AdeleRingProduct E)) ∧ dU y⁻¹ ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => cv μ h φ (g * y)) 1‖ ≤ B * ε ^ j * A
theorem HasDifferenceKernelEstimate.gen {h : AdelicUnitaryNN E n → ℂ} (hh : IsGen h) : HasDifferenceKernelEstimate μ h := by
  letI : LinearOrder (EvenUnitaryIndex n) := LinearOrder.lift' (Fintype.equivFin (EvenUnitaryIndex n)) (Fintype.equivFin _).injective
  obtain ⟨k, V, hV, hVi⟩ := ker_and_exists_nhds_left_invariant hh
  obtain ⟨K2, hK2, H⟩ := diff (μ := μ) k
  exact ⟨hh.cont, hh.1, ⟨V, hV, hVi⟩, K2, hK2, H⟩
theorem cv_add_left {a b φ : AdelicUnitaryNN E n → ℂ} (ha : Continuous a) (hsa : HasCompactSupport a) (hb : Continuous b)
    (hsb : HasCompactSupport b) (hφ : Continuous φ) (g : AdelicUnitaryNN E n) : cv μ (a + b) φ g = cv μ a φ g + cv μ b φ g := by
  have i1 := (ha.mul (hφ.comp (continuous_const_mul g))).integrable_of_hasCompactSupport (μ := μ) hsa.mul_right
  have i2 := (hb.mul (hφ.comp (continuous_const_mul g))).integrable_of_hasCompactSupport (μ := μ) hsb.mul_right
  simp only [cv, Pi.add_apply, add_mul]
  exact integral_add i1 i2
theorem cv_smul_left (c : ℂ) (a φ : AdelicUnitaryNN E n → ℂ) (g : AdelicUnitaryNN E n) : cv μ (c • a) φ g = c * cv μ a φ g := by
  simp only [cv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem HasDifferenceKernelEstimate.zero : HasDifferenceKernelEstimate μ (0 : AdelicUnitaryNN E n → ℂ) :=
  ⟨continuous_const, HasCompactSupport.zero, ⟨Set.univ, univ_mem, fun _ _ _ _ => rfl⟩, ∅, isCompact_empty,
    fun j => ⟨0, 1, le_rfl, one_pos, fun φ _ g A _ _ ε l _ _ _ _ => by
      have : (fun y => cv μ (0 : AdelicUnitaryNN E n → ℂ) φ (g * y)) = fun _ => 0 := funext fun y => by simp [cv]
      rw [this, iteratedDifference_zero₃, norm_zero]; simp⟩⟩
theorem HasDifferenceKernelEstimate.add {a b : AdelicUnitaryNN E n → ℂ} (ha : HasDifferenceKernelEstimate μ a) (hb : HasDifferenceKernelEstimate μ b) : HasDifferenceKernelEstimate μ (a + b) := by
  obtain ⟨ac, as, ⟨V, hV, hVi⟩, K, hK, H⟩ := ha
  obtain ⟨bc, bs, ⟨V', hV', hVi'⟩, K', hK', H'⟩ := hb
  refine ⟨ac.add bc, as.add bs, ⟨V ∩ V', inter_mem hV hV', fun y h1 h2 z => by
    simp [hVi y h1 h2.1 z, hVi' y h1 h2.2 z]⟩, K ∪ K', hK.union hK', fun j => ?_⟩
  obtain ⟨B, e, B0, e0, H⟩ := H j
  obtain ⟨B', e', B0', e0', H'⟩ := H' j
  refine ⟨B + B', min e e', by positivity, lt_min e0 e0', fun φ hφ g A A0 hA ε l a1 a2 a3 a4 => ?_⟩
  have m1 : ∫⁻ x in K, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A :=
    (lintegral_mono_set Set.subset_union_left).trans hA
  have m2 : ∫⁻ x in K', ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A :=
    (lintegral_mono_set Set.subset_union_right).trans hA
  have e1 : (fun y => cv μ (a + b) φ (g * y)) = fun y => cv μ a φ (g * y) + cv μ b φ (g * y) :=
    funext fun y => cv_add_left μ ac as bc bs hφ _
  rw [e1, iteratedDifference_add₆]
  refine (norm_add_le _ _).trans ?_
  have k1 := H φ hφ g A A0 m1 ε l a1 (a2.trans (min_le_left _ _)) a3 a4
  have k2 := H' φ hφ g A A0 m2 ε l a1 (a2.trans (min_le_right _ _)) a3 a4
  nlinarith
theorem HasDifferenceKernelEstimate.smul {a : AdelicUnitaryNN E n → ℂ} (ha : HasDifferenceKernelEstimate μ a) (c : ℂ) : HasDifferenceKernelEstimate μ (c • a) := by
  obtain ⟨ac, as, ⟨V, hV, hVi⟩, K, hK, H⟩ := ha
  refine ⟨ac.const_smul c, as.smul_left, ⟨V, hV, fun y h1 h2 z => by simp [hVi y h1 h2 z]⟩, K, hK, fun j => ?_⟩
  obtain ⟨B, e, B0, e0, H⟩ := H j
  refine ⟨‖c‖ * B, e, by positivity, e0, fun φ hφ g A A0 hA ε l a1 a2 a3 a4 => ?_⟩
  have e1 : (fun y => cv μ (c • a) φ (g * y)) = fun y => c * cv μ a φ (g * y) :=
    funext fun y => cv_smul_left μ c a φ _
  rw [e1, GD_const_mul, norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((H φ hφ g A A0 hA ε l a1 a2 a3 a4).trans_eq (by ring)) (norm_nonneg _)
theorem HasDifferenceKernelEstimate.test {h : AdelicUnitaryNN E n → ℂ} (hh : h ∈ UnitaryTestFunctions (EvenFormMatrix n (AdeleRingProduct E))) : HasDifferenceKernelEstimate μ h :=
  Submodule.span_induction (fun a ha => HasDifferenceKernelEstimate.gen μ ha) (HasDifferenceKernelEstimate.zero μ) (fun a b _ _ ha hb => ha.add μ hb)
    (fun c a _ ha => ha.smul μ c) hh
end UnitaryWhittaker.SiegelLeviData
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelLeviData
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ matL pF pI d1 aT adK KD IsNormOneEmbedding AD eR eC adeleRingProduct_ext)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev normOneGLInclusion (E : Type) [Field E] [NumberField E] (n : ℕ) : AutomorphicRepresentationsGL.G1 E (Fin n) →* GL (Fin n) (AdeleRingProduct E) :=
  jG.comp (AutomorphicRepresentationsGL.G1 E (Fin n)).subtype
theorem setupX : ∃ (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (P : KD (adK χ) (Fin n)), IsNormOneEmbedding (adK χ) (normOneGLInclusion E n) (AutomorphicRepresentationsGL.Γ1 E (Fin n)) ∧
    ∀ c : Fin n, (∃ b, c < b) → LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (normOneGLInclusion E n) c ∈ AutomorphicRepresentationsGL.𝒩 E (Fin n) := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := Fin n)
  let P : KD (adK χ) (Fin n) := ⟨AdelicMaximalCompact₂ E _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have ld : ∀ g : AutomorphicRepresentationsGL.GA E (Fin n), (adK χ).LogDet₂ (jG g) = 0 ↔ g ∈ AutomorphicRepresentationsGL.G1 E (Fin n) := fun g => by
    rw [AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, AutomorphicRepresentationsGL.mem_normOneSubgroup]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0 ↔ _
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (AutomorphicRepresentationsGL.ideleNorm_pos₂ _), fun h => by rw [h, Real.log_one]⟩
  refine ⟨χ, P, ⟨LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.comp AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal, fun g => ⟨fun ⟨h, e⟩ => e ▸ (ld _).2 h.2,
      fun h => ⟨⟨tG g, (ld _).1 (by rwa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])⟩, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g⟩⟩, fun h => AutomorphicRepresentationsGL.mem_Γ1.trans (exists_congr fun γ =>
      LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective.eq_iff.symm)⟩, fun c hc => ⟨c, hc, Subgroup.ext fun u => ?_⟩⟩
  rw [Subgroup.mem_comap, SymplecticTransfer.mem_unipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (eR w), fun w => h.map (eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_) ((h.2.2 a b hab).trans ?_) <;>
    simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem star_archimedeanExp (t : ℝ) : star (LocalHarmonicAnalysis.FlathNumberField.eA t : AdeleRingProduct E) = LocalHarmonicAnalysis.FlathNumberField.eA t := by
  show (star (algebraMap ℝ (ArchimedeanCompletionProduct E) (Real.exp t)), star (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = (algebraMap ℝ (ArchimedeanCompletionProduct E) (Real.exp t), 1)
  rw [star_one]
  congr 1
  exact Prod.ext (funext fun w => star_trivial _) (funext fun w => Complex.conj_ofReal _)
theorem mH_aT_val (τ : Fin n → ℝ) : (mH (aT τ : GL (Fin n) (AdeleRingProduct E))).1 = aT (Sum.elim τ (-τ)) := by
  refine Units.ext ?_
  show fromBlocks (aT τ : GL (Fin n) (AdeleRingProduct E)).val 0 0 ((aT τ : GL (Fin n) (AdeleRingProduct E))⁻¹).valᴴ = (aT (Sum.elim τ (-τ))).val
  rw [LocalHarmonicAnalysis.FlathNumberField.aT_inv]
  show fromBlocks (diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (τ i)) 0 0 (diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA ((-τ) i))ᴴ =
    diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (Sum.elim τ (-τ) i)
  rw [diagonal_conjTranspose, fromBlocks_diagonal]
  congr 1
  funext i
  rcases i with i | i
  · rfl
  · exact star_archimedeanExp _
theorem ht_mH_aT_le (τ : Fin n → ℝ) {h : ℝ} (h0 : 0 ≤ h) (hh : ∀ i, |τ i| ≤ h) :
    ht (mH (aT τ : GL (Fin n) (AdeleRingProduct E))).1 ≤ (1 + Fintype.card (EvenUnitaryIndex n) ^ 2) * Real.exp h := by
  let _ : LinearOrder (EvenUnitaryIndex n) := LinearOrder.lift' (Fintype.equivFin (EvenUnitaryIndex n)) (Fintype.equivFin _).injective
  rw [mH_aT_val]
  refine (UnitaryCuspidalDecay.ht_aT _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  rcases i with i | i
  · simpa [Real.norm_eq_abs] using hh i
  · simpa [Real.norm_eq_abs] using hh i
theorem generalLinearGroup_map_mH {T : Type} [CommRing T] [StarRing T] (f : AdeleRingProduct E →+* T) (hf : ∀ z, f (star z) = star (f z))
    (M : GL (Fin n) (AdeleRingProduct E)) : GeneralLinearGroup.map f (mH M).1 = (mH (GeneralLinearGroup.map f M)).1 := by
  refine Units.ext ?_
  show (fromBlocks M.val 0 0 (M⁻¹).valᴴ).map f = fromBlocks (M.val.map f) 0 0 ((GeneralLinearGroup.map f M)⁻¹).valᴴ
  rw [fromBlocks_map, conjTranspose_map _ (fun z => hf z), ← map_inv, Matrix.map_zero _ (map_zero f)]
  rfl
theorem pI_mH_eq_one {M : GL (Fin n) (AdeleRingProduct E)} (h : pI M = 1) : pI (mH M).1 = 1 := by
  rw [generalLinearGroup_map_mH (RingHom.fst _ _) (fun z => rfl), show GeneralLinearGroup.map (RingHom.fst (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) M = 1 from h,
    map_one]; rfl
theorem pF_mH_eq_one {M : GL (Fin n) (AdeleRingProduct E)} (h : pF M = 1) : pF (mH M).1 = 1 := by
  rw [generalLinearGroup_map_mH (RingHom.snd _ _) (fun z => rfl), show GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) M = 1 from h,
    map_one]; rfl
theorem d1_mH_le_max (M : GL (Fin n) (AdeleRingProduct E)) : d1 (mH M).1 ≤ max (d1 M) (d1 M⁻¹) := by
  have p : 0 ≤ max (d1 M) (d1 M⁻¹) := (norm_nonneg _).trans (le_max_left _ _)
  have k : ∀ (N : GL (Fin n) (AdeleRingProduct E)) a b, ‖(N.val a b).1 - ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct E)) a b).1‖ ≤ d1 N :=
    fun N a b => (norm_le_pi_norm ((matL N - matL (1 : GL (Fin n) (AdeleRingProduct E))) a) b).trans
      (norm_le_pi_norm (matL N - matL (1 : GL (Fin n) (AdeleRingProduct E))) a)
  refine (pi_norm_le_iff_of_nonneg p).2 fun i => (pi_norm_le_iff_of_nonneg p).2 fun j => ?_
  show ‖((mH M).1.val i j).1 - (((1 : GL (EvenUnitaryIndex n) (AdeleRingProduct E)) : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AdeleRingProduct E)) i j).1‖ ≤ _
  rw [Units.val_one]
  rcases i with a | a <;> rcases j with b | b
  · have := (k M a b).trans (le_max_left (d1 M) (d1 M⁻¹))
    simpa [mat_siegelLevi_adelic, one_apply] using this
  · simpa [mat_siegelLevi_adelic, one_apply] using p
  · simpa [mat_siegelLevi_adelic, one_apply] using p
  · have e : ((mH M).1.val (.inr a) (.inr b)).1 - ((1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AdeleRingProduct E)) (.inr a) (.inr b)).1 =
        star ((M⁻¹.val b a).1 - ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct E)) b a).1) := by
      rw [star_sub]
      show (star (M⁻¹.val b a)).1 - _ = _
      congr 1
      simp only [one_apply, Sum.inr.injEq]
      by_cases e : a = b
      · subst e; simp
      · simp [e, Ne.symm e]
    rw [e, norm_star]
    exact (k M⁻¹ b a).trans (le_max_right _ _)
theorem ht_sieg {ω Ω : Set (GL (Fin n) (AdeleRingProduct E))} (hω : IsCompact ω) (hΩ : IsCompact Ω) : ∃ C, 0 ≤ C ∧
    ∀ (g : AutomorphicRepresentationsGL.G1 E (Fin n)), ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ (τ : Fin n → ℝ) (h : ℝ), 0 ≤ h → (∀ i, |τ i| ≤ h) →
      normOneGLInclusion E n g = υ * aT τ * k → ht (mA g.1).1 ≤ C * Real.exp h := by
  have c : Continuous fun M : GL (Fin n) (AdeleRingProduct E) => ht (mH M).1 := AdelicUnitaryHeight.ht_cont.comp (continuous_subtype_val.comp continuous_siegelLevi₃)
  obtain ⟨M1, h1⟩ := hω.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨M2, h2⟩ := hΩ.exists_bound_of_continuousOn c.continuousOn
  refine ⟨|M1| * (1 + Fintype.card (EvenUnitaryIndex n) ^ 2) * |M2|, by positivity, fun g υ hυ k hk τ h h0 hh e => ?_⟩
  set a : GL (Fin n) (AdeleRingProduct E) := aT τ with ha
  have e0 : mA g.1 = mH (normOneGLInclusion E n g) := rfl
  have e1 : mA g.1 = mH υ * mH a * mH k := by rw [e0, e, map_mul, map_mul]
  have b1 : ht (mH υ).1 ≤ |M1| := (le_abs_self _).trans ((h1 υ hυ).trans (le_abs_self _))
  have b2 : ht (mH k).1 ≤ |M2| := (le_abs_self _).trans ((h2 k hk).trans (le_abs_self _))
  have b3 : ht (mH a).1 ≤ (1 + Fintype.card (EvenUnitaryIndex n) ^ 2) * Real.exp h := ht_mH_aT_le (E := E) τ h0 hh
  have p1 := AdelicUnitaryHeight.one_le_ht (mH υ).1
  have p2 := AdelicUnitaryHeight.one_le_ht (mH a).1
  have p3 := AdelicUnitaryHeight.one_le_ht (mH k).1
  have q1 := AdelicUnitaryHeight.ht_mul (mH υ).1 (mH a).1
  have q2 := AdelicUnitaryHeight.ht_mul ((mH υ).1 * (mH a).1) (mH k).1
  have q3 : ht (mH υ).1 * ht (mH a).1 ≤ |M1| * ((1 + Fintype.card (EvenUnitaryIndex n) ^ 2) * Real.exp h) :=
    mul_le_mul b1 b3 (by linarith) (by linarith)
  have q4 := mul_le_mul (q1.trans q3) b2 (by linarith) (by positivity)
  rw [e1]
  exact q2.trans (q4.trans_eq (by ring))
end UnitaryWhittaker.SiegelLeviData
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Lw
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K UnitaryWhittaker.SiegelLeviData
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ matL pF pI d1 aT adK KD IsNormOneEmbedding AD fin_comm aT_F d1_conj contract conj_U)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure]
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL (Fin n) (AdeleRingProduct E)}
  (m : H →* AdelicUnitaryNN E n) (hmj : ∀ a, (m a).1 = (mH (j a)).1)
def ConvolutionOnLeviTranslate (h Φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (a : H) : ℂ := cv μ h Φ (m a * x)
theorem d1_conj_le (c g : GL (EvenUnitaryIndex n) (AdeleRingProduct E)) : d1 (c⁻¹ * g * c) ≤
    (Fintype.card (EvenUnitaryIndex n) : ℝ) * ((Fintype.card (EvenUnitaryIndex n) : ℝ) * (‖matL c⁻¹‖ * d1 g) * ‖matL c‖) := by
  let _ : LinearOrder (EvenUnitaryIndex n) := LinearOrder.lift' (Fintype.equivFin (EvenUnitaryIndex n)) (Fintype.equivFin _).injective
  exact d1_conj (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) c g
def iF (x : AdelicUnitaryNN E n) (g u : H) : AdelicUnitaryNN E n := x⁻¹ * m (g⁻¹ * u * g) * x
theorem iF_mul (x : AdelicUnitaryNN E n) (g u v : H) : iF m x g (u * v) = iF m x g u * iF m x g v := by
  have : g⁻¹ * (u * v) * g = (g⁻¹ * u * g) * (g⁻¹ * v * g) := by group
  simp only [iF, this, map_mul]; group
theorem iF_one (x : AdelicUnitaryNN E n) (g : H) : iF m x g 1 = 1 := by simp [iF]
theorem iF_inv (x : AdelicUnitaryNN E n) (g u : H) : iF m x g u⁻¹ = (iF m x g u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← iF_mul, inv_mul_cancel, iF_one])
include hmj in
theorem iF_val (x : AdelicUnitaryNN E n) (g u : H) :
    (iF m x g u).1 = x.1⁻¹ * (mH ((j g)⁻¹ * j u * j g)).1 * x.1 := by
  simp only [iF, Subgroup.coe_mul, Subgroup.coe_inv, hmj, map_mul, map_inv]
include hmj in
theorem pF_iF_eq_one (x : AdelicUnitaryNN E n) (g u : H) (h : pF (j u) = 1) : pF (iF m x g u).1 = 1 := by
  rw [iF_val m hmj, map_mul, map_mul, pF_mH_eq_one (by rw [map_mul, map_mul, h, mul_one, map_inv, inv_mul_cancel]),
    mul_one, map_inv, inv_mul_cancel]
include hmj in
theorem pI_iF_eq_one (x : AdelicUnitaryNN E n) (g u : H) (h : pI (j u) = 1) : pI (iF m x g u).1 = 1 := by
  rw [iF_val m hmj, map_mul, map_mul, pI_mH_eq_one (by rw [map_mul, map_mul, h, mul_one, map_inv, inv_mul_cancel]),
    mul_one, map_inv, inv_mul_cancel]
include hmj in
theorem dU_iF_bound (x : AdelicUnitaryNN E n) (g u : H) : UnitaryCuspidalDecay.dU (iF m x g u)⁻¹ ≤ (Fintype.card (EvenUnitaryIndex n) : ℝ) *
    ((Fintype.card (EvenUnitaryIndex n) : ℝ) * (‖matL x.1⁻¹‖ * max (d1 ((j g)⁻¹ * (j u)⁻¹ * j g))
      (d1 ((j g)⁻¹ * j u * j g))) * ‖matL x.1‖) := by
  rw [← iF_inv]
  show d1 (iF m x g u⁻¹).1 ≤ _
  rw [iF_val m hmj, map_inv]
  refine (d1_conj_le _ _).trans ?_
  have := d1_mH_le_max ((j g)⁻¹ * (j u)⁻¹ * j g)
  rw [show ((j g)⁻¹ * (j u)⁻¹ * j g)⁻¹ = (j g)⁻¹ * j u * j g by group] at this
  gcongr
theorem mul_iF_eq (x : AdelicUnitaryNN E n) (g u : H) : m g * x * iF m x g u = m (u * g) * x := by
  have e : u * g = g * (g⁻¹ * u * g) := by group
  rw [e, map_mul]
  simp only [iF]; group
theorem Fx_mul_eq_cv (h Φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (g u : H) :
    ConvolutionOnLeviTranslate μ m h Φ x (u * g) = cv μ h Φ (m g * x * iF m x g u) := by rw [ConvolutionOnLeviTranslate, mul_iF_eq]
theorem Fx_mul_mul_eq_of_invariant (h Φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (g u w : H) (hw : ∀ z, h ((iF m x g w)⁻¹ * z) = h z) :
    ConvolutionOnLeviTranslate μ m h Φ x (u * w * g) = ConvolutionOnLeviTranslate μ m h Φ x (u * g) := by
  rw [Fx_mul_eq_cv μ m h Φ x g (u * w), Fx_mul_eq_cv μ m h Φ x g u, iF_mul, ← mul_assoc, convolution_mul_right]
  simp only [hw]
  rfl
theorem GD_Fx_eq_GD_iF {N : Subgroup H} (h Φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (g : H) (L : List N) :
    IteratedDifference₅ (L.map fun Y u => u * Y) (fun u : N => ConvolutionOnLeviTranslate μ m h Φ x (u.1 * g)) 1 =
      IteratedDifference₅ ((L.map fun Y : N => iF m x g Y.1).map fun y u => u * y) (fun y => cv μ h Φ (m g * x * y)) 1 := by
  refine iteratedDifference_eq_of_forall2 (fun _ (u : N) y => y = iF m x g u.1) L.length
    (fun _ _ _ h => h) (fun _ u y _ hy => by rw [hy]; exact Fx_mul_eq_cv μ m h Φ x g u.1) ?_ 0 1 1 (by simp) (iF_one m x g).symm
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro Y hY k u y rfl
  exact (iF_mul m x g u.1 Y.1).symm
set_option maxHeartbeats 1000000 in
include hmj in
theorem key_root (hm : Continuous m) {χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ} {Γ : Subgroup H} [Countable Γ] (X : IsNormOneEmbedding (adK χ) j Γ)
    {ω Ω : Set (GL (Fin n) (AdeleRingProduct E))} (hω : IsCompact ω) (hΩ : IsCompact Ω) (hU : ∀ u ∈ ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u)
    {h : AdelicUnitaryNN E n → ℂ} (hk : HasDifferenceKernelEstimate μ h) {Φ : AdelicUnitaryNN E n → ℂ} (hΦ : Continuous Φ) (x : AdelicUnitaryNN E n)
    (hinv : ∀ γ ∈ Γ, ∀ a, ConvolutionOnLeviTranslate μ m h Φ x (γ * a) = ConvolutionOnLeviTranslate μ m h Φ x a) :
    ∃ K2 : Set (AdelicUnitaryNN E n), IsCompact K2 ∧ ∃ B0, 0 ≤ B0 ∧
      (∀ g (A : ℝ), 0 ≤ A → ∫⁻ z in K2, ‖Φ (m g * x * z)‖ₑ ∂μ ≤ ENNReal.ofReal A → ‖ConvolutionOnLeviTranslate μ m h Φ x g‖ ≤ B0 * A) ∧
      ∀ c0 : Fin n, (∀ ν Q, IsQ (Γ) (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0) ν Q →
        ∀ a, ∫ u in Q, ConvolutionOnLeviTranslate μ m h Φ x (u.1 * a) ∂ν = 0) → ∀ J : ℕ, ∃ B c3 : ℝ, 0 ≤ B ∧ 0 ≤ c3 ∧
      ∀ g, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ (τ : Fin n → ℝ) (s A : ℝ), j g = υ * aT τ * k → 0 ≤ s → 0 ≤ A →
        (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
        ∫⁻ z in K2, ‖Φ (m g * x * z)‖ₑ ∂μ ≤ ENNReal.ofReal A →
        ‖ConvolutionOnLeviTranslate μ m h Φ x g‖ ≤ B * (c3 * Real.exp (-s)) ^ (J + 1) * A := by
  obtain ⟨hc, hs, ⟨V, hV, hVi⟩, K2, hK2, HD0⟩ := hk
  obtain ⟨B', ε', B0', e0', H0⟩ := HD0 0
  have b0 : ∀ g (A : ℝ), 0 ≤ A → ∫⁻ z in K2, ‖Φ (m g * x * z)‖ₑ ∂μ ≤ ENNReal.ofReal A →
      ‖ConvolutionOnLeviTranslate μ m h Φ x g‖ ≤ B' * A := fun g A A0 hA => by
    simpa [IteratedDifference₅, ConvolutionOnLeviTranslate] using H0 Φ hΦ (m g * x) A A0 hA 0 [] le_rfl e0'.le rfl (by simp)
  refine ⟨K2, hK2, B', B0', b0, fun c0 h0 J => ?_⟩
  obtain ⟨B, ε0, B00, e0, H1⟩ := HD0 (J + 1)
  have : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup X.isClosed_comap_radical
  obtain ⟨ν, Q, q⟩ := X.isQ (c := c0)
  obtain ⟨K, hK, hQK⟩ := q.2.2.2
  let Ψ : GL (Fin n) (AdeleRingProduct E) → GL (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun z => pF (x.1⁻¹ * (mH z).1 * x.1)
  have Ψc : Continuous Ψ := (glMap_cont continuous_snd).comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_siegelLevi₃)).mul continuous_const)
  have Ψ1 : Ψ 1 = 1 := by simp [Ψ]
  have W1 : Ψ ⁻¹' V ∈ 𝓝 (1 : GL (Fin n) (AdeleRingProduct E)) := Ψc.continuousAt.preimage_mem_nhds (by rw [Ψ1]; exact hV)
  obtain ⟨T, hT, hTN, hred⟩ := LocalHarmonicAnalysis.FlathNumberField.reduce (adK χ) c0 (hK.image (X.emb.continuous.comp continuous_subtype_val))
    (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (LocalHarmonicAnalysis.CuspFormDecay.conj_unif' hω (LocalHarmonicAnalysis.CuspFormDecay.conj_unif' hΩ W1))
  obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
    (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
  obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn LocalHarmonicAnalysis.FlathNumberField.continuous_archimedeanMatrix₂.continuousOn
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = n * (n * (|R1| * |R0|) * |R1|) := ⟨_, rfl⟩
  obtain ⟨cx, hcx⟩ : ∃ cx : ℝ, cx = (Fintype.card (EvenUnitaryIndex n) : ℝ) * ((Fintype.card (EvenUnitaryIndex n) : ℝ) * ‖matL x.1⁻¹‖ * ‖matL x.1‖) :=
    ⟨_, rfl⟩
  have c30 : 0 ≤ c3 := by rw [hc3]; positivity
  have cx0 : 0 ≤ cx := by rw [hcx]; positivity
  refine ⟨B + B' / ε0 ^ (J + 1), cx * c3, by positivity, by positivity,
    fun g υ hυ k hk τ s A e s0 A0 hgap hA => ?_⟩
  have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 * Real.exp (-s) := fun Z h1 h2 => by
    have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hgap x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
      (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
    have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
    have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
    have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
    rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [e]; group]
    calc _ ≤ _ := d1_conj k _
      _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by simp only [Fintype.card_fin]; gcongr
      _ = _ := by rw [hc3]; ring
  let ι : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0 → AdelicUnitaryNN E n := fun u => iF m x g u.1
  have ιmul : ∀ u v, ι (u * v) = ι u * ι v := fun u v => iF_mul m x g u.1 v.1
  have ιval : ∀ u, (ι u).1 = x.1⁻¹ * (mH ((j g)⁻¹ * j u.1 * j g)).1 * x.1 := fun u => iF_val m hmj x g u.1
  have ιinv : ∀ u, ι u⁻¹ = (ι u)⁻¹ := fun u => iF_inv m x g u.1
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = cx * c3 * Real.exp (-s) := ⟨_, rfl⟩
  have hY' : ∀ Y : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0, j Y.1 ∈ T → ι Y ∈ UnitaryCuspidalDecay.ArchimedeanSubgroup (EvenFormMatrix n (AdeleRingProduct E)) ∧ UnitaryCuspidalDecay.dU (ι Y)⁻¹ ≤ ε := by
    intro Y hY
    have r1 := (hTN _ hY).1
    refine ⟨MonoidHom.mem_ker.2 (pF_iF_eq_one m hmj x g Y.1 (hTN _ hY).2), ?_⟩
    refine (dU_iF_bound m hmj x g Y.1).trans ?_
    rw [hε]
    have m1 : max (d1 ((j g)⁻¹ * (j Y.1)⁻¹ * j g)) (d1 ((j g)⁻¹ * j Y.1 * j g)) ≤
        c3 * Real.exp (-s) := max_le (k1 _ (.inr (Set.inv_mem_inv.2 hY)) (mem_unipotentRadicalGL.1 (inv_mem (mem_unipotentRadicalGL.2 r1))))
      (k1 _ (.inl hY) r1)
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left m1 (norm_nonneg (matL x.1⁻¹))) (Nat.cast_nonneg (Fintype.card (EvenUnitaryIndex n))))
      (norm_nonneg (matL x.1))) (Nat.cast_nonneg (α := ℝ) (Fintype.card (EvenUnitaryIndex n)))
    refine m2.trans (le_of_eq ?_)
    rw [hcx]; ring
  have Fc : Continuous (ConvolutionOnLeviTranslate μ m h Φ x) :=
    (continuous_convolution_compactSupport (μ := μ) hc hs hΦ).comp (hm.mul continuous_const)
  have ε0' : 0 ≤ ε := by rw [hε]; positivity
  have bnd : ‖ConvolutionOnLeviTranslate μ m h Φ x g‖ ≤ (B + B' / ε0 ^ (J + 1)) * ε ^ (J + 1) * A := by
    by_cases hle : ε ≤ ε0
    swap
    · have p : 1 ≤ (ε / ε0) ^ (J + 1) := one_le_pow₀ ((one_le_div e0).2 (not_le.1 hle).le)
      refine (b0 g A A0 hA).trans ?_
      calc B' * A ≤ B' * A * (ε / ε0) ^ (J + 1) := le_mul_of_one_le_right (by positivity) p
        _ = B' / ε0 ^ (J + 1) * ε ^ (J + 1) * A := by rw [div_pow]; field_simp
        _ ≤ _ := by gcongr; linarith
    have hSd : ∀ u ∈ Q, ∃ γ : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0, γ.1 ∈ Γ ∧
        ∃ Y ∈ {Y : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0 | j Y.1 ∈ T},
        ∃ w ∈ {w : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0 | (∀ Y ∈ {Y : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0 | j Y.1 ∈ T}, w * Y = Y * w) ∧
          ∀ z, h ((iF m x g w.1)⁻¹ * z) = h z}, u = γ * Y * w := by
      intro u hu
      obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hQK hu, rfl⟩
      have hw : j (X.mkN w h4).1 = w := X.embedding_mk_radical _ _
      refine ⟨X.mkN _ h1, (X.gam _).2 ⟨η, (X.embedding_mk_radical _ _).symm⟩, X.mkN Y (hTN Y h2).1, ?_, X.mkN w h4,
        ⟨fun Y' hY' => Subtype.ext (X.emb.injective ?_), fun z => ?_⟩, Subtype.ext (X.emb.injective ?_)⟩
      · show j (X.mkN Y _).1 ∈ T
        rw [X.embedding_mk_radical]; exact h2
      · show j ((X.mkN w h4).1 * Y'.1) = j (Y'.1 * (X.mkN w h4).1)
        rw [map_mul, map_mul, hw]; exact fin_comm (hTN _ hY').2 h5
      · refine hVi _ (pI_iF_eq_one m hmj x g _ (by rw [hw]; exact h5)) ?_ z
        rw [iF_val m hmj, hw]
        have p1 : pI (υ⁻¹ * w * υ) = 1 := by rw [map_mul, map_mul, h5, mul_one, map_inv, inv_mul_cancel]
        have e2 : (j g)⁻¹ * w * j g = k⁻¹ * (υ⁻¹ * w * υ) * k := by
          rw [e, show (υ * aT τ * k)⁻¹ * w * (υ * aT τ * k) = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by group,
            fin_comm (aT_F τ) p1, inv_mul_cancel_left]
        rw [e2]
        exact h3 υ hυ k hk
      · show j u.1 = j ((X.mkN _ h1).1 * (X.mkN Y (hTN Y h2).1).1 * (X.mkN w h4).1)
        rw [map_mul, map_mul, X.embedding_mk_radical, X.embedding_mk_radical, hw]; exact h6
    have hz := mz q (S := {Y : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0 | j Y.1 ∈ T})
      (W := {w : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0 | (∀ Y ∈ {Y : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0 | j Y.1 ∈ T}, w * Y = Y * w) ∧
        ∀ z, h ((iF m x g w.1)⁻¹ * z) = h z}) (f := fun u => ConvolutionOnLeviTranslate μ m h Φ x (u.1 * g)) (j := J)
      (B := B * ε ^ (J + 1) * A) hSd (fun Y hY w hw => by rwa [mul_assoc, hw.1 Y hY, inv_mul_cancel_left])
      (Fc.comp (continuous_subtype_val.mul continuous_const))
      (fun γ hγ u => by
        show ConvolutionOnLeviTranslate μ m h Φ x (γ.1 * u.1 * g) = ConvolutionOnLeviTranslate μ m h Φ x (u.1 * g)
        rw [mul_assoc]; exact hinv _ hγ _)
      (fun w hw u => Fx_mul_mul_eq_of_invariant μ m h Φ x g u.1 w.1 hw.2) fun L h1 h2 => ?_
    · have e1 : ∫ u in Q, ConvolutionOnLeviTranslate μ m h Φ x (u.1 * g) ∂ν = 0 := h0 ν Q q g
      have e2 : ConvolutionOnLeviTranslate μ m h Φ x ((1 : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0).1 * g) = ConvolutionOnLeviTranslate μ m h Φ x g := by rw [OneMemClass.coe_one, one_mul]
      simp only [e1, sub_zero, e2] at hz
      have pB : 0 ≤ B' / ε0 ^ (J + 1) := by positivity
      exact hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) A0)
    · rw [GD_Fx_eq_GD_iF μ m h Φ x g L]
      refine H1 Φ hΦ (m g * x) A A0 hA ε _ ε0' hle (by simp [h1]) fun y hy => ?_
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hy
      exact hY' Y (h2 Y hY)
  rw [hε] at bnd
  exact bnd.trans_eq (by ring)
end abs
end UnitaryWhittaker.Lw
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Lw
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K UnitaryWhittaker.SiegelLeviData
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ matL pF pI d1 aT adK KD IsNormOneEmbedding AD)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure]
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL (Fin n) (AdeleRingProduct E)}
  (m : H →* AdelicUnitaryNN E n) (hmj : ∀ a, (m a).1 = (mH (j a)).1)
include hmj in
theorem ht_le_mul_exp_of_siegelSet {ω Ω : Set (GL (Fin n) (AdeleRingProduct E))} (hω : IsCompact ω) (hΩ : IsCompact Ω) : ∃ C, 0 ≤ C ∧
    ∀ g, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ (τ : Fin n → ℝ) (h : ℝ), 0 ≤ h → (∀ i, |τ i| ≤ h) →
      j g = υ * aT τ * k → ht (m g).1 ≤ C * Real.exp h := by
  have c : Continuous fun M : GL (Fin n) (AdeleRingProduct E) => ht (mH M).1 := AdelicUnitaryHeight.ht_cont.comp (continuous_subtype_val.comp continuous_siegelLevi₃)
  obtain ⟨M1, h1⟩ := hω.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨M2, h2⟩ := hΩ.exists_bound_of_continuousOn c.continuousOn
  refine ⟨|M1| * (1 + Fintype.card (EvenUnitaryIndex n) ^ 2) * |M2|, by positivity, fun g υ hυ k hk τ h h0 hh e => ?_⟩
  set a : GL (Fin n) (AdeleRingProduct E) := aT τ with ha
  have e1 : (m g).1 = (mH υ).1 * (mH a).1 * (mH k).1 := by rw [hmj, e, map_mul, map_mul]; rfl
  have b1 : ht (mH υ).1 ≤ |M1| := (le_abs_self _).trans ((h1 υ hυ).trans (le_abs_self _))
  have b2 : ht (mH k).1 ≤ |M2| := (le_abs_self _).trans ((h2 k hk).trans (le_abs_self _))
  have b3 : ht (mH a).1 ≤ (1 + Fintype.card (EvenUnitaryIndex n) ^ 2) * Real.exp h := ht_mH_aT_le (E := E) τ h0 hh
  have p1 := AdelicUnitaryHeight.one_le_ht (mH υ).1
  have p2 := AdelicUnitaryHeight.one_le_ht (mH a).1
  have p3 := AdelicUnitaryHeight.one_le_ht (mH k).1
  have q1 := AdelicUnitaryHeight.ht_mul (mH υ).1 (mH a).1
  have q2 := AdelicUnitaryHeight.ht_mul ((mH υ).1 * (mH a).1) (mH k).1
  have q3 : ht (mH υ).1 * ht (mH a).1 ≤ |M1| * ((1 + Fintype.card (EvenUnitaryIndex n) ^ 2) * Real.exp h) :=
    mul_le_mul b1 b3 (by linarith) (by linarith)
  have q4 := mul_le_mul (q1.trans q3) b2 (by linarith) (by positivity)
  rw [e1]
  exact q2.trans (q4.trans_eq (by ring))
theorem one_le_iNf {Γ : Subgroup H} (a : H) : 1 ≤ ⨅ γ : Γ, ht (m (γ.1 * a)).1 := le_ciInf fun γ => AdelicUnitaryHeight.one_le_ht _
set_option maxHeartbeats 1000000 in
include hmj in
theorem rapidAbs [NeZero n] (hm : Continuous m) {χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ} {Γ : Subgroup H} [Countable Γ] (X : IsNormOneEmbedding (adK χ) j Γ)
    (P : KD (adK χ) (Fin n)) {h : AdelicUnitaryNN E n → ℂ} (hk : HasDifferenceKernelEstimate μ h) {Φ : AdelicUnitaryNN E n → ℂ} (hΦ : Continuous Φ) (x : AdelicUnitaryNN E n)
    (hinv : ∀ γ ∈ Γ, ∀ a, ConvolutionOnLeviTranslate μ m h Φ x (γ * a) = ConvolutionOnLeviTranslate μ m h Φ x a)
    (hz : ∀ c0 : Fin n, (∃ b, c0 < b) → ∀ ν Q, IsQ Γ (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical j c0) ν Q →
      ∀ a, ∫ u in Q, ConvolutionOnLeviTranslate μ m h Φ x (u.1 * a) ∂ν = 0)
    (hloc : ∀ K2 : Set (AdelicUnitaryNN E n), IsCompact K2 → ∃ (A0 : ℝ) (p : ℕ), 0 ≤ A0 ∧
      ∀ g, ∫⁻ z in K2, ‖Φ (m g * x * z)‖ₑ ∂μ ≤ ENNReal.ofReal (A0 * ht (m g).1 ^ p)) (N : ℕ) :
    ∃ B, ∀ a, ‖ConvolutionOnLeviTranslate μ m h Φ x a‖ * (⨅ γ : Γ, ht (m (γ.1 * a)).1) ^ N ≤ B := by
  obtain ⟨ω, E', c, r, hω, hE, hU, h4⟩ := X.sieg P
  have hΩ := (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt
  set Ω := LocalHarmonicAnalysis.Red.dU '' E' * (P.K : Set (GL (Fin n) (AdeleRingProduct E)))
  obtain ⟨K2, hK2, B0, B00, b0, H⟩ := key_root μ m hmj hm X hω hΩ hU hk hΦ x hinv
  obtain ⟨A0, p, A00, hA⟩ := hloc K2 hK2
  obtain ⟨C0, C00, hC⟩ := ht_le_mul_exp_of_siegelSet m hmj hω hΩ
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = |r| + n * (2 * n * |c|) := ⟨_, rfl⟩
  have D0 : 0 ≤ D' := by rw [hD']; positivity
  have xx : ∀ g, 1 ≤ ht (m g).1 := fun g => AdelicUnitaryHeight.one_le_ht _
  have Apos : ∀ g, 0 ≤ A0 * ht (m g).1 ^ p := fun g => mul_nonneg A00 (pow_nonneg (by linarith [xx g]) _)
  have rp : ∀ g, A0 * ht (m g).1 ^ ((p : ℕ) : ℝ) = A0 * ht (m g).1 ^ p := fun g => by rw [Real.rpow_natCast]
  have key : ∀ c0 : Fin n, (∃ b, c0 < b) → ∃ B', ∀ g, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖ConvolutionOnLeviTranslate μ m h Φ x g‖ * ht (m g).1 ^ N ≤ B' := fun c0 hc0 => by
    obtain ⟨B, c3, B1, c30, Hk⟩ := H c0 (hz c0 hc0) (n * (p + N))
    refine ⟨_, fun g υ hυ k hk' τ s eg s0 hH hs => arith (t := 1) (a := Real.exp s) (c3 := c3) (c := n)
      (J := n * (p + N) + 1) (r := (p : ℝ)) (B1 := C0 * Real.exp D') one_pos (Real.one_le_exp s0) (xx g) ?_ B1 c30 A00
      (Nat.cast_nonneg _) (by push_cast; linarith) ?_⟩
    · refine (hC g υ hυ k hk' τ _ (by positivity) hH eg).trans_eq ?_
      rw [Real.exp_add, Real.exp_nat_mul]
      ring
    · rw [rp g]
      have := Hk g υ hυ k hk' τ s _ eg s0 (Apos g) hs (hA g)
      rwa [Real.exp_neg, ← div_eq_mul_inv] at this
  choose! B' hB' using key
  obtain ⟨B2, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B2 (B0 * 1 ^ 0 * A0 * (C0 * Real.exp D') ^ ((p : ℝ) + N) *
    (1 : ℝ) ^ (((0 : ℕ) : ℝ) * ((p : ℝ) + N) - ((0 : ℕ) : ℝ))), fun a => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk', ht', hr, e1⟩ := h4 a
  have kΩ : LocalHarmonicAnalysis.Red.dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk', rfl⟩
  have eF : ConvolutionOnLeviTranslate μ m h Φ x a = ConvolutionOnLeviTranslate μ m h Φ x (γ * a) := (hinv γ hγ a).symm
  have hN : (⨅ γ' : Γ, ht (m (γ'.1 * a)).1) ≤ ht (m (γ * a)).1 :=
    ciInf_le ⟨1, by rintro _ ⟨γ', rfl⟩; exact AdelicUnitaryHeight.one_le_ht _⟩ (⟨γ, hγ⟩ : Γ)
  have p1 := one_le_iNf m (Γ := Γ) a
  rw [eF]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hN N) (norm_nonneg _)).trans ?_
  rcases LocalHarmonicAnalysis.CuspFormDecay.comb (OrderIso.refl (Fin n)) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht' a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4'⟩
  · refine le_max_of_le_right (arith (t := 1) (a := 1) (c3 := 1) (c := 0) (J := 0) (r := (p : ℝ))
      (B1 := C0 * Real.exp D') one_pos le_rfl (xx _) ?_ B00 zero_le_one A00 (Nat.cast_nonneg _) (by simp) ?_)
    · rw [pow_zero, mul_one]
      exact hC _ υ hυ _ kΩ τ _ D0 (fun i => hD' ▸ h i) e1
    · simpa [rp] using b0 (γ * a) _ (Apos (γ * a)) (hA (γ * a))
  · exact le_max_of_le_left ((hB' c0 hc0 _ υ hυ _ kΩ τ s e1 s0 (fun i => hD' ▸ h3 i) h4').trans (h2 ⟨c0, rfl⟩))
end abs
end UnitaryWhittaker.Lw
end
end
