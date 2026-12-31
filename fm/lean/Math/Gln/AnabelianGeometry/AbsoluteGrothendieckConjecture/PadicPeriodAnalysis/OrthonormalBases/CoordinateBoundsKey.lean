import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.TraceDualBasisKey
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Polynomial

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [IsAlgClosed L] [CharZero L]

set_option maxHeartbeats 1600000 in
theorem boundedCoord_keyT (K' Ph0 : Subfield L) (hKP : K' ≤ Ph0) (hc : IsClosed (Ph0 : Set L))
    (hnt : ∃ x ∈ Ph0, 1 < ‖x‖) (H'I : IntermediateField Ph0 L) [FiniteDimensional Ph0 H'I]
    (hreg : ∀ x ∈ H'I, IsAlgebraic K' x → x ∈ K')
    (bH : Module.Basis (Fin (Module.finrank Ph0 H'I)) Ph0 H'I)
    {e : ℕ} {vp : L} (hint : IsIntegral K' vp)
    (hindK : ∀ a : Fin e → L, (∀ i, a i ∈ K') → ∑ i, a i * vp ^ (i : ℕ) = 0 → ∀ i, a i = 0)
    (hrel : ∃ a : Fin e → L, (∀ i, a i ∈ K') ∧ vp ^ e = ∑ i, a i * vp ^ (i : ℕ))
    (a : Fin e → Fin (Module.finrank Ph0 H'I) → L) (ha : ∀ j m, a j m ∈ Ph0)
    (m : Fin (Module.finrank Ph0 H'I)) :
    ‖∑ j, a j m * vp ^ (j : ℕ)‖ ≤
      ‖(((Algebra.traceForm Ph0 H'I).dualBasis (traceForm_nondegenerate Ph0 H'I) bH m : H'I) : L)‖ *
        ‖∑ j, (∑ m', a j m' * (bH m' : L)) * vp ^ (j : ℕ)‖ := by
  classical
  set bd := (Algebra.traceForm Ph0 H'I).dualBasis (traceForm_nondegenerate Ph0 H'I) bH with hbd
  set x : Fin (Module.finrank Ph0 H'I) → L := fun m => (bH m : L) with hx
  have hvpP : IsIntegral Ph0 vp := isIntegral_of_subfield_le hKP hint
  have hdeg := minpoly_deg_le hKP hrel
  set E := IntermediateField.adjoin Ph0 ({vp} : Set L) with hE
  have hvpE : vp ∈ E := IntermediateField.mem_adjoin_simple_self Ph0 vp
  have hPhE : ∀ z ∈ Ph0, z ∈ E := fun z hz => E.algebraMap_mem ⟨z, hz⟩
  have hKH : K' ≤ H'I.toSubfield := fun z hz => H'I.algebraMap_mem ⟨z, hKP hz⟩
  have hindH := indep_F hKH (fun z hz => hreg z hz) hint hindK
  have hxH : ∀ m, x m ∈ H'I := fun m => (bH m).2
  have hxint : ∀ z ∈ Set.range x, IsIntegral E z := by
    rintro _ ⟨m, rfl⟩
    have h1 : IsIntegral Ph0 (x m) := (IsIntegral.of_finite Ph0 (bH m)).map H'I.val
    exact h1.tower_top
  set M := IntermediateField.adjoin E (Set.range x) with hM
  haveI : FiniteDimensional E M := IntermediateField.finiteDimensional_adjoin hxint
  set V : Submodule E L := Submodule.span E (Set.range x) with hV
  have hxV : ∀ m, x m ∈ V := fun m => Submodule.subset_span ⟨m, rfl⟩
  have hH'V : ∀ h ∈ H'I, h ∈ V := by
    intro h hh
    have hs := bH.sum_repr ⟨h, hh⟩
    have hs' : h = ∑ m, ((bH.repr ⟨h, hh⟩ m : Ph0) : L) * x m := by
      have := congrArg (fun z : H'I => (z : L)) hs
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
      refine this.symm.trans (Finset.sum_congr rfl (fun m _ => ?_))
      rw [Algebra.smul_def]; rfl
    rw [hs']
    refine Submodule.sum_mem _ (fun m _ => ?_)
    have : ((bH.repr ⟨h, hh⟩ m : Ph0) : L) * x m =
        (⟨_, hPhE _ (bH.repr ⟨h, hh⟩ m).2⟩ : E) • x m := by rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (hxV m)
  have hVmul : ∀ v ∈ V, ∀ w ∈ V, v * w ∈ V := by
    intro v hv w hw
    induction hv using Submodule.span_induction with
    | mem v hv' =>
      obtain ⟨k, rfl⟩ := hv'
      induction hw using Submodule.span_induction with
      | mem w hw' =>
        obtain ⟨m, rfl⟩ := hw'
        exact hH'V _ (H'I.mul_mem (hxH k) (hxH m))
      | zero => simp
      | add w1 w2 _ _ h1 h2 => rw [mul_add]; exact V.add_mem h1 h2
      | smul c w _ h1 => rw [mul_smul_comm]; exact V.smul_mem c h1
    | zero => simp
    | add v1 v2 _ _ h1 h2 => rw [add_mul]; exact V.add_mem h1 h2
    | smul c v _ h1 => rw [smul_mul_assoc]; exact V.smul_mem c h1
  have hMV : ∀ z ∈ M, z ∈ V := by
    intro z hz
    have halgx : ∀ y ∈ Set.range x, IsAlgebraic E y := fun y hy => (hxint y hy).isAlgebraic
    have hz' : z ∈ Algebra.adjoin E (Set.range x) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halgx]; exact hz
    clear hz
    induction hz' using Algebra.adjoin_induction with
    | mem y hy => exact Submodule.subset_span hy
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact V.smul_mem r (hH'V 1 H'I.one_mem)
    | add y1 y2 _ _ h1 h2 => exact V.add_mem h1 h2
    | mul y1 y2 _ _ h1 h2 => exact hVmul _ h1 _ h2
  have hVM : ∀ v ∈ V, v ∈ M := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv' => exact IntermediateField.subset_adjoin _ _ hv'
    | zero => exact M.zero_mem
    | add v1 v2 _ _ h1 h2 => exact M.add_mem h1 h2
    | smul c v _ h1 => rw [Algebra.smul_def]; exact M.mul_mem (M.algebraMap_mem c) h1
  have hHM : ∀ h ∈ H'I, h ∈ M := fun h hh => hVM h (hH'V h hh)
  have hTruncatedThetaExponent := exists_eq_sum_mul_pow_of_mem_adjoin Ph0 hvpP hdeg
  set bM : Fin (Module.finrank Ph0 H'I) → M := fun m => ⟨x m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩ with hbM
  have hli : LinearIndependent E bM := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgL : ∑ m, (g m : L) * x m = 0 := by
      have := congrArg (fun z : M => (z : L)) hg
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul,
        IntermediateField.coe_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Algebra.smul_def]; rfl
    choose b hb hbe using fun m => hTruncatedThetaExponent (g m : L) (g m).2
    have hsum : ∑ j : Fin e, (∑ m, b m j * x m) * vp ^ (j : ℕ) = 0 := by
      rw [← hgL]
      simp_rw [hbe, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun j _ => by ring))
    have hHj : ∀ j, ∑ m, b m j * x m = 0 := hindH _ (fun j => H'I.sum_mem (fun m _ =>
      H'I.mul_mem (H'I.algebraMap_mem ⟨b m j, hb m j⟩) (hxH m))) hsum
    have hb0 : ∀ m j, b m j = 0 := by
      intro m j
      have hlin := bH.linearIndependent
      rw [Fintype.linearIndependent_iff] at hlin
      have := hlin (fun m => ⟨b m j, hb m j⟩) (by
        apply Subtype.ext
        simp only [IntermediateField.coe_sum, IntermediateField.coe_smul,
          IntermediateField.coe_zero]
        rw [← hHj j]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Algebra.smul_def]; rfl) m
      exact congrArg Subtype.val this
    apply Subtype.ext
    rw [hbe i]
    simp [hb0]
  have hsp : ⊤ ≤ Submodule.span E (Set.range bM) := by
    rintro z -
    obtain ⟨c, hcz⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp (hMV z z.2)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
    rw [← hcz]
  set bMb := Module.Basis.mk hli hsp with hbMb
  have hbMb_apply : ∀ k, bMb k = bM k := fun k => Module.Basis.mk_apply _ _ _
  have hTr : ∀ h (hh : h ∈ H'I), algebraMap E L (Algebra.trace E M ⟨h, hHM h hh⟩) =
      algebraMap Ph0 L (Algebra.trace Ph0 H'I ⟨h, hh⟩) := by
    intro h hh
    rw [Algebra.trace_eq_matrix_trace bMb, Algebra.trace_eq_matrix_trace bH, Matrix.trace,
      Matrix.trace, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
    set r := bH.repr (⟨h, hh⟩ * bH m) with hr
    have e1 : (⟨h, hHM h hh⟩ : M) * bMb m = ∑ k, (algebraMap Ph0 E (r k)) • bMb k := by
      apply Subtype.ext
      have hs := bH.sum_repr (⟨h, hh⟩ * bH m)
      have := congrArg (fun z : H'I => (z : L)) hs
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul,
        IntermediateField.coe_mul] at this ⊢
      simp only [hbMb_apply, hbM]
      rw [← this]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    rw [e1, Module.Basis.repr_sum_self, ← IsScalarTower.algebraMap_apply]
  set F : Fin (Module.finrank Ph0 H'I) → L := fun m' => ∑ j, a j m' * vp ^ (j : ℕ) with hF
  have hFE : ∀ m', F m' ∈ E := fun m' =>
    E.sum_mem (fun j _ => E.mul_mem (hPhE _ (ha j m')) (pow_mem hvpE _))
  set zf : M := ∑ m', (⟨F m', hFE m'⟩ : E) • bM m' with hzf
  have hzfL : (zf : L) = ∑ j, (∑ m', a j m' * x m') * vp ^ (j : ℕ) := by
    simp only [hzf, IntermediateField.coe_sum, IntermediateField.coe_smul, hbM, hF]
    simp_rw [Algebra.smul_def]
    change ∑ m', (∑ j, a j m' * vp ^ (j : ℕ)) * x m' = _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun m' _ => by ring))
  set xs : M := ⟨(bd m : L), hHM _ (bd m).2⟩ with hxs
  have hdual : ∀ m', algebraMap E L (Algebra.trace E M (bM m' * xs)) = if m' = m then 1 else 0 := by
    intro m'
    have h1 := hTr (x m' * (bd m : L)) (H'I.mul_mem (hxH m') (bd m).2)
    have e2 : bM m' * xs = ⟨x m' * (bd m : L), hHM _ (H'I.mul_mem (hxH m') (bd m).2)⟩ := rfl
    rw [e2, h1]
    have e3 : (⟨x m' * (bd m : L), H'I.mul_mem (hxH m') (bd m).2⟩ : H'I) = bH m' * bd m := rfl
    rw [e3, ← Algebra.traceForm_apply, hbd,
      LinearMap.BilinForm.apply_dualBasis_right _ (Algebra.traceForm_isSymm Ph0)]
    split_ifs <;> simp
  have htr : algebraMap E L (Algebra.trace E M (zf * xs)) = F m := by
    rw [hzf, Finset.sum_mul, map_sum, map_sum]
    simp_rw [smul_mul_assoc, map_smul, smul_eq_mul, map_mul, hdual]
    simp
  have halg : ∀ z : L, z ∈ M → IsAlgebraic Ph0 z := by
    intro z hz
    haveI : FiniteDimensional Ph0 E := IntermediateField.adjoin.finiteDimensional hvpP
    haveI : Algebra.IsIntegral Ph0 E := Algebra.IsIntegral.of_finite Ph0 E
    have h1 : IsIntegral E z := (IsIntegral.of_finite E (⟨z, hz⟩ : M)).map M.val
    exact (isIntegral_trans (R := Ph0) (A := E) z h1).isAlgebraic
  have hb := norm_algebraMap_trace_le Ph0 hc hnt E M halg (zf * xs)
  rw [htr] at hb
  calc ‖F m‖ ≤ ‖((zf * xs : M) : L)‖ := hb
    _ = ‖(bd m : L)‖ * ‖∑ j, (∑ m', a j m' * (bH m' : L)) * vp ^ (j : ℕ)‖ := by
      rw [IntermediateField.coe_mul, norm_mul, mul_comm, hzfL]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem norm_coord_mul_le_uniform_key (K' Ph0 : Subfield L) (hKP : K' ≤ Ph0) (hc : IsClosed (Ph0 : Set L))
    (hnt : ∃ x ∈ Ph0, 1 < ‖x‖) (H'I : IntermediateField Ph0 L) [FiniteDimensional Ph0 H'I]
    (hreg : ∀ x ∈ H'I, IsAlgebraic K' x → x ∈ K') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : ℕ) (vp : L), IsIntegral K' vp →
      (∀ a : Fin e → L, (∀ i, a i ∈ K') → ∑ i, a i * vp ^ (i : ℕ) = 0 → ∀ i, a i = 0) →
      (∃ a : Fin e → L, (∀ i, a i ∈ K') ∧ vp ^ e = ∑ i, a i * vp ^ (i : ℕ)) →
      normsDistinctModValueGroup Ph0 (fun i : Fin e => vp ^ (i : ℕ)) →
      ∀ Hf : Fin e → L, (∀ i, Hf i ∈ H'I) →
        ∀ i, ‖Hf i‖ * ‖vp ^ (i : ℕ)‖ ≤ B * ‖∑ j, Hf j * vp ^ (j : ℕ)‖ := by
  classical
  set bH := Module.finBasis Ph0 H'I with hbH
  set bd := (Algebra.traceForm Ph0 H'I).dualBasis (traceForm_nondegenerate Ph0 H'I) bH with hbd
  refine ⟨∑ m, ‖(bH m : L)‖ * ‖(bd m : L)‖,
    Finset.sum_nonneg (fun m _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro e vp hint hindK hrel hdist Hf hHf i
  set a : Fin e → Fin (Module.finrank Ph0 H'I) → L := fun j m => (bH.repr ⟨Hf j, hHf j⟩ m : L)
    with hadef
  have ha : ∀ j m, a j m ∈ Ph0 := fun j m => (bH.repr ⟨Hf j, hHf j⟩ m).2
  have hexp : ∀ j, Hf j = ∑ m, a j m * (bH m : L) := by
    intro j
    have hs := bH.sum_repr ⟨Hf j, hHf j⟩
    have := congrArg (fun z : H'I => (z : L)) hs
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    refine this.symm.trans (Finset.sum_congr rfl (fun m _ => ?_))
    rw [Algebra.smul_def]; rfl
  have hf : ∑ j, Hf j * vp ^ (j : ℕ) = ∑ j, (∑ m', a j m' * (bH m' : L)) * vp ^ (j : ℕ) :=
    Finset.sum_congr rfl (fun j _ => by rw [← hexp j])
  have hT := boundedCoord_keyT K' Ph0 hKP hc hnt H'I hreg bH hint hindK hrel a ha
  have hD : ∀ m, ‖a i m * vp ^ (i : ℕ)‖ ≤ ‖∑ j, a j m * vp ^ (j : ℕ)‖ := by
    intro m
    rw [normSumEqMaxOfDistinct_thm Ph0 e _ hdist (fun j => a j m) (fun j => ha j m)]
    exact le_ciSup (f := fun j : Fin e => ‖a j m * vp ^ (j : ℕ)‖) (Set.finite_range _).bddAbove i
  calc ‖Hf i‖ * ‖vp ^ (i : ℕ)‖ ≤ (∑ m, ‖a i m * (bH m : L)‖) * ‖vp ^ (i : ℕ)‖ := by
        rw [hexp i]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    _ = ∑ m, ‖(bH m : L)‖ * ‖a i m * vp ^ (i : ℕ)‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [norm_mul, norm_mul]; ring
    _ ≤ ∑ m, ‖(bH m : L)‖ * (‖(bd m : L)‖ * ‖∑ j, Hf j * vp ^ (j : ℕ)‖) := by
        refine Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [hf]
        exact (hD m).trans (hT m)
    _ = (∑ m, ‖(bH m : L)‖ * ‖(bd m : L)‖) * ‖∑ j, Hf j * vp ^ (j : ℕ)‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
