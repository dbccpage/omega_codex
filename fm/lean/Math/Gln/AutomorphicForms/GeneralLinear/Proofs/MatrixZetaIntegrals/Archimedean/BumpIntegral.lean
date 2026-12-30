import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Archimedean.EntireNonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBumpIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem vec_idx {R : Type} (x : Matrix (Fin n) (Fin n) R) (i j : Fin n) : MatrixZetaIntegrals.vec x (finProdFinEquiv (i, j)) = x i j := by
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  have h1 : (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst h
  have h2 : (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd h
  simp only [MatrixZetaIntegrals.vec, h1, h2]

theorem op_le (A : Matrix (Fin n) (Fin n) (EE k)) (e : ℝ) (he : 0 ≤ e) (h : ∀ i j, ‖A i j‖ ≤ e) : ‖A‖ ≤ n * e := by
  lift e to NNReal using he
  rw [Matrix.linfty_opNorm_def]
  have h1 : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (n : NNReal) * e := Finset.sup_le fun i _ => by
    calc ∑ j, ‖A i j‖₊ ≤ ∑ _j : Fin n, e := Finset.sum_le_sum fun j _ => h i j
      _ = (n : NNReal) * e := by simp
  exact_mod_cast h1

theorem near_of (y : GL (Fin n) (EE k)) (e : ℝ) (he : 0 ≤ e) (h : ‖MatrixZetaIntegrals.vec y.val - MatrixZetaIntegrals.vec 1‖ ≤ e) : ‖y.val - 1‖ ≤ n * e := by
  refine op_le _ e he fun i j => ?_
  have h1 := (norm_le_pi_norm (MatrixZetaIntegrals.vec y.val - MatrixZetaIntegrals.vec (1 : Matrix (Fin n) (Fin n) (EE k))) (finProdFinEquiv (i, j))).trans h
  rwa [Pi.sub_apply, vec_idx, vec_idx] at h1

theorem isOpen_integrationDomain_empty (hom : GeneralLinearForms.ReductionTheory.ReductionTheoryDef3) : IsOpen (IntegralAwayFrom ∅ : Set (G k n)) := by
  have om := hom k n
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hc : Continuous fun z : G k n => y⁻¹ * z := continuous_const.mul continuous_id
  have h1 : (fun z : G k n => y⁻¹ * z) ⁻¹' BoundedEntriesSet₂ 2 ∈ 𝓝 y := hc.continuousAt.preimage_mem_nhds (by simpa using om.nhd)
  filter_upwards [h1] with z hz v hv
  have h2 := om.ko 2 _ hz v
  have e : gv v z = gv v y * gv v (y⁻¹ * z) := by rw [← map_mul, mul_inv_cancel_left]
  rw [e]
  exact mul_mem (hy v hv) h2

theorem main : GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.St_cmp → GeneralLinearForms.ReductionTheory.ReductionTheoryDef3 → St_A := by
  intro _ hcmp hom k _ _ _ n f R hf h1
  have cmp := hcmp k n
  have om := hom k n
  have hl1 : lnd (1 : G k n) = 0 := by have := om.lnd.2.1 1 1; rw [one_mul] at this; linarith
  set δ : ℝ := 1 / (8 * (|R| + 1)) with hδ
  have hR : 0 < |R| + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hU : {g : G k n | ‖f g / f 1 - 1‖ < 1 / 8} ∩ {g | |lnd g| < δ} ∩ BoundedEntriesSet₂ 2 ∈ 𝓝 1 := by
    refine inter_mem (inter_mem ?_ ?_) om.nhd
    · have hc : Continuous fun g : G k n => ‖f g / f 1 - 1‖ := ((hf.1.div_const _).sub continuous_const).norm
      exact hc.continuousAt.eventually_lt_const (by simp [div_self h1])
    · have hc : Continuous fun g : G k n => |lnd g| := om.lnd.1.abs
      exact hc.continuousAt.eventually_lt_const (by simpa [hl1] using hδ0)
  obtain ⟨ε0, M, hε0, hM, hN⟩ := cmp.nhd' _ hU
  set ε : ℝ := ε0 / (n + 1) with hε
  have hεp : 0 < ε := by positivity
  have hnε : n * ε ≤ ε0 := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  let φ : ContDiffBump (MatrixZetaIntegrals.vec (1 : Matrix (Fin n) (Fin n) (EE k))) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hB : Bump ε (φ : (Fin (n * n) → EE k) → ℝ) := by
    refine ⟨φ.contDiff, φ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), fun x => ⟨φ.nonneg, fun hx => ?_⟩⟩
    have h2 : x ∈ Function.support φ := hx
    rw [φ.support_eq, mem_ball, dist_eq_norm] at h2
    exact h2.le
  refine ⟨ε, φ, hB, ?_⟩
  have hjc : Continuous fun y : G k n => jE (glInfiniteComponent y) := cmp.cont.2.1.comp cmp.cont.1
  have hFc : Continuous fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) := by
    refine φ.continuous.comp (continuous_pi fun i => ?_)
    exact (Units.continuous_val.comp cmp.cont.1).matrix_elem _ _
  have hin : ∀ y : G k n, φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) ≠ 0 → jE (glInfiniteComponent y) ∈
      {g : G k n | ‖f g / f 1 - 1‖ < 1 / 8} ∩ {g | |lnd g| < δ} ∩ BoundedEntriesSet₂ 2 := by
    intro y hy
    refine hN _ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    · rw [(cmp.jE _).1]
      exact (near_of _ ε hεp.le ((hB.2.2 _).2 hy)).trans hnε
    · rw [(cmp.jE _).2 v]
      exact ⟨one_mem _, fun a b => by simp⟩
  obtain ⟨C, hC⟩ := hf.2
  have hKo := isOpen_integrationDomain_empty (k := k) (n := n) hom
  have hOm : ∀ y ∈ (IntegralAwayFrom ∅ : Set (G k n)), φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) ≠ 0 → y ∈ (BoundedEntriesSet₂ 2 : Set (G k n)) := by
    intro y hy h0 a b
    have hg := (hin y h0).2 a b
    have e := (cmp.jE (glInfiniteComponent y)).1
    have e1 : pinf ((jE (glInfiniteComponent y) : G k n).val a b) = pinf (y.val a b) := congrArg (fun z : GL (Fin n) (EE k) => z.val a b) e
    have e2 : pinf ((jE (glInfiniteComponent y) : G k n).inv a b) = pinf (y.inv a b) := congrArg (fun z : GL (Fin n) (EE k) => z.inv a b) e
    have hk := fun v => (cmp.ko v (gv v y)).1 (hy v (by simp)) a b
    exact ⟨⟨e1 ▸ hg.1.1, fun v => (hk v).1⟩, ⟨e2 ▸ hg.2.1, fun v => (hk v).2⟩⟩
  have hFi : Integrable (fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) (Measure.haar.restrict (IntegralAwayFrom ∅)) := by
    have h2 : IntegrableOn (fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) (BoundedEntriesSet₂ 2) Measure.haar :=
      hFc.continuousOn.integrableOn_compact (om.cpt 2)
    refine IntegrableOn.of_forall_sdiff_eq_zero h2 hKo.measurableSet fun y hy => ?_
    by_contra h0
    exact hy.2 (hOm y hy.1 h0)
  have hpos : 0 < ∫ y : G k n in IntegralAwayFrom ∅, φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) ∂Measure.haar := by
    rw [integral_pos_iff_support_of_nonneg (fun y => φ.nonneg) hFi]
    have ho : IsOpen (Function.support fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) := hFc.isOpen_support
    rw [Measure.restrict_apply ho.measurableSet]
    refine (ho.inter hKo).measure_pos _ ⟨1, ?_, fun v _ => ?_⟩
    · have : φ (MatrixZetaIntegrals.vec (glInfiniteComponent (1 : G k n)).val) = 1 := by rw [map_one, Units.val_one]; exact hB.2.1
      show φ (MatrixZetaIntegrals.vec (glInfiniteComponent (1 : G k n)).val) ≠ 0
      rw [this]; exact one_ne_zero
    · rw [map_one]; exact one_mem _
  obtain ⟨hd, hz⟩ := an (Measure.haar.restrict (IntegralAwayFrom ∅ : Set (G k n))) (fun y => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) (fun y => f (jE (glInfiniteComponent y)))
    (fun y => lnd (jE (glInfiniteComponent y) : G k n)) C δ hFi (hf.1.comp hjc).measurable (om.lnd.1.comp hjc).measurable
    (fun y hy => ⟨hC _, (hin y hy).1.2.le⟩)
  intro A hA
  have eA : A = fun s : ℂ => ∫ y in IntegralAwayFrom ∅, φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * f (jE (glInfiniteComponent y)) * exp (s * lnd (jE (glInfiniteComponent y) : G k n)) ∂Measure.haar :=
    funext hA
  rw [eA]
  refine ⟨hd, hz R (1 / 2) (f 1)⁻¹ (by norm_num) (fun y => φ.nonneg) (fun y hy s hs => ?_) hpos⟩
  have h3 := hin y hy
  have e : (f 1)⁻¹ * f (jE (glInfiniteComponent y)) = f (jE (glInfiniteComponent y)) / f 1 := by rw [div_eq_mul_inv, mul_comm]
  rw [e]
  refine re_ge _ s _ R h3.1.1.le ?_ hs
  have h4 : |lnd (jE (glInfiniteComponent y) : G k n)| ≤ δ := h3.1.2.le
  calc _ ≤ δ * (|R| + 1) := mul_le_mul_of_nonneg_right h4 hR.le
    _ = 1 / 8 := by rw [hδ]; field_simp

end GeneralLinearForms.Proofs₂.ArchimedeanBumpIntegral
