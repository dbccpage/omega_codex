import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.OpenNeighbourhood

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantMeasureTestFunction
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
open GeneralLinearForms.Proofs₂.LevelKernel₂ (ent)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem upper_bound₂ (A : UniformInfinitePlaces k 𝕜 ι) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x i, ‖A.E x i‖ ≤ K * ‖x‖ :=
  ⟨‖(A.E.toRingHom.toAddMonoidHom).toRealLinearMap A.cont‖, norm_nonneg _, fun x i =>
    (norm_le_pi_norm (A.E x) i).trans
      (ContinuousLinearMap.le_opNorm ((A.E.toRingHom.toAddMonoidHom).toRealLinearMap A.cont) x)⟩

theorem gm_diagonal_eq (t : Fin n → 𝕜) (h : ∀ j, t j ≠ 0) :
    gm (of.symm (diagonal t)) = dg fun j => Units.mk0 (t j) (h j) := by
  have hu : IsUnit (of (of.symm (diagonal t))) := (dg fun j => Units.mk0 (t j) (h j)).isUnit
  unfold gm
  rw [dif_pos hu]
  exact Units.ext rfl

theorem exists_torus_entries_bound (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (hS : ArchimedeanParameters.ArchimedeanGLProductIdentification) (C : AdelicGLComponentProperties k n) (A : UniformInfinitePlaces k 𝕜 ι) (M : (Ad k)ˣ) : ∃ R : ℝ,
    ∀ p : ι → GL (Fin n) 𝕜 × (Fin n → 𝕜), (∀ i, IsUnitaryGL (p i).1) → (∀ i j, (p i).2 j ≠ 0) →
    (jE (gQ A fun i => tk (p i)) : G k n) ∈ UnipotentSaturatedNeighbourhood M → ∀ i j, max ‖(p i).2 j‖ ‖(p i).2 j‖⁻¹ ≤ R := by
  obtain ⟨K, hK, hE⟩ := upper_bound₂ A
  obtain ⟨hb, -, -, -⟩ := hS k 𝕜 ι A n
  obtain ⟨-, -, -, h4, h5⟩ := hiw 𝕜 n
  refine ⟨n * (K * (2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2)), fun p hU h0 ⟨y, hy, hV⟩ i j => ?_⟩
  have hX : A.gI i (gQ A fun i => tk (p i)) = tk (p i) :=
    congrFun (Function.invFun_eq (hb.2 fun i => tk (p i))) i
  have hB : glInfiniteComponent (y * jE (gQ A fun i => tk (p i))) = glInfiniteComponent y * gQ A fun i => tk (p i) := by
    rw [map_mul, (C.jE _).1]
  have hBn : HasEntriesBoundedBy (K * (2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2))
      (A.gI i (glInfiniteComponent (y * jE (gQ A fun i => tk (p i))))) := fun a b =>
    ⟨(hE _ i).trans (mul_le_mul_of_nonneg_left ((ent _ a b).trans (norm_val_le_of_norm_sub_one_le_half _ hV.2.le)) hK),
     (hE _ i).trans (mul_le_mul_of_nonneg_left ((ent _ a b).trans (norm_inv_le_of_norm_sub_one_le_half _ hV.2.le)) hK)⟩
  obtain ⟨y', t', o', hy', ho', he, ht⟩ := h4 _ _ hBn
  have e2 : A.gI i (glInfiniteComponent y) * dg (fun j => Units.mk0 _ (h0 i j)) * (p i).1 = y' * dg t' * o' := by
    rw [← he, hB, map_mul, hX, tk, gm_diagonal_eq _ (h0 i), mul_assoc]
  have hu : Uni (A.gI i (glInfiniteComponent y)) :=
    uni_map ((Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom) (uni_map pinf hy)
  have h6 := h5 _ _ _ _ _ _ hu hy' (hU i) ho' e2 j
  have q := ht j
  rw [← h6] at q
  simpa using q

theorem rp {x Q e : ℝ} (hx : 0 < x) (h1 : x ≤ Q) (h2 : x⁻¹ ≤ Q) : x ^ e ≤ Q ^ |e| := by
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow hx.le h1 h
  · have : x ^ e = x⁻¹ ^ (-e) := by rw [← Real.rpow_neg_eq_inv_rpow, neg_neg]
    rw [abs_of_nonpos h, this]
    exact Real.rpow_le_rpow (inv_nonneg.2 hx.le) h2 (neg_nonneg.2 h)

theorem exists_density_le_ofReal_of_torus_bound (R : ℝ) : ∃ D : ℝ, ∀ q : GL (Fin n) 𝕜 × (Fin n → 𝕜), (∀ j, q.2 j ≠ 0) →
    (∀ j, max ‖q.2 j‖ ‖q.2 j‖⁻¹ ≤ R) → dl q ≤ ENNReal.ofReal D := by
  refine ⟨∏ j : Fin n, (R ^ dd 𝕜) ^ |2 * (j.val : ℝ) - n|, fun q h0 h => ?_⟩
  unfold dl
  refine ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)
    fun j _ => rp (pow_pos (norm_pos_iff.2 (h0 j)) _) ?_ ?_)
  · exact pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (h j)) _
  · unfold md
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) ((le_max_right _ _).trans (h j)) _

theorem lintegral_mul_prod_density_lt_top [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin n) 𝕜))
    (hν : NuK ν) (Gf : (ι → GL (Fin n) 𝕜 × (Fin n → 𝕜)) → ℝ≥0∞) (R : ℝ) (hG1 : ∀ p, Gf p ≤ 1)
    (h : ∀ p, (∀ i, IsUnitaryGL (p i).1) → (∀ i j, (p i).2 j ≠ 0) → Gf p ≠ 0 → ∀ i j, max ‖(p i).2 j‖ ‖(p i).2 j‖⁻¹ ≤ R) :
    ∫⁻ p, Gf p * ∏ i, dl (p i) ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ : Fin n => μ)) < ⊤ := by
  have := hν.1
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have s3 : SigmaFinite (ν.prod (Measure.pi fun _ : Fin n => μ)) := inferInstance
  obtain ⟨D, hD⟩ := exists_density_le_ofReal_of_torus_bound (𝕜 := 𝕜) (n := n) R
  have h4 : ∀ᵐ x ∂μ, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  have h3 : ∀ᵐ t ∂(Measure.pi fun _ : Fin n => μ), ∀ j, t j ≠ 0 :=
    eventually_all.2 fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) j).ae (p := fun x => x ≠ 0) h4
  have h2 : ∀ᵐ q ∂ν.prod (Measure.pi fun _ : Fin n => μ), IsUnitaryGL q.1 ∧ ∀ j, q.2 j ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae hν.2.1).and (Measure.quasiMeasurePreserving_snd.ae h3)
  have ae : ∀ᵐ p ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ : Fin n => μ)), ∀ i, IsUnitaryGL (p i).1 ∧ ∀ j, (p i).2 j ≠ 0 :=
    eventually_all.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : ι => ν.prod (Measure.pi fun _ : Fin n => μ)) i).ae
      (p := fun q => IsUnitaryGL q.1 ∧ ∀ j, q.2 j ≠ 0) h2
  refine lt_of_le_of_lt (lintegral_mono_ae (g := (Set.pi Set.univ fun _ : ι =>
      (Set.univ : Set (GL (Fin n) 𝕜)) ×ˢ Metric.closedBall (0 : Fin n → 𝕜) (max R 0)).indicator
        fun _ => ENNReal.ofReal D ^ Fintype.card ι) ?_)
    ((lintegral_indicator_const_le _ _).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ?_))
  · filter_upwards [ae] with p hp
    by_cases h0 : Gf p = 0
    · rw [h0, zero_mul]; exact zero_le
    · have hb := h p (fun i => (hp i).1) (fun i => (hp i).2) h0
      rw [Set.indicator_of_mem (fun i _ => ⟨trivial, by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
        exact fun j => ((le_max_left _ _).trans (hb i j)).trans (le_max_left _ _)⟩)]
      calc Gf p * ∏ i, dl (p i) ≤ 1 * ∏ _i : ι, ENNReal.ofReal D :=
            mul_le_mul' (hG1 p) (Finset.prod_le_prod' fun i _ => hD _ (hp i).2 (hb i))
        _ = _ := by simp
  · rw [Measure.pi_pi]
    refine ENNReal.prod_lt_top fun i _ => ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_closedBall_lt_top

end GeneralLinearForms.Proofs₂.InvariantMeasureTestFunction
