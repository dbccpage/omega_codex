import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MatrixPoissonSummation
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Help

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaPoissonIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_trans → EisensteinSums.MatrixPoissonSummationNonsingular → MatrixZetaIntegrals.St_dbl →
    EisensteinSums.St_P1 := by
  intro hp ha hm hq ho ht hpo hd k _ _ _ n S M a φ χ Φ ρ n0 V c cΦ sΦ z mρ i1 i2
  obtain ⟨d1, d2⟩ := hd k n _ n0 rfl
  generalize (qm k n n).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1} = μ at d1 d2
  have := (hq k n n).1
  have : Countable (GL (Fin n) k) := (Equiv.subtypeUnivEquiv fun γ => ((hm k n).z0 γ).2.2.2.2.1).symm.injective.countable
  have := (ha k (Fin (n * n))).haar
  obtain ⟨o1, o2, o3⟩ := (ho k n).lnd
  have ml := o1.measurable
  have cχ := c.cont.comp' (GeneralLinearGroup.continuous_det (n := Fin n))
  have cv : ∀ {f : G k n → Matrix (Fin n) (Fin n) (Ad k)}, Continuous f → Measurable fun y => MatrixZetaIntegrals.vec (f y) := fun h =>
    (continuous_pi fun i => h.matrix_elem _ _).measurable
  have mf : Measurable (ft Φ) := (StronglyMeasurable.integral_prod_left (f := fun x y => Φ x * conj (psi (x ⬝ᵥ y))) (by
    have := (hp k).2.2.1
    exact Continuous.stronglyMeasurable (by unfold Function.uncurry; fun_prop))).measurable
  have m1 : Measurable fun y : G k n => Φ (vec y.val) * ρ (lnd y) * χ (GeneralLinearGroup.det y) :=
    ((cΦ.measurable.comp (cv Units.continuous_val)).mul (mρ.comp ml)).mul cχ.measurable
  have m2 : Measurable fun y : G k n => ft Φ (vec y.valᵀ) * (ρ (-lnd y) * exp (n * lnd y)) * conj (χ (GeneralLinearGroup.det y)) :=
    ((mf.comp (cv Units.continuous_val.matrix_transpose)).mul (by fun_prop)).mul (continuous_conj.comp cχ).measurable
  have b : Bc fun g => conj (φ g) := ⟨continuous_conj.comp V.bc.1, V.bc.2.imp fun _ h g => (norm_conj _).trans_le (h g)⟩
  obtain ⟨-, e1⟩ := d1 _ φ φ m1 (i1.mono m1.aestronglyMeasurable (.of_forall fun y => by rw [norm_mul, c.abs, mul_one])) V.bc V.bc V.inv
  obtain ⟨f2, e2⟩ := d1 _ _ _ m2 (i2.mono m2.aestronglyMeasurable (.of_forall fun y => by rw [norm_mul, norm_conj, c.abs, mul_one])) b b
    fun γ g h => congrArg _ (V.inv γ g h)
  generalize hA : (fun y : G k n => Φ (vec y.val) * ρ (lnd y) * χ (GeneralLinearGroup.det y)) = A at m1
  simp only [congrFun hA] at e1
  generalize hA' : (fun y : G k n => ft Φ (vec y.valᵀ) * (ρ (-lnd y) * exp (n * lnd y)) * conj (χ (GeneralLinearGroup.det y))) = A' at m2
  simp only [congrFun hA'] at f2 e2
  have mK : Measurable fun p : G k n × G k n => (∑' γ : GL (Fin n) k, A (p.1⁻¹ * rat γ * p.2)) * (φ p.2 * conj (φ p.1)) :=
    (Measurable.tsum fun γ => m1.comp (by fun_prop)).mul ((V.bc.1.measurable.comp measurable_snd).mul (b.1.measurable.comp measurable_fst))
  have q := fun γ => ((hm k n).z0 γ).2.2.2.2.1
  refine (((congrArg _ (funext fun y => by rw [← hA]; ring)).trans e1).trans (ht _ _ _ (μ.prod (qm k n n)) _ _ 1 one_pos mK
    (mK.fun_comp measurable_swap) fun h mh _ => (d2 _ (mh.fun_comp mK) fun γ γ' x g g' => congrArg h ?_).trans (by simp)).2).trans
    (Eq.trans ?_ (e2.symm.trans (congrArg _ (funext fun y => ?_))))
  · obtain ⟨w, w1, w2⟩ := V.cen (zr k x)
    rw [V.inv _ _ (q _), V.inv _ _ (q _), w2, w2, map_mul, mul_mul_mul_comm, mul_conj', w1,
      ← ((Equiv.mulLeft γ⁻¹).trans (Equiv.mulRight γ')).tsum_eq fun δ => A (g⁻¹ * rat δ * g')]
    refine congrArg₂ _ (tsum_congr fun δ => congrArg A ?_) (by simp)
    have : ∀ y z : G k n, y * (blockScalarDiagonal n (zr k x) * z) = blockScalarDiagonal n (zr k x) * (y * z) := fun y z => Units.ext (by simp [RoundPart1.dia_val])
    simp [mul_assoc, this (rat _), this (rat _)⁻¹]
  · rw [ofReal_one, one_mul]
    refine integral_congr_ae ((ae_lt_top (.ennreal_tsum fun γ => (m2.fun_comp ((measurable_fst.fun_inv.mul_const (rat γ)).fun_mul
      measurable_snd)).enorm) f2.ne).mono fun ⟨g, h⟩ f => ?_)
    have li : ∀ g : G k n, lnd g⁻¹ = -lnd g := fun g => eq_neg_of_add_eq_zero_left (by rw [← o2, inv_mul_cancel, ← map_one rat, o3])
    have ci : ∀ g : G k n, χ (GeneralLinearGroup.det g⁻¹) = conj (χ (GeneralLinearGroup.det g)) := fun g =>
      (eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one])).trans (inv_eq_conj (c.abs _))
    have cr : ∀ γ : GL (Fin n) k, χ (GeneralLinearGroup.det (rat γ)) = 1 := fun γ =>
      (congrArg χ (Units.ext (RingHom.map_det _ _).symm)).trans (c.triv (GeneralLinearGroup.det γ))
    have s := (Summable.of_enorm f.ne).norm
    simp only [← hA, ← hA', Function.comp, o2, o3, li, map_mul, cr, ci, Prod.swap_prod_mk, tsum_mul_right, norm_mul, norm_conj, c.abs, mul_one,
      add_zero, conj_conj, neg_add_rev, neg_neg] at s ⊢
    by_cases e : ρ (-lnd h + lnd g) = 0
    · simp [e]
    rw [hpo k n Φ g h cΦ sΦ z ((summable_mul_right_iff (by simp [e])).1 s), ofReal_add, ofReal_neg, neg_add_eq_sub (lnd g : ℂ)]
    ring
  · simp only [← hA', TranslatedInnerProduct, per, map_mul, ← integral_conj, ofReal_zero, zero_mul, exp_zero, mul_one]
    ring

end GeneralLinearForms.Proofs₂.ZetaPoissonIdentity
