import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.HorosphereLemmas

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Horo
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
variable {n r : ℕ}

theorem hb : AdeleComponentProperties ℚ := adelic_analysis_basis_statement ℚ
theorem hc (n : ℕ) : AdelicGLComponentProperties ℚ n := adelicAnalysis_aux_three_holds ℚ n
theorem hl : IdeleLogNormProperties ℚ := adelic_analysis_logarithm_statement ℚ
theorem ultra (v : Pl ℚ) : IsUltrametricDist (v.adicCompletion ℚ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((hb.nrm v x).2.2 y).2
theorem q_gt (v : Pl ℚ) : 1 < q v := by linarith [(numberFieldPlaces_residueCard_holds ℚ).1 v]

theorem lastRow_eq_last₂ {R : Type} [CommRing R] (g : GL (Fin (r + 1)) R) : lastRow₄ g = g.val (Fin.last r) := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp
  · intro a _ ha
    rw [ite_eq_right]
    intro h
    exact ha (Fin.ext (by simpa using h))
  · simp
theorem lastRow_one₃ {R : Type} [CommRing R] : lastRow₄ (1 : GL (Fin (r + 1)) R) = Pi.single (Fin.last r) 1 := by
  rw [lastRow_eq_last₂]; funext j; simp [one_apply, Pi.single_apply, eq_comm]
theorem map_e {R : Type} [CommRing R] (f : Ad ℚ →+* R) (x : Ad ℚ) (i : Fin (r + 1)) :
    f (x - lastRow₄ (1 : G ℚ (r + 1)) i) = f x - (Pi.single (Fin.last r) 1 : Fin (r + 1) → R) i := by
  rw [lastRow_one₃, map_sub, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
theorem row_ext {x : Fin (r + 1) → Ad ℚ} {y : G ℚ (r + 1)} (h1 : (glInfiniteComponent y).val (Fin.last r) = fun i => pinf (x i))
    (h2 : ∀ v, (gv v y).val (Fin.last r) = fun i => pv v (x i)) : lastRow₄ y = x := by
  rw [lastRow_eq_last₂]; funext i
  exact hb.ext _ _ (congrFun h1 i) fun v => congrFun (h2 v) i

theorem mul_scalarMatrix_comm₇ (z : (Ad ℚ)ˣ) (g : G ℚ n) : g * blockScalarDiagonal n z = blockScalarDiagonal n z * g := (Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁ z g).symm
theorem lastRow_scalar_mul₂ (z : (Ad ℚ)ˣ) (g : G ℚ (r + 1)) : lastRow₄ (blockScalarDiagonal (r + 1) z * g) = z.val • lastRow₄ g := by
  rw [lastRow_eq_last₂, lastRow_eq_last₂]; funext i
  simp [blockScalarDiagonal]
theorem logNorm_map_one : ln (1 : (Ad ℚ)ˣ) = 0 := by have := hl.mul 1 1; rw [mul_one] at this; linarith
theorem logNorm_inv (z : (Ad ℚ)ˣ) : ln z⁻¹ = -ln z := by have := hl.mul z z⁻¹; rw [mul_inv_cancel, logNorm_map_one] at this; linarith
theorem logNorm_pow₅ (z : (Ad ℚ)ˣ) (m : ℕ) : ln (z ^ m) = m * ln z := by
  induction m with
  | zero => simp [logNorm_map_one]
  | succ m ih => rw [pow_succ, hl.mul, ih]; push_cast; ring
theorem logDet_scalar_mul (z : (Ad ℚ)ˣ) (g : G ℚ n) : lnd (blockScalarDiagonal n z * g) = n * ln z + lnd g := by
  have : GeneralLinearGroup.det (blockScalarDiagonal n z : G ℚ n) = z ^ n := by
    refine Units.ext ?_
    simp [blockScalarDiagonal]
  rw [lnd, map_mul, hl.mul, this, logNorm_pow₅, lnd]

theorem near_mono {M M' : (Ad ℚ)ˣ} (h : IsIntegralAdele₂ M'.val) {y : G ℚ n} (hy : Near Set.univ 0 (M * M') y) : Near Set.univ 0 M y :=
  ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h v))⟩⟩
theorem ideleCondition_univ_mul {M M' : (Ad ℚ)ˣ} (h : IsModulus₂ Set.univ M) (h' : IsModulus₂ Set.univ M') : IsModulus₂ Set.univ (M * M') :=
  ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, mul_one], fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (h'.2.1 v)).trans (h.2.1 v), fun v hv => absurd trivial hv⟩

def IdelesOfOrders (d : (Pl ℚ →₀ ℤ) → (Ad ℚ)ˣ) : Prop := ∀ m, pinf (d m).val = 1 ∧ ∀ v, ‖pv v (d m).val‖ = q v ^ (-m v) ∧ (m v = 0 → pv v (d m).val = 1)
theorem exists_ords : ∃ d, IdelesOfOrders d := by
  have hϖ : ∀ v : Pl ℚ, ∃ ϖ, Unif v ϖ := fun v => (s_Ve_uniformiserAndDetCompatibility ℚ 1 v).1
  choose ϖ hϖ using hϖ
  have hn : ∀ (v : Pl ℚ) (j : ℤ), ‖((ϖ v ^ j : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ)‖ = q v ^ (-j) := by
    intro v j
    refine ((hb.nrm v _).2.1 j).1 ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ v, ← WithZero.exp_zsmul]
    simp
  have hae : ∀ m : Pl ℚ →₀ ℤ, ∀ᶠ v in cofinite, ‖((ϖ v ^ (m v) : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ)‖ ≤ 1 := by
    intro m
    refine Filter.eventually_cofinite.2 (m.support.finite_toSet.subset fun v hv => ?_)
    by_contra h0
    apply hv
    have : m v = 0 := by simpa using h0
    simp [this]
  have hx : ∀ m : Pl ℚ →₀ ℤ, ∃ x : Ad ℚ, pinf x = 1 ∧ ∀ v, pv v x = ((ϖ v ^ (m v) : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) :=
    fun m => hb.ex 1 _ (hae m)
  choose x hx1 hx2 using hx
  have hmul : ∀ m : Pl ℚ →₀ ℤ, x m * x (-m) = 1 := by
    intro m
    refine hb.ext _ _ ?_ fun v => ?_
    · rw [map_mul, hx1, hx1, map_one, mul_one]
    · rw [map_mul, hx2, hx2, map_one, ← Units.val_mul, Finsupp.neg_apply, _root_.zpow_neg, mul_inv_cancel, Units.val_one]
  refine ⟨fun m => ⟨x m, x (-m), hmul m, by rw [mul_comm]; exact hmul m⟩, fun m => ⟨hx1 m, fun v => ⟨?_, fun h => ?_⟩⟩⟩
  · show ‖pv v (x m)‖ = _
    rw [hx2, hn]
  · show pv v (x m) = _
    rw [hx2, h]; simp

section
variable {d : (Pl ℚ →₀ ℤ) → (Ad ℚ)ˣ} (hd : IdelesOfOrders d)
include hd
theorem IdelesOfOrders.zero : d 0 = 1 := Units.ext (hb.ext _ _ (by rw [(hd 0).1]; simp) fun v => by rw [((hd 0).2 v).2 rfl]; simp)
theorem IdelesOfOrders.logNorm_eq_neg_sum (m : Pl ℚ →₀ ℤ) : ln (d m) = -m.sum fun v j => (j : ℝ) * Real.log (q v) := by
  rw [hl.fin _ m.support (hd m).1 fun v hv => by rw [((hd m).2 v).2 (by simpa using hv), norm_one], Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [((hd m).2 v).1, Real.log_zpow]; push_cast; ring
theorem IdelesOfOrders.logNorm_nonpos_of_orders_nonneg {m : Pl ℚ →₀ ℤ} (h : ∀ v, 0 ≤ m v) : ln (d m) ≤ 0 := by
  rw [hd.logNorm_eq_neg_sum, neg_nonpos]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (by exact_mod_cast h v) (Real.log_nonneg (q_gt v).le)
theorem IdelesOfOrders.modulus (S : Finset (Pl ℚ)) : ∃ M, IsModulus₂ Set.univ M ∧ ∀ v ∈ S, ‖pv v M.val‖ < 1 := by
  refine ⟨d (Finsupp.indicator S fun _ _ => 1), ⟨(hd _).1, fun v => ?_, fun v hv => absurd trivial hv⟩, fun v hv => ?_⟩
  · rw [((hd _).2 v).1]
    refine zpow_le_one_of_nonpos₀ (q_gt v).le ?_
    rw [Finsupp.indicator_apply]; split_ifs <;> simp
  · rw [((hd _).2 v).1, Finsupp.indicator_of_mem hv]
    exact zpow_lt_one_of_neg₀ (q_gt v) (by simp)

theorem IdelesOfOrders.prim (g : G ℚ (r + 1)) (hi : ∀ i v, ‖pv v (lastRow₄ g i)‖ ≤ 1) : ∃ m : Pl ℚ →₀ ℤ, ∀ v, 0 ≤ m v ∧ (∀ i, ‖pv v (lastRow₄ g i)‖ = 1 → m v = 0) ∧
    (∀ i, ‖pv v (((d m)⁻¹).val * lastRow₄ g i)‖ ≤ 1) ∧ ∃ i, ‖pv v (((d m)⁻¹).val * lastRow₄ g i)‖ = 1 := by
  have h1 : ∀ v, ∃ j : ℤ, (∀ i, ‖pv v (lastRow₄ g i)‖ ≤ q v ^ (-j)) ∧ ∃ i, ‖pv v (lastRow₄ g i)‖ = q v ^ (-j) := fun v => by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖pv v (lastRow₄ g i)‖
    have h0 : pv v (lastRow₄ g i) ≠ 0 := fun h => row_ne (gv v g) (Fin.last r) (funext fun j => by
      have := hi j
      rw [h, norm_zero, norm_le_zero_iff, lastRow_eq_last₂] at this
      exact this)
    have e := ((hb.nrm v (pv v (lastRow₄ g i))).2.1 (-WithZero.log (Valued.v (pv v (lastRow₄ g i))))).1
      (by rw [neg_neg, WithZero.exp_log (by simpa using h0)])
    exact ⟨_, fun j => (hi j).trans e.le, i, e⟩
  choose j h2 h3 using h1
  have h4 : ∀ v, 0 ≤ j v := fun v => by
    obtain ⟨i, e⟩ := h3 v
    have := (zpow_le_one_iff_right₀ (q_gt v)).1 (e ▸ hi i v)
    omega
  have h5 : ∀ v, 1 ≤ q v ^ (-j v) → j v = 0 := fun v h => by
    have := (one_le_zpow_iff_right₀ (q_gt v)).1 h
    have := h4 v
    omega
  have h6 : (Function.support j).Finite := (Filter.eventually_cofinite.1 ((hc _).ae g)).subset fun v hv hk => hv (by
    have := ultra v
    refine h5 v (row_unit (gv v g) (Fin.last r) (fun a b => (((hc _).ko v _).1 hk a b).2) fun i => ?_)
    have := h2 v i
    rwa [lastRow_eq_last₂] at this)
  refine ⟨Finsupp.ofSupportFinite j h6, fun v => ?_⟩
  set m := Finsupp.ofSupportFinite j h6
  have hm : m v = j v := rfl
  have hq : 0 < q v ^ (-j v) := zpow_pos (by linarith [q_gt v]) _
  have e : ∀ x, ‖pv v (((d m)⁻¹).val * x)‖ = ‖pv v x‖ / q v ^ (-j v) := fun x => by
    rw [eq_div_iff hq.ne', ← hm, ← ((hd m).2 v).1, ← norm_mul, ← map_mul, mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨i, hi'⟩ := h3 v
  exact ⟨h4 v, fun i h => h5 v (h ▸ h2 v i), fun i => by rw [e, div_le_one hq]; exact h2 v i, i, by rw [e, hi', div_self hq.ne']⟩

theorem IdelesOfOrders.dec (hr : 1 ≤ r) {M : (Ad ℚ)ˣ} (hM : IsIntegralAdele₂ M.val) {b : (Fin (r + 1) → EE ℚ) → ℝ} {ε : ℝ} (hε : ε ≤ 1 / 2) (hs : ∀ x, b x ≠ 0 → ‖x‖ ≤ ε)
    (g : G ℚ (r + 1)) (hg : rowBump M b (lastRow₄ g) ≠ 0) : ∃ m : Pl ℚ →₀ ℤ, (∀ v, 0 ≤ m v) ∧ (∀ v, ‖pv v M.val‖ < 1 → m v = 0) ∧
      rowBump M b (((d m)⁻¹).val • lastRow₄ g) = rowBump M b (lastRow₄ g) ∧ ∃ (a a' : GL (Fin (r + 1)) (EE ℚ)) (k : G ℚ (r + 1)), Near Set.univ 0 M k ∧
        ‖a.val - 1‖ + ‖a'.val - 1‖ ≤ 3 * (r + 1) * ε ∧ lnd (jE a * jE a' * k) = 0 ∧ lastRow₄ (blockScalarDiagonal (r + 1) (d m) * (jE a * jE a' * k)) = lastRow₄ g := by
  have := ultra
  have h1 : ∀ i v, ‖pv v (lastRow₄ g i - lastRow₄ (1 : G ℚ (r + 1)) i)‖ ≤ ‖pv v M.val‖ := by
    by_contra h
    exact hg (ite_eq_right h)
  have h2 := hs _ (by rwa [rowBump, ite_eq_left h1] at hg)
  obtain ⟨m, hm⟩ := hd.prim g fun i v => by
    have := add_le ((h1 i v).trans (hM v)) (single_le (Fin.last r) i)
    rwa [map_e, sub_add_cancel] at this
  have h3 : ∀ v, ‖pv v M.val‖ < 1 → m v = 0 := fun v h => (hm v).2.1 (Fin.last r) (eq_one (by
    have := (h1 (Fin.last r) v).trans_lt h
    rwa [map_e, Pi.single_eq_same] at this))
  have inv : ∀ {R : Type} [CommRing R] (f : Ad ℚ →+* R), f (d m).val = 1 → ∀ x, f (((d m)⁻¹).val * x) = f x := fun f h x => by
    rw [← one_mul (f (_ * x)), ← h, ← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have h4 : ∀ i v, ‖pv v (((d m)⁻¹).val * lastRow₄ g i - lastRow₄ (1 : G ℚ (r + 1)) i)‖ ≤ ‖pv v M.val‖ := fun i v => by
    by_cases h : m v = 0
    · rw [map_sub, inv _ (((hd m).2 v).2 h), ← map_sub]; exact h1 i v
    · rw [map_e]
      exact (sub_le ((hm v).2.2.1 i) (single_le _ _)).trans (not_lt.1 fun h' => h (h3 v h'))
  have h5 : ∀ v, ∃ k : GL (Fin (r + 1)) (v.adicCompletion ℚ), k ∈ KO v (r + 1) ∧ (∀ a b, ‖(k.val - 1) a b‖ ≤ ‖pv v M.val‖) ∧
      k.val (Fin.last r) = fun i => pv v (((d m)⁻¹).val * lastRow₄ g i) := fun v => by
    obtain ⟨i, hi⟩ := (hm v).2.2.2
    obtain ⟨k, a1, a2, a3⟩ := row_fin (Fin.last r) i (fun i => pv v (((d m)⁻¹).val * lastRow₄ g i)) (hm v).2.2.1 hi fun j => by
      have := h4 j v
      rwa [map_e] at this
    exact ⟨k, ((hc _).ko v k).2 a1, a2, a3⟩
  choose f f1 f2 f3 using h5
  obtain ⟨k, k1, k2⟩ := (hc (r + 1)).ex 1 f (.of_forall f1)
  obtain ⟨a, a', a1, a2, a3⟩ := row_inf (o := 0) (l := Fin.last r) (fun h => by have := congrArg Fin.val h; simp at this; omega) _ h2 hε
  have e1 : glInfiniteComponent (jE a * jE a' * k) = a * a' := by rw [map_mul, map_mul, k1, ((hc _).jE a).1, ((hc _).jE a').1, mul_one]
  have e2 : ∀ v, gv v (jE a * jE a' * k) = f v := fun v => by rw [map_mul, map_mul, k2, ((hc _).jE a).2, ((hc _).jE a').2, mul_one, one_mul]
  refine ⟨m, fun v => (hm v).1, h3, ?_, a, a', k, ⟨by rw [k1]; simp, fun v hv => absurd trivial hv, fun v => by rw [k2]; exact ⟨f1 v, f2 v⟩⟩,
    by simpa using a3, ?_, ?_⟩
  · rw [rowBump, rowBump, ite_eq_left h1, ite_eq_left (by exact h4)]
    congr 1; funext i
    rw [map_sub, map_sub, Pi.smul_apply, smul_eq_mul, inv _ (hd m).1]
  · rw [lnd, hl.fin _ ∅ (by rw [Proofs₂.EulerFactorisationIwasawaSplitting.infinitePart_det₃, e1, a1]) fun v _ => by
      rw [Proofs₂.EulerFactorisationIwasawaSplitting.localPart_det, e2]; exact Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb v _ (f1 v)]
    simp
  · rw [lastRow_scalar_mul₂, row_ext (x := fun i => ((d m)⁻¹).val * lastRow₄ g i) ?_ fun v => by rw [e2, f3]]
    · funext i
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
    · rw [e1, a2]; funext i
      rw [Pi.add_apply, map_e, inv _ (hd m).1]; ring
end

theorem scal (a : (Ad ℚ)ˣ) (Ψ : (Fin n → Ad ℚ) → ℝ) (hΨ : Integrable Ψ (muP ℚ (Fin n))) : Integrable (fun x => Ψ (a.val • x)) (muP ℚ (Fin n)) ∧
    ∫ x, Ψ (a.val • x) ∂muP ℚ (Fin n) = Real.exp (-(n * ln a)) * ∫ x, Ψ x ∂muP ℚ (Fin n) := by
  have := (adelicAnalysis_measure_holds ℚ).1
  have hm : Measurable fun x : Fin n → Ad ℚ => a.val • x := (continuous_const_smul _).measurable
  have hm1 : Measurable fun x : Ad ℚ => a.val * x := (continuous_const_mul _).measurable
  have e : (Measure.pi fun _ : Fin n => muA ℚ) = ENNReal.ofReal (Real.exp (n * ln a)) • (muP ℚ (Fin n)).map fun x => a.val • x := by
    refine Measure.pi_eq fun s hs => ?_
    have e1 : (fun x : Fin n → Ad ℚ => a.val • x) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => (a.val * ·) ⁻¹' s i := rfl
    have e2 : ∀ i, muA ℚ ((a.val * ·) ⁻¹' s i) = ENNReal.ofReal (Real.exp (-ln a)) * muA ℚ (s i) := fun i => by
      rw [← Measure.map_apply hm1 (hs i), adelic_analysis_aux_three ℚ a]; rfl
    rw [Measure.smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs), e1, muP, Measure.pi_pi, smul_eq_mul]
    simp_rw [e2]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
  have e' : muP ℚ (Fin n) = _ := e
  have hi : Integrable Ψ ((muP ℚ (Fin n)).map fun x => a.val • x) :=
    (integrable_smul_measure (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 (e' ▸ hΨ)
  refine ⟨hi.comp_measurable hm, ?_⟩
  have e3 := congrArg (fun μ => ∫ x, Ψ x ∂μ) e'
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at e3
  rw [e3, integral_map hm.aemeasurable hi.aestronglyMeasurable, ← mul_assoc, ← Real.exp_add]
  simp

theorem isFlatAutomorphic_one : Fa (fun _ => 1 : Fn n) := ⟨⟨⟨continuous_const, 1, fun _ => by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
theorem band_volume_eq_slabMeasure (H : HilbertSpaceProperties n) (t : ℝ) : IsFiniteMeasure ((qm ℚ n n).restrict (determinantBand n t)) ∧
    ((qm ℚ n n).restrict (determinantBand n t)).real Set.univ = (slabMeasure n).real Set.univ := by
  have e := H.integralDeterminantBandEq _ isFlatAutomorphic_one t
  rw [integral_const, integral_const, Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.ofReal_inj] at e
  refine ⟨⟨lt_top_iff_ne_top.2 fun h => ?_⟩, e⟩
  rw [Measure.real, h, ENNReal.toReal_top] at e
  have := congrFun (H.zero _ isFlatAutomorphic_one (by simp [nrm, ← e])) 1
  simp at this

theorem Bc.right {F : Fn n} (h : Bc F) (y : G ℚ n) : Bc fun g => F (g * y) :=
  ⟨h.cont.comp (continuous_mul_const y), h.bdd.imp fun _ hC _ => hC _⟩

theorem norm_horosphereIntegral_le (H : HilbertSpaceProperties r) {F : Fn (r + 1)} {A : ℝ} (h : ∀ g, ‖F g‖ ≤ A) (t : ℝ) : ‖hor F t‖ ≤ A * (slabMeasure r).real Set.univ := by
  obtain ⟨_, e⟩ := band_volume_eq_slabMeasure H t
  rw [← e]
  exact norm_integral_le_of_norm_le_const (.of_forall fun h' => (adelicAnalysis_average_holds ℚ (Fin r)).le _ _ fun _ => h _)
theorem horosphereIntegral_const_mul (c : ℂ) (F : Fn (r + 1)) (t : ℝ) : hor (fun g => c * F g) t = c * hor F t := by
  simp only [hor, avg, integral_const_mul]
theorem horosphere_sub (H : HilbertSpaceProperties r) {F F' : Fn (r + 1)} (h : Bc F) (h' : Bc F') (t : ℝ) : hor (fun g => F g - F' g) t = hor F t - hor F' t := by
  obtain ⟨_, -⟩ := band_volume_eq_slabMeasure H t
  have c1 := Proofs₂.FourierCoefficientOneStep.cont_col (k := ℚ) (n := r + 1) r
  have c2 := Proofs₂.LastRowFamilies.cont_up (k := ℚ) r.le_succ
  have A := adelicAnalysis_average_holds ℚ (Fin r)
  have : FirstCountableTopology (G ℚ r) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  have i1 : ∀ {F : Fn (r + 1)}, Bc F → Integrable (fun h : G ℚ r => avg fun y : Fin r → Ad ℚ => F (RankinSelbergDefinitions.col r y * up r.le_succ h))
      ((qm ℚ r r).restrict (determinantBand r t)) := fun {F} h => by
    obtain ⟨C, hC⟩ := h.bdd
    refine Integrable.of_bound (A.cont (G ℚ r) (fun h y => F (RankinSelbergDefinitions.col r y * up r.le_succ h)) ?_).aestronglyMeasurable C
      (.of_forall fun _ => A.le _ _ fun _ => hC _)
    exact h.cont.comp ((c1.comp continuous_snd).mul (c2.comp continuous_fst))
  rw [hor, hor, hor, ← integral_sub (i1 h) (i1 h')]
  congr 1; funext x
  exact integral_sub (A.int _ (h.cont.comp (c1.mul continuous_const))) (A.int _ (h'.cont.comp (c1.mul continuous_const)))

theorem eis_near (H : HilbertSpaceProperties n) {F : Fn n} (hF : Fa F) {D : ℝ} (hD : ∀ g, ‖F g‖ ≤ D) {Ψ : (Fin n → Ad ℚ) → ℝ} {t : ℝ}
    (hi : IntegrableOn (eis Ψ) (determinantBand n t) (qm ℚ n n)) :
    ‖∫ g in determinantBand n t, F g * eis Ψ g ∂qm ℚ n n - ∫ g, F g ∂slabMeasure n‖ ≤ D * ∫ g in determinantBand n t, |eis Ψ g - 1| ∂qm ℚ n n := by
  obtain ⟨_, -⟩ := band_volume_eq_slabMeasure H t
  have i1 : Integrable F ((qm ℚ n n).restrict (determinantBand n t)) := .of_bound hF.cont.aestronglyMeasurable D (.of_forall hD)
  have i2 : Integrable (fun g => F g * eis Ψ g) ((qm ℚ n n).restrict (determinantBand n t)) :=
    hi.ofReal.bdd_mul hF.cont.aestronglyMeasurable (.of_forall hD)
  rw [← H.integralDeterminantBandEq F hF t, ← integral_sub i2 i1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi.sub (integrable_const 1)).abs.const_mul D) (.of_forall fun g => ?_)
  have : F g * eis Ψ g - F g = F g * ((eis Ψ g - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hD g) (abs_nonneg _)

theorem bump_nonneg (M : (Ad ℚ)ˣ) {b : (Fin n → EE ℚ) → ℝ} (h : 0 ≤ b) : 0 ≤ rowBump M b := fun x => by
  unfold rowBump; split_ifs
  · exact h _
  · exact le_rfl

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Horo
