import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.SizeBounds
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SobolevNormsOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth.WhittakerTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence Ord Row)
open GeneralLinearForms.LocalZetaFunction (HasScalarZetaCoefficients)
open GeneralLinearForms.WhittakerRays (spn)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed comm1)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (localEmbedding_supported_singleton on_mul)
open GeneralLinearForms.GodementJacquet (localMatrixSize)
open GeneralLinearForms.Proofs₂.InvolutionLocalWhittaker (one_le_localMatrixSize norm_entry_le_localMatrixSize₂ norm_inv_entry_le_localMatrixSize₂)
open GeneralLinearForms.GodementJacquet.AdelicHeight (fin_supp)

theorem height_diagonal_box_le {u : (Ad k)ˣ} (h : u.val ∈ box 1) (P : Fin n → Prop) [DecidablePred P] : hh (dg fun i => if P i then u else 1 : G k n) ≤ 3 * Real.exp (-ln u) ^ 2 := by
  obtain ⟨i1, c1⟩ := DerivativeNormBounds.inv_le u h
  rw [hh, sq, ← mul_assoc, finprod_eq_prod _ (fin_supp (adelicAnalysis_aux_three_holds k n) _)]
  refine mul_le_mul ?_ (le_trans (Finset.prod_le_prod₀ (fun v _ => zero_le_one.trans (one_le_localMatrixSize ..)) fun v _ => ?_) (prod_box h _))
    (Finset.prod_nonneg fun v _ => zero_le_one.trans (one_le_localMatrixSize ..)) (by positivity)
  · have : ∀ x : Fin n → Ad k, (∀ i, ‖pinf (x i)‖ ≤ Real.exp (-ln u)) → ‖(diagonal x).map pinf‖ ≤ Real.exp (-ln u) := fun x hx => by
      rwa [diagonal_map (map_zero _), linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    refine (add_le_add c1 (add_le_add (this _ fun i => ?_) (this _ fun i => ?_))).trans_eq (by ring) <;> beta_reduce <;> split_ifs
    exacts [h.1.trans c1, by simpa using c1, i1, by simpa using c1]
  · have n1 : 1 ≤ ‖pv v u.val‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 (u.isUnit.map (pv v)).ne_zero)).2 (h.2 v)
    refine max_le n1 (max_le ?_ ?_) <;> refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_ <;> change ‖pv v (diagonal _ _ _)‖ ≤ _ <;>
      rw [diagonal_apply] <;> beta_reduce <;> split_ifs <;> simp [n1, (h.2 v).trans n1]

omit [AdeleTopologyProperties k] in
theorem height_unipotent_bound (g : G k m) : hh (uni (i := m) fun p : Blk (m + m) m => g.val ⟨p.1.1, p.2.1⟩ ⟨p.1.2 - m, by omega⟩ : G k (m + m)) ≤ (8 * m + 1) * hh g := by
  generalize hy : (uni _ : G k (m + m)) = y
  have en : ∀ {R : Type} [NormedCommRing R] [NormOneClass R] (f : Ad k →+* R) (B : ℝ), 1 ≤ B → (∀ a b, ‖f (g.val a b)‖ ≤ B) → ∀ a b, ‖f (y.val a b)‖ ≤ B ∧ ‖f (y.inv a b)‖ ≤ B :=
    fun f B b1 h a b => by
      subst hy
      simp only [uni, blk, Matrix.add_apply, Matrix.sub_apply, one_apply, of_apply]
      split_ifs with h1 h2
      · omega
      all_goals simp [b1, h, zero_le_one.trans b1]
  have n0 := norm_nonneg (glInfiniteComponent g).val
  have n1 := norm_nonneg (glInfiniteComponent g).inv
  have n2 : 0 ≤ nm (glInfiniteComponent g) := add_nonneg n0 n1
  have op : ∀ X : ArchimedeanMatrix₂ k (m + m), (∀ a b, ‖X a b‖ ≤ 1 + nm (glInfiniteComponent g)) → ‖X‖ ≤ 2 * m * (1 + nm (glInfiniteComponent g)) := fun X h => by
    rw [linfty_opNorm_def, ← Real.le_toNNReal_iff_coe_le (by positivity), Finset.sup_le_iff]
    refine fun a _ => (Real.le_toNNReal_iff_coe_le (by positivity)).2 ?_
    rw [NNReal.coe_sum]; exact (Finset.sum_le_sum fun b _ => h a b).trans_eq (by simp; ring)
  have e := en pinf (1 + nm (glInfiniteComponent g)) (by linarith) fun a b => (Proofs₂.CompactAveragingTheorem.ent_le (glInfiniteComponent g).val a b).trans (by rw [nm]; linarith)
  rw [hh, hh, ← mul_assoc]
  refine mul_le_mul ((add_le_add le_rfl (add_le_add (op _ fun a b => (e a b).1) (op _ fun a b => (e a b).2))).trans ?_) (finprod_le_finprod₀ (fin_supp (adelicAnalysis_aux_three_holds k _) _)
    (fun v => zero_le_one.trans (one_le_localMatrixSize ..)) (fin_supp (adelicAnalysis_aux_three_holds k _) _) fun v => ?_) (zero_le_one.trans (Proofs₂.CramerBound.P_one _)) (by positivity)
  · nlinarith [mul_nonneg (m.cast_nonneg (α := ℝ)) n2, m.cast_nonneg (α := ℝ)]
  · have e := en (pv v) _ (one_le_localMatrixSize v (gv v g)) (norm_entry_le_localMatrixSize₂ v (gv v g))
    exact max_le (one_le_localMatrixSize ..) (max_le ((pi_norm_le_iff_of_nonneg (zero_le_one.trans (one_le_localMatrixSize ..))).2 fun p => (e _ _).1)
      ((pi_norm_le_iff_of_nonneg (zero_le_one.trans (one_le_localMatrixSize ..))).2 fun p => (e _ _).2))

variable (k)
theorem count_sum (m : ℕ) : ∃ (b : ℕ) (C : ℝ), ∀ (h : G k m) (s : Finset (GL (Fin m) k)), ∑ γ ∈ s, (hh (rat γ * h) ^ b)⁻¹ ≤ C := by
  have H := fun n => (s_GodementJacquet_St_ht k n).one
  have H0 := fun n g => zero_lt_one.trans_le (H n g).1
  · obtain ⟨s, sm⟩ := s_EisensteinSums_St_cntH k (m + m) m
    have sm' : Summable fun γ : GL (Fin m) k => (hh (rat γ : G k m) ^ s)⁻¹ := by
      refine .of_nonneg_of_le (fun γ => by have := H0 _ (rat γ); positivity) (fun γ => ?_) ((sm.comp_injective (i := fun (γ : GL (Fin m) k) p =>
        γ.val ⟨p.1.1, p.2.1⟩ ⟨p.1.2 - m, by omega⟩) fun γ δ e => Units.ext (Matrix.ext fun a b => ?_)).mul_left ((8 * m + 1 : ℝ) ^ s))
      · rw [Function.comp, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos (H0 ..) _) (pow_pos (H0 ..) _), one_mul, ← mul_pow]
        refine pow_le_pow_left₀ (H0 ..).le (le_trans (le_of_eq (congrArg hh (Units.ext (Matrix.ext fun a b => ?_)))) (height_unipotent_bound _)) _
        simp only [rat, uni, blk, GeneralLinearGroup.map_apply, Matrix.add_apply, one_apply, of_apply]
        split_ifs <;> simp
      · simpa using congrFun e ⟨(a.castAdd m, b.natAdd m), by simp⟩
    refine ⟨2 * s, ∑' γ : GL (Fin m) k, (hh (rat γ : G k m) ^ s)⁻¹, fun h T => ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | ne
    · exact tsum_nonneg fun γ => by have := H0 _ (rat γ); positivity
    obtain ⟨δ, -, mn⟩ := T.exists_min_image (fun γ => hh (rat γ * h)) ne
    rw [← (Equiv.mulRight δ⁻¹).tsum_eq]
    refine (Finset.sum_le_sum fun γ hγ => ?_).trans (((Equiv.mulRight δ⁻¹).summable_iff.2 sm').sum_le_tsum T fun γ _ => (inv_pos.2 (pow_pos (H0 ..) _)).le)
    rw [pow_mul]
    refine inv_anti₀ (pow_pos (H0 ..) _) (pow_le_pow_left₀ (H0 ..).le ?_ _)
    have := (H _ (rat γ * h)).2.2.2 (rat δ * h)⁻¹
    rw [(H _ _).2.1, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ← map_inv, ← map_mul] at this
    exact this.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (mn γ hγ) (H0 ..).le)

theorem s_count : St_count k := by
  have H := fun n => (s_GodementJacquet_St_ht k n).one
  have H0 := fun n g => zero_lt_one.trans_le (H n g).1
  refine ⟨count_sum k, fun m c => ?_⟩
  have L := adelic_analysis_logarithm_statement k
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℚ k := ⟨_, rfl⟩
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd ▸ Module.finrank_pos
  refine ⟨d * ((m * m + 1) * 2) * m, hh (1 : G k m) * (9 * Real.exp c ^ 2) ^ m, fun τ M B hc hM B1 hB => ?_⟩
  obtain ⟨z1, z2, z3⟩ := L.zr (-(d * Real.log B))
  rw [← hd, neg_div, mul_div_cancel_left₀ _ (by positivity), Real.exp_neg, Real.exp_log (by positivity)] at z2
  have bx : ∀ x : (Ad k)ˣ, x.val ∈ box B → (zr k (-(d * Real.log B)) * x).val ∈ box 1 := fun x h => ⟨by
    rw [Units.val_mul, map_mul, z2, ← Algebra.smul_def, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]; exact h.1,
    fun v => by simpa [z3] using h.2 v⟩
  have b1 := bx M ⟨by simpa [hM.1] using B1, hM.2.1⟩
  have b2 := fun j => bx _ (hB j)
  simp only [← mul_assoc] at b2
  have l0 : ∀ x : (Ad k)ˣ, x.val ∈ box 1 → ln x ≤ 0 := fun x h => by simpa using L.le x 1 h
  have eρ : Real.exp (-ln (zr k (-(d * Real.log B)) * M)) ≤ (Real.exp (-ln M) * B) ^ d := by
    rw [L.mul, z1, ← Real.exp_log (show 0 < B by positivity), ← Real.exp_add, ← Real.exp_nat_mul, Real.log_exp, Real.exp_le_exp]
    nlinarith [l0 M ⟨by simp [hM.1], hM.2.1⟩]
  generalize zr k _ * M = ρ at b1 b2 eρ
  have lp : ∀ f : Fin m → (Ad k)ˣ, ln (∏ i, f i) = ∑ i, ln (f i) := fun f => map_prod (MonoidHom.mk' (fun x => Multiplicative.ofAdd (ln x)) L.mul) f _
  have lo : ∀ j, -ln (ρ * rt τ j) ≤ c + (m * m : ℕ) * -ln ρ := fun j => by
    have e : lnd (dg τ) = ∑ i, ∑ j, ln (if i ≤ j then rt τ j else 1) := by
      rw [lnd, (reductionTheory_matrix_holds _ m).dg.2.1, Finset.prod_congr rfl fun i _ => Proofs₂.DiagonalHeightBound.torus_entry_eq_prod_roots τ i]
      simp only [lp]
    have : ∑ i, ∑ j, ln (if i ≤ j then rt τ j else 1) ≤ ∑ i, ∑ i', ((if i' = j then if i = j then ln (ρ * rt τ j) else 0 else 0) + -ln ρ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => by
        have := l0 _ (b2 i'); have := l0 _ b1; have := L.mul ρ (rt τ i'); have := L.mul 1 1
        rw [mul_one] at this
        split_ifs with h1 <;> subst_vars <;> first | linarith | exact absurd le_rfl h1
    simp [Finset.sum_add_distrib] at this ⊢; linarith
  have key : ∀ s : Finset (Fin m), hh (dg fun i => ∏ j ∈ s, if i ≤ j then rt τ j else 1 : G k m) ≤
      hh (1 : G k m) * (9 * Real.exp c ^ 2 * (Real.exp (-ln M) * B) ^ (d * ((m * m + 1) * 2))) ^ s.card := fun s => by
    induction s using Finset.induction with
    | empty => simp [show (dg fun _ => 1 : G k m) = 1 from Units.ext (by simp [dg])]
    | insert j s hj ih =>
      have e : (dg fun i => ∏ j ∈ insert j s, if i ≤ j then rt τ j else 1 : G k m) = (dg fun i => ∏ j ∈ s, if i ≤ j then rt τ j else 1) *
          ((dg fun i => if i ≤ j then ρ * rt τ j else 1) * (dg fun i => if i ≤ j then ρ else 1)⁻¹) := by
        rw [← mul_assoc, eq_mul_inv_iff_mul_eq, ← (reductionTheory_matrix_holds _ m).dg.1, ← (reductionTheory_matrix_holds _ m).dg.1]
        refine congrArg dg (funext fun i => ?_)
        simp only [Pi.mul_apply, Finset.prod_insert hj]; split_ifs <;> simp only [mul_comm, mul_left_comm, mul_assoc, one_mul]
      rw [e, Finset.card_insert_of_notMem hj, pow_succ, ← mul_assoc (hh 1)]
      refine ((H _ _).2.2.2 _).trans (mul_le_mul ih (((H _ _).2.2.2 _).trans ?_) (H0 ..).le (by have := H0 m 1; positivity))
      have i1 := height_diagonal_box_le (b2 j) (· ≤ j)
      have i2 := height_diagonal_box_le b1 (· ≤ j)
      have i3 := Real.exp_le_exp.2 (lo j)
      rw [Real.exp_add, Real.exp_nat_mul] at i3
      rw [(H _ _).2.1]
      calc _ ≤ 3 * (Real.exp c * ((Real.exp (-ln M) * B) ^ d) ^ (m * m)) ^ 2 * (3 * ((Real.exp (-ln M) * B) ^ d) ^ 2) :=
            mul_le_mul (i1.trans (by gcongr; exact i3.trans (by gcongr))) (i2.trans (by gcongr)) (H0 ..).le (by positivity)
        _ = _ := by ring
  simpa [← Proofs₂.DiagonalHeightBound.torus_entry_eq_prod_roots, mul_pow, ← pow_mul, mul_assoc] using key .univ

end GeneralLinearForms.Growth.WhittakerTestVectors
