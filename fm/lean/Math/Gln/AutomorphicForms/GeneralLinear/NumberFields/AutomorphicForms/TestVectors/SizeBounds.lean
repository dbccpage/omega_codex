import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.Space
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.DerivativeWords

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
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉ HasLevelAlong)
open GeneralLinearForms.GodementJacquet (localMatrixSize)
open GeneralLinearForms.Proofs₂.InvolutionLocalWhittaker (one_le_localMatrixSize norm_entry_le_localMatrixSize₂ norm_inv_entry_le_localMatrixSize₂)
open GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance (eqv rinv)

omit [AdeleTopologyProperties k] in
theorem prod_localMatrixSize_le_height (g : G k n) (T : Finset (Pl k)) : ∏ v ∈ T, localMatrixSize v (gv v g) ≤ hh g ∧ nm (glInfiniteComponent g) ≤ hh g := by
  have f := GodementJacquet.AdelicHeight.fin_supp (adelicAnalysis_aux_three_holds k n) g
  have n0 : 0 ≤ nm (glInfiniteComponent g) := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have := Proofs₂.CramerBound.P_one g
  refine ⟨le_trans ?_ (Proofs₂.CramerBound.finprod_localMatrixSize_le_height g), by rw [hh]; nlinarith⟩
  rw [finprod_eq_prod_of_mulSupport_subset (s := T ∪ f.toFinset) _ (by simp)]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left (fun v _ => zero_le_one.trans (one_le_localMatrixSize ..)) fun v _ _ => one_le_localMatrixSize ..

omit [AdeleTopologyProperties k] in
theorem prod_box {t : (Ad k)ˣ} (h : t.val ∈ box 1) (S : Finset (Pl k)) : ∏ v ∈ S, ‖pv v t.val‖⁻¹ ≤ Real.exp (-ln t) := by
  have L := adelic_analysis_logarithm_statement k
  have n0 : ∀ v, pv v t.val ≠ 0 := fun v => (t.isUnit.map (pv v)).ne_zero
  obtain ⟨M, hM, e⟩ := exists_modulus_with_components S (pv · t.val) fun v _ => ⟨n0 v, h.2 v⟩
  have := L.le (t * M⁻¹) 1 ⟨by simpa [show pinf (M⁻¹).val = 1 by simpa [hM.1] using (map_mul pinf M.val (M⁻¹).val).symm] using h.1, fun v => by
    by_cases hv : v ∈ S <;> simp [e v, hM.2.2 v, hv, n0, h.2 v]⟩
  have e2 := L.mul (t * M⁻¹) M
  rw [inv_mul_cancel_right, L.fin M S hM.1 hM.2.2] at e2
  refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 (show -∑ v ∈ S, Real.log ‖pv v M.val‖ ≤ _ by simp at this; linarith))
  rw [Real.exp_neg, Real.exp_sum, Finset.prod_inv_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun v hv => by rw [e v hv, Real.exp_log (norm_pos_iff.2 (n0 v))])

theorem off_one (m : ℕ) : ∃ c : ℕ, ∀ (S : Finset (Pl k)) (v : Pl k) a (w : AdelicBoundedContinuous k (m + 1)) g x, IsUnramifiedCharacterOff (1 : k) S → v ∉ S → (∀ z ∈ a, ‖z‖ = 1) → IsInvariantRationalUnipotentFromRow (m + 1) w → Sat v w a →
    gv v g = 1 → ‖co 1 0 w (g * finitePlaceEmbedding v x)‖ ≤ localMatrixSize v x ^ c * ‖co 1 0 w g‖ := by
  obtain ⟨c, pb⟩ := converseParameterLists_pb_holds (m + 1)
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  have B := s_converseTheoremPreliminaries_St_base
  refine ⟨(m + 1) * (c + m), fun S v a w g x un hv ua iw sa hg => ?_⟩
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.RankinSelbergHolomorphy.unif_ex v
  obtain ⟨l, ⟨y, κ, hy, hκ, rfl⟩, -⟩ := everyPlace_iwa_holds k v (m + 1) ϖ hϖ x
  obtain ⟨s, H⟩ := s_Rw_St_fac k (m + 1) 1 D v ϖ a hD hϖ (Multiset.prod_ne_zero fun z => by simpa using ua 0 z)
  obtain ⟨h1, h2⟩ := H w S 1 g iw sa hv (base_one hD un) (hg ▸ one_mem _)
  simp only [show (dg 1 : G k (m + 1)) = 1 from Units.ext (by simp [dg]), one_mul] at h1 h2
  rw [map_mul, map_mul, ← mul_assoc, rinv B (sa.2.1 κ hκ), ← mul_assoc, eqv B s_EisensteinSums_St_coC w.continuous iw hg hy, norm_mul, (adelic_analysis_additive_character k).2.1, one_mul,
    comm1 B.cmp hg, h2, norm_mul, GodementJacquet.AdelicHeight.szv_mul_of_mem_KO (B.bas k) (B.cmp k _) v _ _ hκ]
  by_cases e : co 1 0 w g = 0
  · simp [e]
  have q2 := (numberFieldPlaces_residueCard_holds k).1 v
  have q1 : 1 ≤ q v := by linarith
  have b1 := pb (q v) a s q2 (fun z hz => by rw [ua z hz]; exact ⟨inv_le_one_of_one_le₀ q1, q1⟩) (h1 e).1 (h1 e).2 l
  have b2 : ∀ i, q v ^ (l i).natAbs ≤ localMatrixSize v (y * dg fun j => ϖ ^ l j) := fun i => by
    have nz := Proofs₂.LocalLevelBoundWhittakerSum.nz B.bas hϖ
    rw [← _root_.zpow_natCast, Int.natCast_natAbs]
    rcases abs_choice (l i) with h | h <;> rw [h]
    · refine le_trans (le_of_eq ?_) (norm_inv_entry_le_localMatrixSize₂ v _ i i)
      rw [← neg_neg (l i), ← nz, _root_.zpow_neg]
      change _ = ‖(diagonal _ * (y⁻¹).val : Matrix _ _ _) i i‖
      rw [diagonal_mul, (((B.mat _ _).zs 0).2.2 y ⟨hy, by simp⟩).1 i i le_rfl, if_pos rfl, mul_one]
    · refine le_trans (le_of_eq ?_) (norm_entry_le_localMatrixSize₂ v _ i i)
      change _ = ‖(y.val * diagonal _ : Matrix _ _ _) i i‖
      rw [mul_diagonal, hy i i le_rfl, if_pos rfl, one_mul, nz]
  have b3 : q v ^ ∑ j, (l j).natAbs ≤ localMatrixSize v (y * dg fun j => ϖ ^ l j) ^ (m + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => b2 i).trans (by simp)
  have b4 : (√(q v) ^ twoRhoPairing l)⁻¹ ≤ q v ^ (m * ∑ j, (l j).natAbs) := by
    rw [← _root_.zpow_neg]
    refine (zpow_le_zpow_right₀ (Real.one_le_sqrt.2 q1) (n := (m * ∑ j, (l j).natAbs : ℕ)) ?_).trans (by
      rw [_root_.zpow_natCast]; gcongr; exact Real.sqrt_le_self_iff.2 (.inr q1))
    rw [twoRhoPairing, ← Finset.sum_neg_distrib]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ?_
    rw [abs_mul]; gcongr; rw [abs_le]; omega
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_div, norm_zpow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  refine (mul_le_mul b1 b4 (by positivity) (by positivity)).trans ?_
  rw [← pow_add, ← add_mul, pow_mul', pow_mul]; gcongr

variable (k)
theorem s_all (li : St_lie k) (nb : SobolevNormRules k) : St_all k := by
  intro m S D N b₀ hD un hN
  have A := adelicAnalysis_aux_three_holds k (m + 1)
  have R := smooth_vectors_aux_one k (m + 1)
  obtain ⟨c, off⟩ := off_one (k := k) m
  obtain ⟨b, C, mk⟩ := make m S hD
  refine ⟨c + 2 * b + 2 * b₀, |C| * (∏ v ∈ S, ‖pv v N.val‖⁻¹ * q v ^ 2) ^ b, fun η α t Ω A₀ w uα iw ⟨_, sw, bx, lv⟩ nw Ω0 dom g => ?_⟩
  obtain ⟨y, y1, y2⟩ := A.ex 1 (fun v => if v ∈ S then gv v g else 1) (S.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
  have oy : IsTrivialOffPlaces S y := ⟨y1, fun v hv => by simp [y2, show v ∉ S from hv]⟩
  have i1 : ∀ T : Finset (Pl k), Disjoint T S → ∀ x, glInfiniteComponent x = glInfiniteComponent g → (∀ v ∈ S, gv v x = gv v g) → (∀ v ∉ S, v ∉ T → gv v x ∈ KO v _) →
      ‖co 1 0 w x‖ ≤ (∏ v ∈ T, localMatrixSize v (gv v x)) ^ c * ‖co 1 0 w (y * jE (glInfiniteComponent g))‖ := fun T => by
    induction T using Finset.induction with
    | empty =>
      intro _ x h1 h2 h3
      rw [← mul_inv_cancel_left (y * jE (glInfiniteComponent g)) x, rinv s_converseTheoremPreliminaries_St_base (fix_all w.continuous (fun v hv => (iw.2.2 v hv).2.1) (by simp [y1, h1, (A.jE _).1])
        (fun v hv => by simpa [y2, hv, (A.jE _).2] using h3 v hv) fun v hv => by simp [y2, hv, h2, (A.jE _).2])]
      simp
    | insert u T hu ih =>
      intro d x h1 h2 h3
      rw [Finset.disjoint_insert_left] at d
      have e : ∀ v ≠ u, gv v (x * (finitePlaceEmbedding u (gv u x))⁻¹) = gv v x := fun v h => by simp [(A.jF u _).2.2 v h]
      have e' : gv u (x * (finitePlaceEmbedding u (gv u x))⁻¹) = 1 := by simp [(A.jF u _).2.1]
      have := off S u _ w _ (gv u x) un d.1 (uα u d.1) iw.1.1 (iw.2.2 u d.1) e'
      rw [inv_mul_cancel_right] at this
      rw [Finset.prod_insert hu, mul_pow, mul_assoc, ← Finset.prod_congr rfl fun v hv => congrArg (localMatrixSize v) (e v fun h => hu (h ▸ hv))]
      refine this.trans (mul_le_mul_of_nonneg_left (ih d.2 _ (by simp [h1, (A.jF u _).1]) (fun v hv => (e v fun h => d.1 (h ▸ hv)).trans (h2 v hv)) fun v hv hT => ?_)
        (pow_nonneg (zero_le_one.trans (one_le_localMatrixSize ..)) _))
      by_cases h : v = u
      · subst h; exact e' ▸ one_mem _
      · exact e v h ▸ h3 v hv (by simp [h, hT])
  replace i1 := i1 ((eventually_cofinite.1 (A.ae g)).toFinset \ S) Finset.sdiff_disjoint g rfl (fun _ _ => rfl) fun v hv h => by simpa [hv] using h
  have q1 : ∀ v : Pl k, 1 < q v := fun v => by linarith [(numberFieldPlaces_residueCard_holds k).1 v]
  have hz : ∀ v : Pl k, ∃ z : v.adicCompletion k, localMatrixSize v (gv v g) < ‖z‖ ∧ ‖z‖ ≤ q v * localMatrixSize v (gv v g) := fun v => by
    obtain ⟨ϖ, hϖ⟩ := Proofs₂.RankinSelbergHolomorphy.unif_ex v
    obtain ⟨j, h⟩ := exists_mem_Ico_zpow (zero_lt_one.trans_le (one_le_localMatrixSize v (gv v g))) (q1 v)
    have := q1 v
    refine ⟨(ϖ ^ (-(j + 1))).val, ?_⟩
    rw [Proofs₂.LocalLevelBoundWhittakerSum.nz adelic_analysis_basis_statement hϖ, neg_neg]
    exact ⟨h.2, by rw [zpow_add_one₀ (by positivity), mul_comm]; gcongr; exact h.1⟩
  choose z hz using hz
  have z1 := fun v : Pl k => (one_le_localMatrixSize v _).trans_lt (hz v).1
  have z0 := fun v => zero_lt_one.trans (z1 v)
  have Ty : RightTranslationOperator₂ y ∈ Tr S (m + 1) := Algebra.subset_adjoin ⟨y, oy, rfl⟩
  have iE : In η S α (RightTranslationOperator₂ (jE (glInfiniteComponent g)) w) := ((smooth_vectors_aux_two k _ η S ∅ α 1 fun v hv => (iw.2.2 v hv).1).2 w).1 _ (fun v _ => (A.jE _).2 v) iw
  have sE := (li.sm _ w sw).2.1 (glInfiniteComponent g)
  have n1 : ∀ v, ‖pv v N.val * pv v t.val‖ ≤ 1 := fun v => by rw [norm_mul]; exact mul_le_one₀ (hN.2.1 v) (norm_nonneg _) (bx.2 v)
  obtain ⟨T, hT, nT, no, e⟩ := mk (fun v => pv v N.val * pv v t.val / z v ^ 2) _ (Tr.invq Ty iE.1.1) fun v hv => ⟨by
      simp [(N.isUnit.map (pv v)).ne_zero, (t.isUnit.map (pv v)).ne_zero, norm_pos_iff.1 (z0 v)],
    by rw [norm_div, norm_pow, div_lt_one (pow_pos (z0 v) _)]; nlinarith [n1 v, z1 v], fun κ hκ x => by
      have := (conjugation_law (gv v g) (by
        rw [norm_div, norm_pow, mul_div_left_comm]
        exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (pow_pos (z0 v) _)).2 (pow_le_pow_left₀ (zero_le_one.trans (one_le_localMatrixSize ..)) (hz v).1.le 2))) (n1 v) hκ).1
      have := lv ((y * jE (glInfiniteComponent g))⁻¹ * finitePlaceEmbedding v κ * (y * jE (glInfiniteComponent g))⁻¹⁻¹) (x * y * jE (glInfiniteComponent g)) (by simp [(A.jF v _).1]) fun u => by
        rw [conj_jFin₂]
        by_cases h : u = v
        · subst h
          simp only [(A.jF u _).2.1, map_inv, map_mul, y2, hv, (A.jE _).2, if_true, mul_one, inv_inv]
          refine ⟨this.1, fun a b => (this.2 a b).trans ?_⟩
          rw [norm_mul]; gcongr; split_ifs; exacts [le_rfl, bx.2 u]
        · rw [(A.jF v _).2.2 u h]; exact ⟨one_mem _, fun a b => by simp; positivity⟩
      simpa [R.app, mul_assoc] using this⟩
  have TT := mul_mem hT Ty
  have nE := (nb.mono _ _ b₀ _ 0 _ _ _ (nb.mv _ _ _ _ _ (glInfiniteComponent g) sw norm_one.le (.inr rfl) (nb.inv _ _ t _ w sw bx nw)) le_rfl le_rfl (by simp)).2
  have wm : ∀ L, wd L ((T * RightTranslationOperator₂ y) (RightTranslationOperator₂ (jE (glInfiniteComponent g)) w)) = (T * RightTranslationOperator₂ y) (wd L (RightTranslationOperator₂ (jE (glInfiniteComponent g)) w)) := fun L => by
    induction L with
    | nil => rfl
    | cons X L ih => exact (congrArg (der X) ih).trans (li.map _ _ _ X (Tr.sm TT) (DerivativeWords.smooth_wd li sE L))
  have i2 := dom _ (‖T‖ * _) ⟨Tr.in TT iE, no, Tr.lev TT (exists_level_rightTranslate_of_level _ (lv.ex (TestVectorModel.univ hN) bx.2))⟩ (R.sm _ _ (Tr.sm TT) sE).1 fun L h1 h2 =>
    wm _ ▸ T.le_opNorm_of_le ((R.nrm y _).trans_le (mul_zero (1 : EE k) ▸ nE L h1 h2))
  rw [ContinuousLinearMap.mul_apply, e 1 fun _ _ => map_one _, ← ContinuousLinearMap.mul_apply, ← R.mul.2,
    show co 1 0 (RightTranslationOperator₂ _ w) 1 = _ from (s_Rw_St_co1 k _ 1).rt 0 w _ 1, one_mul] at i2
  have h1 := ((s_GodementJacquet_St_ht k _).one g).1
  have c1 : 1 ≤ Real.exp (-ln t) := by simpa using prod_box bx ∅
  have A0 := DerivativeWords.nonneg_of_sobolevBound nw
  have i3 : ∏ v ∈ S, ‖pv v N.val * pv v t.val / z v ^ 2‖⁻¹ ≤ (∏ v ∈ S, ‖pv v N.val‖⁻¹ * q v ^ 2) * (Real.exp (-ln t) * hh g) ^ 2 := by
    refine (Finset.prod_le_prod₀ (g := fun v => ‖pv v N.val‖⁻¹ * q v ^ 2 * (‖pv v t.val‖⁻¹ * localMatrixSize v (gv v g) ^ 2)) (fun _ _ => by positivity) fun v _ => ?_).trans ?_
    · rw [norm_div, inv_div, norm_mul, norm_pow, div_eq_inv_mul, mul_inv, mul_mul_mul_comm, ← mul_pow]; gcongr; exact (hz v).2
    · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (f := fun v => ‖pv v t.val‖⁻¹), Finset.prod_pow, mul_pow]
      have := Finset.prod_nonneg (s := S) fun v _ => zero_le_one.trans (one_le_localMatrixSize v (gv v g))
      gcongr
      exacts [(prod_box bx S).trans (by nlinarith), (prod_localMatrixSize_le_height g S).1]
  have n0 : 0 ≤ nm (glInfiniteComponent g) := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have := Finset.prod_nonneg (s := (eventually_cofinite.1 (A.ae g)).toFinset \ S) fun v _ => zero_le_one.trans (one_le_localMatrixSize v (gv v g))
  calc _ ≤ (Real.exp (-ln t) * hh g) ^ c * (Ω * (|C| * ((∏ v ∈ S, ‖pv v N.val‖⁻¹ * q v ^ 2) * (Real.exp (-ln t) * hh g) ^ 2) ^ b *
        (hh g ^ (2 * b₀) * (Real.exp (-ln t) ^ (2 * b₀) * A₀)))) := by
        refine i1.trans (mul_le_mul (pow_le_pow_left₀ this ((prod_localMatrixSize_le_height g _).1.trans (by nlinarith)) _) (i2.trans ?_) (norm_nonneg _) (by positivity))
        gcongr
        · exact nT.trans (by gcongr; exact le_abs_self C)
        · exact (prod_localMatrixSize_le_height g ∅).2
        · omega
    _ = _ := by ring

end GeneralLinearForms.Growth.WhittakerTestVectors
