import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.FiniteSumsOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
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
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS (KlS)

omit [AdeleTopologyProperties k] in
theorem up_kl {v : Pl k} {t} {κ} (h : κ ∈ PrincipalCongruenceSubgroup₉ v m t) : up m.le_succ κ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t := by
  refine ⟨Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v κ h.1, fun a b => ?_⟩
  rw [Matrix.sub_apply, ((reductionTheory_matrix_holds _ _).up m m.le_succ κ).2.2.2.2 a b]
  split_ifs with e e'
  · simpa [one_apply, Fin.ext_iff] using h.2 ⟨a, e.1⟩ ⟨b, e.2⟩
  all_goals simp [one_apply, e']

omit [AdeleTopologyProperties k] in
theorem psi_conj_diagonal_eq_one {v : Pl k} {D : (Ad k)ˣ} (hD : IsDif D) (m : ℕ) (h : n ≤ m + 1) {y : GL (Fin n) (v.adicCompletion k)} (hy : y ∈ KO v n) {d : GL (Fin n) _}
    (e : d = dg fun i => Units.map (pv v).toMonoidHom D ^ (m - i.val)) : psi (ev v (sup 0 (d * y * d⁻¹))) = 1 := by
  have B := adelic_analysis_basis_statement k
  have ns := fun f : Fin n → _ => Proofs₂.TorusLaurentExpansion.norm_sum_le_adicCompletion₂ B v Finset.univ f zero_le_one
  have := (hD.2.2 v (sup 0 y)).2 (ns _ fun a _ => ns _ fun b _ => by
    split_ifs; exacts [(((adelicAnalysis_aux_three_holds k n).ko v y).1 hy a b).1, by simp]) 1 (by simp)
  rw [← this, show sup 0 (d * y * d⁻¹) = pv v D.val * sup 0 y from ?_]
  · refine congrArg psi (B.ext _ _ (by simp [(B.ev v _).1]) fun w => ?_)
    by_cases e : w = v
    · subst e; simp [(B.ev w _).2.1]
    · simp [(B.ev v _).2.2 w e]
  simp only [sup, Finset.mul_sum, e, Proofs₂.TorusLaurentExpansion.diagonal_conj_apply₄]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [show m - a.val = m - b.val + 1 by omega, pow_succ', Units.val_mul, mul_right_comm, Units.mul_inv_cancel_right]; rfl
  · simp

omit [AdeleTopologyProperties k] in
theorem small (v : Pl k) {r : ℝ} (h : 0 < r) : ∃ x : v.adicCompletion k, 0 < ‖x‖ ∧ ‖x‖ < r := by
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.RankinSelbergHolomorphy.unif_ex v
  obtain ⟨a, b⟩ := Proofs₂.SchwartzBruhatInvariance.norm_unif (adelic_analysis_basis_statement k) hϖ
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h a
  exact ⟨ϖ.val ^ j, by rw [norm_pow]; positivity, by rwa [norm_pow]⟩

omit [AdeleTopologyProperties k] in
theorem placesOver_self (S : Set (Pl k)) : placesOver₉ k S = S := Set.ext fun w => iff_of_eq (congrArg (· ∈ S) (HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)))

theorem exists_normalising_operator (m : ℕ) (v : Pl k) {D} (hD : IsDif D) : ∃ (b : ℕ) (C : ℝ), ∀ (t : v.adicCompletion k) (φ : AdelicBoundedContinuous k (m + 1)), t ≠ 0 → ‖t‖ < 1 → IsInvariantRationalUnipotentFromRow (m + 1) φ →
    HasLevelAlong v (finitePlaceEmbedding v) t φ → ∃ T ∈ Tr {v} (m + 1), ‖T‖ ≤ C * ‖t‖⁻¹ ^ b ∧ Nor D v (T φ) ∧ ∀ g, gv v g = 1 → co 1 0 (T φ) g = co 1 0 φ g := by
  have B := s_converseTheoremPreliminaries_St_base
  have A := adelicAnalysis_aux_three_holds k (m + 1)
  have lj := s_LocalZetaFunction_levelIffLocalLevel k v (m + 1)
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 k (m + 1) 1).clm 0
  obtain ⟨d, hd⟩ : ∃ d : GL (Fin m) _, d = dg fun i => Units.map (pv v).toMonoidHom D ^ (m - i.val) := ⟨_, rfl⟩
  have ed : gv v (dd m D) = up m.le_succ d := by rw [gv_dd_eq_dg_pow, up_pow, hd]
  have z1 : 1 ≤ localMatrixSize v d ^ 2 := one_le_pow₀ (le_max_left ..)
  obtain ⟨τ, τ0, hτ⟩ := small v (r := (localMatrixSize v d ^ 2 + ‖pv v D.val‖)⁻¹) (by positivity)
  rw [← mul_one (_⁻¹), lt_inv_mul_iff₀ (by positivity), add_mul] at hτ
  have τ1 : localMatrixSize v d ^ 2 * ‖τ‖ ≤ 1 := by nlinarith [norm_nonneg (pv v D.val)]
  have τ2 : ‖τ‖ ≤ 1 := by nlinarith
  obtain ⟨e, e0, kf⟩ := s_Rk_St_kf m
  obtain ⟨X, Xι, Xc, Xθ⟩ := trivial_extension_datum_exists k
  obtain ⟨b, C, ix⟩ := index v m
  refine ⟨e * b, C * (‖τ‖ ^ e * ‖τ‖)⁻¹ ^ b, fun t φ t0 t1 iφ lφ => ?_⟩
  have n1 : ‖t * τ‖ ≤ ‖t‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) τ2
  have m0 := mul_ne_zero t0 (norm_pos_iff.1 τ0)
  obtain ⟨M, hM, eM⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v _ m0 (n1.trans t1.le)
  have Xj : ∀ g, X.j m.le_succ g = up m.le_succ g := fun g => by rw [Ext.j, Xι]; rfl
  have Xu : ∀ M, X.ιu M = M := fun g => by rw [Ext.ιu, Xι]; rfl
  obtain ⟨T, ⟨J, _, y, c, rfl, mass, hy⟩, H⟩ := kf k k m (m + 1) X m.le_succ {v} M D le_rfl m.lt_succ_self hD (by simpa using hM)
    (fun w hw => by obtain rfl := Finset.mem_singleton.1 hw; exact eM ▸ n1.trans_lt t1) (by
      simp only [placesOver_self, Finset.coe_singleton, Xι, Xθ, Set.mem_singleton_iff, forall_eq, map_one, one_mul, RingHom.id_apply, Units.val_mul, map_mul, eM, norm_mul, mul_assoc]
      exact mul_le_one₀ t1.le (by positivity) (by nlinarith))
  have TT : ∑ j, c j • RightTranslationOperator₂ (y j) ∈ Tr {v} (m + 1) := sum_mem fun j _ => SMulMemClass.smul_mem _ (Algebra.subset_adjoin ⟨_, ⟨(hy j).1, by simpa [placesOver_self] using (hy j).2.1⟩, rfl⟩)
  have r1 : ∀ y : G k (m + 1), ‖RightTranslationOperator₂ y‖ ≤ 1 := fun y => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by simp [(smooth_vectors_aux_one k _).nrm]
  have T1 : ‖∑ j, c j • RightTranslationOperator₂ (y j)‖ ≤ 1 := (norm_sum_le_of_le _ fun j _ => (norm_smul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (r1 _))).trans mass
  generalize ∑ j, c j • RightTranslationOperator₂ (y j) = T at H TT T1
  simp only [SmoothVectors₃.Off, placesOver_self, Xj, Xu, Xc, lj, eM, Finset.coe_singleton, Set.mem_singleton_iff, forall_eq, Units.val_pow_eq_pow_val, map_pow] at H
  obtain ⟨lT, one, sup⟩ := H φ iφ fun κ hκ => lφ κ ⟨hκ.1, fun a b => (hκ.2 a b).trans n1⟩
  have p1 : ‖(t * τ) ^ e‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (n1.trans t1.le)
  specialize ix ((t * τ) ^ e * τ) (mul_ne_zero (pow_ne_zero _ m0) (norm_pos_iff.1 τ0)) (by rw [norm_mul]; exact mul_le_one₀ p1 τ0.le τ2)
  generalize hU : (KlS _ _ v ((t * τ) ^ e * τ)).subgroupOf (KO v m) = U at ix
  have : Finite (KO v m ⧸ U) := not_infinite_iff_finite.1 fun _ => by
    obtain ⟨N, hN⟩ := exists_nat_gt (C * ‖(t * τ) ^ e * τ‖⁻¹ ^ b)
    obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq (KO v m ⧸ U) N
    exact hN.not_ge (ix s)
  have := Fintype.ofFinite (KO v m ⧸ U)
  let h : KO v m →* G k (m + 1) := ((finitePlaceEmbedding v).comp (up m.le_succ)).comp ((MulAut.conj d).toMonoidHom.comp (KO v m).subtype)
  have eh : ∀ κ, h κ = finitePlaceEmbedding v (up m.le_succ (d * κ * d⁻¹)) := fun _ => rfl
  have out : ∀ (κ : KO v m) g, T φ (g * h (κ : KO v m ⧸ U).out) = T φ (g * h κ) := fun κ g => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U κ
    rw [e, map_mul h, ← mul_assoc]
    exact lT _ (up_kl (conjugation_law d (by rw [norm_mul, mul_left_comm]; exact mul_le_of_le_one_right (norm_nonneg _) τ1) p1 (hU.ge u.2)).2) _
  have iT := Tr.invq TT iφ
  have key : ∀ x, (∀ g, gv v g = 1 → L (T φ) (g * finitePlaceEmbedding v (up m.le_succ x)) = 0) ∨ ∃ u, Uni u ∧ d⁻¹ * (u⁻¹ * x) * d ∈ KO v m ∧
      ∀ g, gv v g = 1 → L (T φ) (g * finitePlaceEmbedding v (up m.le_succ x)) = psi (ev v (SymmetricFunctions.sup 0 u)) * L φ g := fun x => by
    have A' := adelicAnalysis_aux_three_holds k m
    simp only [hL]
    refine (sup (finitePlaceEmbedding v x) (A'.jF v x).1 (A'.jF v x).2.2 ((B.mat _ _).z0 _).2.2.2.2.1).imp (fun z g hg => ?_) fun ⟨u, σ, hu, hσ, e, z⟩ => ?_
    · rw [comm1 B.cmp hg, ← adelicBlockEmbed_localEmbed B.cmp]; exact z g hg
    have e' : x = gv v u * gv v σ := by rw [← map_mul, ← e, (A'.jF v x).2.1]
    have hu' : Uni (gv v u) := (((B.mat _ _).map _ (pv v)).2.2.2 u).2.2.2 0 ⟨hu, by simp⟩ |>.1
    refine ⟨gv v u, hu', (conjugation_law d (t := 1) (t' := pv v M.val) (by rw [eM, norm_mul, mul_left_comm, norm_one]; exact mul_le_one₀ t1.le (by positivity) τ1) (by simp)
      (by rw [e', inv_mul_cancel_left]; exact hσ.2.2 v)).1.1, fun g hg => ?_⟩
    rw [e', map_mul, map_mul, ← mul_assoc, Proofs₂.LocalLevelBoundColumnInvariance.eqv B s_EisensteinSums_St_coC (T φ).continuous iT hg (Proofs₂.LocalLevelBoundColumnInvariance.uni_up B hu'),
      ((B.mat _ _).up m _ _).2.2.2.1, map_one, one_mul, comm1 B.cmp hg, ← adelicBlockEmbed_localEmbed B.cmp, ← z g hg]
    congr 4
    refine A'.ext _ _ ((A'.jF v _).1.trans (Units.ext (by simpa [sub_eq_zero] using hσ.1)).symm) fun w => ?_
    by_cases e : w = v
    · subst e; exact (A'.jF w _).2.1
    · rw [(A'.jF v _).2.2 w e, hσ.2.1 w e]
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.univ.filter fun x : KO v m ⧸ U => ∀ g, gv v g = 1 → L (T φ) (g * h x.out) = L φ g := ⟨_, rfl⟩
  have s0 : 1 ≤ s.card := Finset.card_pos.2 ⟨(1 : KO v m), by
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, hL, ← (B.co1 k _ 1).rt 0 _ (h _), out, map_one, mul_one]; exact one⟩
  have ap : ∀ g, L ((((s.card : ℂ)⁻¹ • ∑ x : KO v m ⧸ U, RightTranslationOperator₂ (h x.out)) * T) φ) g = (s.card : ℂ)⁻¹ * ∑ x : KO v m ⧸ U, L (T φ) (g * h x.out) := fun g => by
    simp [hL, ← (B.co1 k _ 1).rt 0 _ (h _)]; exact .inl rfl
  refine ⟨((s.card : ℂ)⁻¹ • ∑ x : KO v m ⧸ U, RightTranslationOperator₂ (h x.out)) * T, mul_mem (SMulMemClass.smul_mem _ (sum_mem fun x _ =>
    Algebra.subset_adjoin ⟨_, localEmbedding_supported_singleton B.cmp v _, rfl⟩)) TT, ?_, ⟨fun κ hκ g => ?_, fun g x hg ne => ?_⟩, fun g hg => ?_⟩
  · refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) T1).trans ((norm_smul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((norm_sum_le_of_le _ fun x _ => r1 _).trans ?_))))
    · rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast s0)
    · rw [Finset.sum_const, nsmul_one]; refine (ix _).trans_eq ?_
      simp only [norm_mul, norm_pow, mul_pow, mul_inv, pow_mul, inv_pow]; ring
  · rw [conj_jFin₂, ed, ← map_inv, ← map_mul, ← map_mul, ← eh ⟨κ, hκ⟩]
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sum, Finset.sum_apply, (smooth_vectors_aux_one k _).app]
    refine congrArg _ (Fintype.sum_equiv (MulAction.toPerm (⟨κ, hκ⟩ : KO v m)) _ _ fun x => ?_)
    rw [mul_assoc, ← map_mul, ← out]; exact congrArg (fun z : KO v m ⧸ U => T φ (g * h z.out)) (MulAction.Quotient.mk_smul_out U (⟨κ, hκ⟩ : KO v m) x)
  · rw [← hL, ap] at ne
    obtain ⟨y, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ne)
    obtain z | ⟨u, hu, ko, -⟩ := key (x * (d * y.out * d⁻¹))
    · exact (ne (by simpa [eh, mul_assoc] using z (g * (finitePlaceEmbedding v (up m.le_succ x))⁻¹) (by simp [hg, (A.jF v _).2.1]))).elim
    · exact ⟨u, hu, _, mul_mem ko (inv_mem y.out.2), by rw [ed, ← map_inv, ← map_mul, ← map_mul, ← map_mul]; congr 1; group⟩
  · rw [← hL, ← hL, ap, ← Finset.sum_subset s.subset_univ fun x _ hx => ?_, Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 (hs.le hx)).2 g hg,
      Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by omega))]
    obtain z | ⟨u, hu, ko, z⟩ := key (d * x.out * d⁻¹)
    · exact z g hg
    refine (hx (hs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun g hg => ?_⟩)).elim
    have := psi_conj_diagonal_eq_one hD m m.le_succ (mul_mem x.out.2 (inv_mem ko)) hd
    rw [eh, z g hg, show psi _ = 1 by rw [← this]; congr 3; group, one_mul]

theorem make (m : ℕ) (S : Finset (Pl k)) {D} (hD : IsDif D) : ∃ (b : ℕ) (C : ℝ), ∀ (t : ∀ v : Pl k, v.adicCompletion k) (φ : AdelicBoundedContinuous k (m + 1)), IsInvariantRationalUnipotentFromRow (m + 1) φ →
    (∀ v ∈ S, t v ≠ 0 ∧ ‖t v‖ < 1 ∧ HasLevelAlong v (finitePlaceEmbedding v) (t v) φ) → ∃ T ∈ Tr S (m + 1), ‖T‖ ≤ C * (∏ v ∈ S, ‖t v‖⁻¹) ^ b ∧ (∀ v ∈ S, Nor D v (T φ)) ∧
      ∀ g, Ofs S g → co 1 0 (T φ) g = co 1 0 φ g := by
  induction S using Finset.induction with
  | empty => exact ⟨0, 1, fun t φ _ _ => ⟨1, one_mem _, ContinuousLinearMap.norm_id_le.trans (by simp), by simp, fun _ _ => rfl⟩⟩
  | insert v S hv ih =>
    obtain ⟨b, C, ih⟩ := ih
    obtain ⟨b', C', H⟩ := exists_normalising_operator m v hD
    refine ⟨b + b', |C'| * |C|, fun t φ iφ h => ?_⟩
    obtain ⟨⟨h0, h1, h2⟩, h⟩ := (Finset.forall_mem_insert ..).1 h
    obtain ⟨T, hT, n, no, e⟩ := ih t φ iφ h
    obtain ⟨T', hT', n', no', e'⟩ := H (t v) (T φ) h0 h1 (Tr.invq hT iφ) fun κ hκ =>
      Tr.fix hT (fun w hw => ((adelicAnalysis_aux_three_holds k _).jF v _).2.2 w fun e => hv (e ▸ hw)) (h2 κ hκ)
    have mo : ∀ S' ⊆ insert v S, Tr S' (m + 1) ≤ Tr (insert v S) (m + 1) := fun S' s =>
      Algebra.adjoin_mono (Set.image_mono fun y hy => ⟨hy.1, fun w hw => hy.2 w fun h => hw (s h)⟩)
    refine ⟨T' * T, mul_mem (mo _ (by simp) hT') (mo _ (by simp) hT), ?_, (Finset.forall_mem_insert ..).2 ⟨no', fun w hw =>
      Tr.norCondition_map_of_mem_translateSums hT' (by rintro h; exact hv (Finset.mem_singleton.1 h ▸ hw)) (no w hw)⟩, fun g hg => (e' g (hg v (by simp))).trans (e g fun w hw => hg w (by simp [hw]))⟩
    have a1 : 1 ≤ ‖t v‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 h0)).2 h1.le
    have a2 : 1 ≤ ∏ v ∈ S, ‖t v‖⁻¹ := Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w hw =>
      (one_le_inv₀ (norm_pos_iff.2 (h w hw).1)).2 (h w hw).2.1.le
    rw [Finset.prod_insert hv, mul_pow, mul_mul_mul_comm]
    refine (norm_mul_le ..).trans (mul_le_mul (n'.trans ?_) (n.trans ?_) (norm_nonneg _) (by positivity))
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ a1 le_add_self) (pow_nonneg (zero_le_one.trans a1) _) (abs_nonneg _)
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ a2 le_self_add) (pow_nonneg (zero_le_one.trans a2) _) (abs_nonneg _)

end GeneralLinearForms.Growth
