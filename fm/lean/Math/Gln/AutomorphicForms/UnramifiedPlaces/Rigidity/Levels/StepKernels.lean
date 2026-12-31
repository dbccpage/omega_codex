import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Levels.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.Arcs (Bump zInf intAt muAt)
variable {n r : ℕ}
namespace Levels

theorem psi_ev (v : Pl ℚ) (y : v.adicCompletion ℚ) : psi (RankinSelbergDefinitions.ev v y) = 1 ↔ ‖y‖ ≤ 1 := by
  obtain ⟨a, -, -, b, c⟩ := adelic_analysis_additive_character ℚ
  have B := adelic_analysis_basis_statement ℚ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ξ, hξ, -⟩ := (adelic_analysis_strong_approximation ℚ).1 (RankinSelbergDefinitions.ev v y)
    have h1 := c _ hξ.2
    rw [a, b, h, map_add, (B.alg ξ).1, (B.ev v y).1, add_zero, ee, GeneralLinearForms.Proofs₂.QuadraticExtensionData.trace_mixedEmbedding₂, Algebra.trace_self_apply, one_mul, eq_comm,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨j, hj⟩ := h1
    have e : ξ = j := by
      rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero] at hj
      exact_mod_cast hj
    have h2 := ((B.alg ξ).2.2.2 ⟨j, by simp [e]⟩) v
    have h3 := hξ.2 v
    rw [map_add, (B.ev v y).2.1] at h3
    simpa using sub_le one_pos (by simpa using h3) (y := pv v (algebraMap ℚ (Ad ℚ) ξ)) (x := pv v (algebraMap ℚ (Ad ℚ) ξ) + y) (by simpa using h2)
  · rw [c _ fun w => ?_, (B.ev v y).1, ee]
    · simp
    · by_cases e : w = v
      · subst e; rwa [(B.ev w y).2.1]
      · rw [(B.ev v y).2.2 w e]; simp

theorem dual (v : Pl ℚ) (y : v.adicCompletion ℚ) : (∀ x, ‖x‖ ≤ 1 → psi (RankinSelbergDefinitions.ev v (y * x)) = 1) ↔ ‖y‖ ≤ 1 := by
  simp only [psi_ev]
  refine ⟨fun h => by simpa only [mul_one] using h 1 norm_one.le, fun h x hx => ?_⟩
  rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) hx

theorem mul_ev (v : Pl ℚ) (a : Ad ℚ) (y : v.adicCompletion ℚ) : a * RankinSelbergDefinitions.ev v y = RankinSelbergDefinitions.ev v (pv v a * y) := by
  have B := adelic_analysis_basis_statement ℚ
  refine B.ext _ _ (by rw [map_mul, (B.ev v _).1, (B.ev v _).1, mul_zero]) fun w => ?_
  by_cases e : w = v
  · subst e; rw [map_mul, (B.ev w _).2.1, (B.ev w _).2.1]
  · rw [map_mul, (B.ev v _).2.2 w e, (B.ev v _).2.2 w e, mul_zero]

theorem un (S : Set (Pl ℚ)) : IsUnramifiedCharacterOff (1 : ℚ) S := by
  refine ⟨one_ne_zero, fun D hD u _ => ?_⟩
  have h1 : ‖pv u D.val‖ ≤ 1 := by
    have := (hD.2.2 u 1).2 norm_one.le 1 norm_one.le
    rwa [mul_ev, psi_ev, mul_one, mul_one] at this
  have h2 : ‖pv u D.val‖ * ‖pv u (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, D.mul_inv, map_one, norm_one]
  rw [map_one, map_one, norm_one]
  exact le_antisymm (h2.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (hD.2.1 u))) h1

theorem self (v : Pl ℚ) : RamanujanBound.Change.SelfDual (RamanujanBound.Change.localAdditiveCharacter₂ (1 : ℚ) v) := fun x => by
  rw [← dual]
  refine forall₂_congr fun u _ => ?_
  rw [RamanujanBound.Change.waveAt_apply, RamanujanBound.Change.adeleClassCharacter_apply, map_one, one_mul, Arcs.LocalZetaIntegralTheory.psi_eq, mul_comm]

variable {v : Pl ℚ} {m : ℕ}
theorem one_lt_q (v : Pl ℚ) : 1 < q v := by unfold q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
theorem residueCard_pow_pos (v : Pl ℚ) (m : ℕ) : 0 < q v ^ m := pow_pos (one_pos.trans (one_lt_q v)) m
theorem maximalCompact_eq₃ : KO v n = RamanujanBound.Statement.maximalCompact n v := rfl
theorem maximalCompact_isOpen : IsOpen (KO v n : Set (AdicGeneralLinear v n)) := RamanujanBound.Cusp.Bounded.isOpen_maximalCompact
theorem isCompact_maximalCompact₁₁ : IsCompact (KO v n : Set (AdicGeneralLinear v n)) := RamanujanBound.Cusp.Bounded.isCompact_maximalCompact
theorem norm_entry_le_one_of_mem_maximalCompact₄ : ∀ y ∈ KO v n, ∀ a b, ‖y.val a b‖ ≤ 1 := fun y h a b => (((adelicAnalysis_aux_three_holds ℚ n).ko v y).1 h a b).1
theorem measure_maximalCompact : muAt n v (KO v n) = 1 := Arcs.LocalHaarMeasure.one
theorem princ_eq : princ v n m = cong (KO v n) (fun _ _ => True) (q v ^ m) := by ext x; simp [princ, cong]
theorem lastRowCongruence_eq : lastRowCongruence v n m = cong (KO v n) (fun i _ => i.val + 1 = n) (q v ^ m) := rfl
theorem lastColumnCongruence_eq : lastColumnCongruence v n m = cong (KO v n) (fun _ j => j.val + 1 = n) (q v ^ m) := rfl
theorem princ_mono {m' : ℕ} (h : m ≤ m') : princ v n m' ⊆ princ v n m := fun _ hx =>
  ⟨hx.1, fun i j => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_lt_q v).le h) (norm_nonneg _)).trans (hx.2 i j)⟩
theorem princ_row : princ v n m ⊆ lastRowCongruence v n m := fun _ hx => ⟨hx.1, fun i j _ => hx.2 i j⟩
theorem princ_col : princ v n m ⊆ lastColumnCongruence v n m := fun _ hx => ⟨hx.1, fun i j _ => hx.2 i j⟩
theorem princ_open : IsOpen (princ v n m) := princ_eq ▸ cong_open (residueCard_pow_pos v m) maximalCompact_isOpen _
theorem princ_grp : ∃ K : Subgroup (AdicGeneralLinear v n), ↑K = princ v n m := princ_eq ▸ row_grp (residueCard_pow_pos v m) norm_entry_le_one_of_mem_maximalCompact₄ fun _ => True
theorem one_mem_princ : 1 ∈ princ v n m := ⟨one_mem _, by simp⟩
theorem nhds {U : Set (AdicGeneralLinear v n)} (h : U ∈ 𝓝 1) : ∃ m, princ v n m ⊆ U := by
  simp only [princ_eq]; exact cong_nhds (one_lt_q v) isCompact_maximalCompact₁₁ h

theorem vol_ball (a : v.adicCompletion ℚ) : volume (Metric.closedBall a (q v ^ m)⁻¹) = .ofReal (q v ^ m)⁻¹ := by
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility ℚ 1 v).1
  have h : ‖ϖ.val ^ m‖ = (q v ^ m)⁻¹ := by rw [norm_pow, (((adelic_analysis_basis_statement ℚ).nrm v ϖ.val).2.1 1).1 hϖ]; simp
  have := RamanujanBound.Change.volume_mul (ϖ.val ^ m) (Metric.closedBall (0 : v.adicCompletion ℚ) 1)
  rw [RamanujanBound.Change.volume_ball, mul_one, smul_closedBall' (pow_ne_zero _ ϖ.ne_zero), smul_zero, mul_one, ← ofReal_norm, h] at this
  rw [← this, ← measure_preimage_add volume a]
  simp

theorem vol_row (P : Fin n → Prop) {N : ℕ} (h : Nat.card {i // P i} ≤ N) : 1 ≤ vol (cong (KO v n) (fun i _ => P i) (q v ^ m)) * q v ^ (N * n * m) := by
  rw [mul_comm _ m, pow_mul]
  exact row_vol volume (muAt n v) (one_le_pow₀ (one_lt_q v).le) norm_entry_le_one_of_mem_maximalCompact₄ maximalCompact_isOpen RamanujanBound.Change.volume_ball vol_ball measure_maximalCompact P h

theorem vol_mono {U U' : Set (AdicGeneralLinear v n)} (h : U ⊆ U') (h' : U' ⊆ KO v n) : vol U ≤ vol U' :=
  measureReal_mono h ((measure_mono h').trans_lt (measure_maximalCompact.trans_lt ENNReal.one_lt_top)).ne

theorem grp : ∀ U ∈ [princ v n m, lastRowCongruence v n m, lastColumnCongruence v n m], IsCompact U ∧ IsOpen U ∧ (∃ K : Subgroup (AdicGeneralLinear v n), ↑K = U) ∧ 1 ≤ vol U * q v ^ (n * n * m) := by
  have p := residueCard_pow_pos v m
  have h : 1 ≤ vol (princ v n m) * q v ^ (n * n * m) := princ_eq ▸ vol_row (fun _ => True) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro U (rfl | rfl | rfl)
  · exact ⟨princ_eq ▸ cong_compact p isCompact_maximalCompact₁₁ _, princ_open, princ_grp, h⟩
  · exact ⟨cong_compact p isCompact_maximalCompact₁₁ _, cong_open p maximalCompact_isOpen _, row_grp p norm_entry_le_one_of_mem_maximalCompact₄ _,
      h.trans (mul_le_mul_of_nonneg_right (vol_mono princ_row fun _ hx => hx.1) (residueCard_pow_pos _ _).le)⟩
  · exact ⟨cong_compact p isCompact_maximalCompact₁₁ _, cong_open p maximalCompact_isOpen _, col_grp p norm_entry_le_one_of_mem_maximalCompact₄ _,
      h.trans (mul_le_mul_of_nonneg_right (vol_mono princ_col fun _ hx => hx.1) (residueCard_pow_pos _ _).le)⟩

theorem row : 1 ≤ vol (lastRowCongruence v n m) * q v ^ (n * m) := by
  have := vol_row (v := v) (m := m) (fun i : Fin n => i.val + 1 = n) (N := 1)
    (Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => Subtype.ext (Fin.ext (by have := a.2; have := b.2; omega))⟩)
  rwa [one_mul] at this

theorem eq_jFin {y : G ℚ n} (h : glInfiniteComponent y = 1) (h' : ∀ w ≠ v, gv w y = 1) : y = finitePlaceEmbedding v (gv v y) := by
  have J := (adelicAnalysis_aux_three_holds ℚ n).jF v (gv v y)
  refine (adelicAnalysis_aux_three_holds ℚ n).ext _ _ (h.trans J.1.symm) fun w => ?_
  by_cases e : w = v
  · subst e; exact J.2.1.symm
  · rw [h' w e, J.2.2 w e]

theorem fix_all {f : Fn n} (hf : Continuous f) {T : Finset (Pl ℚ)} (hs : SphOff T f) {y : G ℚ n} (h : glInfiniteComponent y = 1) (hk : ∀ v ∉ T, gv v y ∈ KO v n)
    (hT : ∀ v ∈ T, ∀ g, f (g * finitePlaceEmbedding v (gv v y)) = f g) (g : G ℚ n) : f (g * y) = f g := by
  obtain ⟨o, e⟩ := Steinberg.Base.on_part T y
  rw [← Steinberg.Base.fix_on T f o (fun v hv g => by rw [e v hv]; exact hT v hv g) g,
    ← (adelicAnalysis_aux_three_holds ℚ n).lev (T : Set (Pl ℚ))ᶜ 1 f hf (fun v hv z g hz => ?_) (Steinberg.off T y) (g * (y * _)) ?_]
  · simp [mul_assoc]
  · have := (Steinberg.Base.near_one (ε := 0) (y := Steinberg.off T y)).2 ⟨by simp [Steinberg.Base.infiniteComponent_off, h], fun v => by
      rw [Steinberg.Base.localComponent_off]; split_ifs with c; exacts [one_mem _, hk v c]⟩
    exact ⟨this.1, fun v hv => by rw [Steinberg.Base.localComponent_off, if_pos (by simpa using hv)], this.2.2⟩
  · rw [eq_jFin (v := v) (y := z) (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))) hz.2.1]
    exact hs v hv _ (hz.2.2 v).1 g

theorem lvl {f : Fn n} (hf : Continuous f) : Lvl f ↔ ∃ S m, SphOff S f ∧ ∀ v ∈ S, IsFixedByLocalSet v (princ v n m) f := by
  have B := adelic_analysis_basis_statement ℚ
  constructor
  · rintro ⟨M, hM, h⟩
    have fix v (x : AdicGeneralLinear v n) (hx : x ∈ KO v n) (e : ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv v M.val‖) g : f (g * finitePlaceEmbedding v x) = f g := by
      have J := (adelicAnalysis_aux_three_holds ℚ n).jF v x
      refine h _ g ⟨by simp [J.1], fun _ c => (c trivial).elim, fun w => ?_⟩
      by_cases d : w = v
      · subst d; rw [J.2.1]; exact ⟨hx, e⟩
      · rw [J.2.2 w d]; exact ⟨one_mem _, by simp⟩
    have h2 v : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, M.mul_inv, map_one, norm_one]
    have fin : {v | ¬‖pv v (M⁻¹).val‖ ≤ 1}.Finite := B.ae _
    have key v m (hm : ‖pv v (M⁻¹).val‖ ≤ q v ^ m) : IsFixedByLocalSet v (princ v n m) f := fun x hx => fix v x hx.1 fun a b => by
      refine le_of_mul_le_mul_right ((hx.2 a b).trans ((h2 v).ge.trans ?_)) (residueCard_pow_pos v m)
      exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    obtain ⟨m, hm⟩ := ((eventually_all_finset fin.toFinset).2 fun v _ =>
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_q v)).eventually_ge_atTop ‖pv v (M⁻¹).val‖).exists
    refine ⟨fin.toFinset, m, fun v hv x hx => key v 0 ?_ x ⟨hx, fun a b => ?_⟩, fun v hv => key v m (hm v hv)⟩
    · rw [pow_zero]; exact not_not.1 (mt fin.mem_toFinset.2 hv)
    · refine sub_le (residueCard_pow_pos v 0) (by simpa only [pow_zero, mul_one] using norm_entry_le_one_of_mem_maximalCompact₄ x hx a b) ?_
      rw [one_apply]; split_ifs <;> simp
  · rintro ⟨S, m, hs, h⟩
    obtain ⟨M, hM, hU⟩ := Steinberg.Base.exists_mod S (fun v => princ v n m) fun v _ => princ_open.mem_nhds one_mem_princ
    refine ⟨M, ⟨hM.1, hM.2.1, fun _ c => (c trivial).elim⟩, fun y g hy => ?_⟩
    exact fix_all hf hs (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))) (fun v _ => (hy.2.2 v).1)
      (fun v hv => h v hv _ (hU v hv _ (hy.2.2 v).1 (hy.2.2 v).2)) g

theorem Step.integrable {κ : AdicGeneralLinear v n → ℂ} (h : Step κ) : Integrable κ (muAt n v) := Arcs.CuspClassStability.step_integrable ⟨h.1, h.2⟩

theorem Fx_convolutionAt {κ : AdicGeneralLinear v n → ℂ} {U : Set (AdicGeneralLinear v n)} (h : ∀ k ∈ U, ∀ x, κ (k * x) = κ x) (f : Fn n) : IsFixedByLocalSet v U (convolutionAt v κ f) := fun k hk g => by
  simp only [convolutionAt, Arcs.LocalHaarMeasure.int]
  rw [← integral_mul_left_eq_self (fun x => κ x * f (g * finitePlaceEmbedding v x)) k]
  simp only [h k hk, map_mul, mul_assoc]

theorem step {κ : AdicGeneralLinear v n → ℂ} (h : Step κ) : (∃ m, ∀ f, IsFixedByLocalSet v (princ v n m) (convolutionAt v κ f)) ∧
    ∀ m, ∃ μ : AdicGeneralLinear v n →₀ ℂ, (∀ x ∈ μ.support, κ x ≠ 0) ∧ ∀ W : AdicGeneralLinear v n → ℂ, Fix v (.id _) (princ v n m) W → ∀ g,
      (intAt fun x : AdicGeneralLinear v n => κ x * W (g * x)) = act μ W g := by
  refine ⟨(nhds (Arcs.CuspClassStability.step_left ⟨h.1, h.2⟩)).imp fun m hm => Fx_convolutionAt hm, fun m => ?_⟩
  obtain ⟨K, hK⟩ := princ_grp (v := v) (n := n) (m := m)
  obtain ⟨μ, h1, h2⟩ := step_sum (muAt n v) (Step.integrable h) h.2 K (hK ▸ princ_open)
  exact ⟨μ, h1, fun W hW g => (Arcs.LocalHaarMeasure.int _).trans (h2 W (fun x hx => hW x (hK ▸ hx)) g)⟩

theorem exists_coe_eq_of_isBoundedContinuous {f : Fn n} (h : Bc f) : ∃ φ : AdelicBoundedContinuous ℚ n, ⇑φ = f :=
  let ⟨C, hC⟩ := h.bdd; ⟨.ofNormedAddCommGroup f h.cont C hC, rfl⟩

theorem jFin_val (y : AdicGeneralLinear v n) (a b) : (finitePlaceEmbedding v y : G ℚ n).val a b = (1 : Matrix _ _ _) a b + RankinSelbergDefinitions.ev v (y.val a b - (1 : Matrix _ _ _) a b) := rfl
theorem uni_jFin {y : AdicGeneralLinear v n} (h : Uni y) : Uni (finitePlaceEmbedding v y : G ℚ n) := fun a b e => by
  rw [jFin_val, h a b e, one_apply, one_apply, sub_self]; exact add_eq_left.2 (map_zero (RamanujanBound.Statement.adeleAt v))
theorem sup_jFin (p : ℕ) (y : AdicGeneralLinear v n) : sup p (finitePlaceEmbedding v y : G ℚ n) = RankinSelbergDefinitions.ev v (sup p y) := by
  show _ = RamanujanBound.Statement.adeleAt v _
  simp only [sup, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · have : a ≠ b := fun e => by have := h.2; rw [e] at this; omega
    rw [jFin_val, one_apply_ne this, one_apply_ne this, zero_add, sub_zero]; rfl
  · exact (map_zero _).symm

theorem whittakerFunction_unipotent_mul {f : Fn n} (h : Au f) {y : G ℚ n} (hy : Uni y) (g : G ℚ n) : whittakerFunction f (y * g) = psi (sup 0 y) * whittakerFunction f g := by
  obtain ⟨φ, rfl⟩ := exists_coe_eq_of_isBoundedContinuous h.toBc
  have := (s_Rw_St_co2 ℚ n 1 φ h.inv 0).2.1 y g ⟨hy, fun a b l e => (hy a b (by rw [Fin.le_def]; omega)).trans (if_neg e)⟩
  rwa [map_one, one_mul] at this

theorem wh {f : Fn (r + 1)} {g} (h : Au f) (hg : gv v g = 1) : IsLocalWhittakerFunction v (loc v f g) ∧ ∀ a, Sat v f a → IsSph v a (loc v f g) := by
  have w : IsLocalWhittakerFunction v (loc v f g) := fun y x hy => by
    rw [loc, loc, map_mul, ← mul_assoc, (Steinberg.Base.comm_jFin hg y).eq, mul_assoc, whittakerFunction_unipotent_mul h (uni_jFin hy), sup_jFin]
  refine ⟨w, fun a ha => ?_⟩
  obtain ⟨φ, rfl⟩ := exists_coe_eq_of_isBoundedContinuous h.toBc
  have s := s_Rw_St_co5 ℚ _ 1 φ 0 v a ha
  refine ⟨w, fun x hx y => ?_, fun x ϖ hϖ i hi => ?_⟩
  · simp only [loc, MonoidHom.id_apply, map_mul, ← mul_assoc]; exact s.2.1 x hx _
  · simp only [Steinberg.hk, loc, MonoidHom.id_apply, map_mul, ← mul_assoc]; exact s.2.2 ϖ hϖ i hi _

end Levels

theorem s_local : St_local :=
  ⟨Levels.un, Levels.dual, Levels.self, fun _ _ _ => Levels.grp, fun _ _ _ => Levels.row, fun _ _ _ => Levels.nhds, fun _ _ => Levels.lvl,
    fun _ _ _ => Levels.step, fun _ _ _ _ => Levels.wh⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
