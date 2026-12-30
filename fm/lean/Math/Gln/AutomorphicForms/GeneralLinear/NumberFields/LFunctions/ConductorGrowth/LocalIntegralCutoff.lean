import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.InvariantSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RootExchangeBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
open GeneralLinearForms.ReductionTheory (NK MatApi)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff act)
open GeneralLinearForms.Proofs₂.TestFunctionGauge (uni_inv uni_mul)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm)
section
variable {R : Type} [CommRing R] {m n p M : ℕ}
theorem uni_up (h : p ≤ M) {y : GL (Fin p) R} : Uni (up h y) ↔ Uni y := by
  rw [((reductionTheory_matrix_holds R M).z0 _).1, ((reductionTheory_matrix_holds R p).z0 _).1, ((reductionTheory_matrix_holds R M).up p h y).2.1 0 p.zero_le]
theorem unipotent_conj_diagonal (t : Fin p → Rˣ) {y : GL (Fin p) R} (h : Uni y) : Uni ((dg t)⁻¹ * y * dg t) ∧ Uni (dg t * y * (dg t)⁻¹) :=
  have Q := reductionTheory_matrix_holds R p
  ⟨(Q.dg.2.2.2 0 t y ((Q.z0 y).2.1.1 h)).1, (IntegralEulerProduct.diagonalGL_conj_unipotent Q t y ((Q.z0 y).2.1.1 h)).1⟩
theorem lastRow_unipotent_mul₃ {y : GL (Fin (n + 1)) R} (h : Uni y) (g) : lastRow₄ (y * g) = lastRow₄ g := by
  have Q := reductionTheory_matrix_holds R (n + 1)
  rw [Q.lrow, ((Q.z0 y).2.2.2.2.2.1 n.succ_pos).1 fun a b _ => h a b, ← Q.lrow, one_mul]
theorem conj_diagonal_apply₂ (t : Fin p → Rˣ) (x : GL (Fin p) R) (a b) : (dg t * x * (dg t)⁻¹).val a b = (t a * (t b)⁻¹).val * x.val a b := by
  rw [Units.val_mul, Units.val_mul, TestFunctionGauge.diagonalGL_val₇, TestFunctionGauge.diagonalGL_inv_val₂, mul_diagonal, diagonal_mul, Units.val_mul, mul_right_comm]
theorem upperEmbedding_conj_diagonal (h : n + 1 ≤ m + 1) (u : Rˣ) (x : GL (Fin (n + 1)) R) : up h (dg (fun i => u ^ (n - i.val)) * x * (dg fun i => u ^ (n - i.val))⁻¹) =
    dg (fun i => u ^ (m - i.val)) * up h x * (dg fun i => u ^ (m - i.val))⁻¹ := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [conj_diagonal_apply₂, ((reductionTheory_matrix_holds R _).up _ h _).2.2.2.2]
  split_ifs with e e'
  · rw [show m - a.val = n - a.val + (m - n) by omega, show m - b.val = n - b.val + (m - n) by omega, pow_add, pow_add, mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]
  · simp [e']
  · simp
theorem blk_ap (h : p ≤ M) {z : GL (Fin M) R} (hz : IsUnipotentTrivialColumns₂ p z) (c : GL (Fin p) R) (i j) : (z * up h c).val (i.castLE h) (j.castLE h) = c.val i j := by
  have U := ((reductionTheory_matrix_holds R M).up p h c).2.2.2.2
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (i.castLE h) (fun l _ e => ?_) (by simp), hz.1 _ _ le_rfl, if_pos rfl, one_mul, U, dif_pos ⟨i.2, j.2⟩]
  · rfl
  by_cases d : l.val < p
  · rw [hz.2 _ l d e.symm, zero_mul]
  · rw [U, dif_neg fun f => d f.1, if_neg fun f => d (by rw [f]; exact j.2), mul_zero]
theorem el_cl_block (z : Fin p → R) : el (cl (M := M) p z) = RankinSelbergDefinitions.col p z := by
  refine Units.ext ((onePlus_val (cl_sq le_rfl z)).trans (congrArg (1 + ·) (Matrix.ext fun a b => ?_)))
  simp only [cl_ap, blk, of_apply]
  split_ifs <;> first | omega | rfl
end
variable {k : Type} [Field k] [NumberField k] {m n p M : ℕ}

theorem upperEmbedding_mem_maximalCompact (h : p ≤ M) {v : Pl k} {x} (hx : x ∈ KO v p) : up h x ∈ KO v M := by
  rw [(adelicAnalysis_aux_three_holds k _).ko] at hx ⊢
  intro a b
  rw [Units.inv_eq_val_inv, ← map_inv, ((reductionTheory_matrix_holds _ M).up p h _).2.2.2.2, ((reductionTheory_matrix_holds _ M).up p h _).2.2.2.2]
  split_ifs
  exacts [hx _ _, by simp, by simp]
theorem exists_unipotent_mul_mem_maximalCompact (h : p ≤ M) {v : Pl k} {Y a} (hY : Uni Y) (e : Y * up h a ∈ KO v M) : ∃ y, Uni y ∧ y * a ∈ KO v p := by
  have Q := reductionTheory_matrix_holds (v.adicCompletion k) M
  obtain ⟨z, b, hz, rfl⟩ := (Q.qz p h Y).1 fun i j _ => hY i j
  refine ⟨b, (uni_up h).1 (by simpa using uni_mul reductionTheory_matrix_holds _ _ (uni_inv reductionTheory_matrix_holds _ hz.1) hY), ?_⟩
  rw [mul_assoc, ← map_mul] at e
  rw [(adelicAnalysis_aux_three_holds k _).ko] at e ⊢
  intro i j
  rw [← blk_ap h hz, Units.inv_eq_val_inv, ← blk_ap h (Q.nor p p (up h (b * a)) _ le_rfl (((Q.up p h _).2.1 p le_rfl).2 ((reductionTheory_matrix_holds _ p).z0 _).2.2.2.2.1) ((Q.zs p).2.2 z hz)).1,
    map_inv, mul_inv_cancel_right, ← _root_.mul_inv_rev]
  exact e _ _
theorem dec {g : G k p} (h : ∀ v, NK v g) : ∃ y κ, Uni y ∧ glInfiniteComponent y = 1 ∧ glInfiniteComponent κ = 1 ∧ (∀ v, gv v κ ∈ KO v p) ∧ g = y * jE (glInfiniteComponent g) * κ := by
  have C := adelicAnalysis_aux_three_holds k p
  choose y y1 y2 using h
  obtain ⟨Y, a, b⟩ := C.ex 1 (fun v => if gv v g ∈ KO v p then 1 else y v) ((C.ae g).mono fun v e => by rw [if_pos e]; exact one_mem _)
  refine ⟨Y⁻¹, (jE (glInfiniteComponent g))⁻¹ * Y * g, uni_inv reductionTheory_matrix_holds _ (EulerFactorisationIwasawaSplitting.uni_of (adelic_analysis_basis_statement k) Y a fun v => ?_), by simp [a], by simp [a, (C.jE _).1],
    fun v => ?_, by group⟩
  · rw [b]; split_ifs; exacts [EulerFactorisationIwasawaSplitting.uni_one, y1 v]
  · rw [map_mul, map_mul, map_inv, (C.jE _).2, b, inv_one, one_mul]
    split_ifs with e
    exacts [by rwa [one_mul], y2 v]
theorem nk_conj_dg {v : Pl k} {t : Fin p → (Ad k)ˣ} (h : ∀ i, ‖pv v (t i).val‖ = 1) {g : G k p} (e : NK v g) : NK v ((dg t)⁻¹ * g * dg t) ∧ NK v (dg t * g * (dg t)⁻¹) := by
  obtain ⟨y, a, b⟩ := e
  have e : gv v (dg t) = dg fun i => Units.map (pv v).toMonoidHom (t i) := ((reductionTheory_matrix_holds _ _).map _ (pv v)).2.2.1 _
  have d : gv v (dg t) ∈ KO v p := e ▸ diagonal_mem_maximalCompact₄ h
  refine ⟨⟨_, e ▸ (unipotent_conj_diagonal _ a).1, ?_⟩, _, e ▸ (unipotent_conj_diagonal _ a).2, ?_⟩
  · convert mul_mem (mul_mem (inv_mem d) b) d using 1; simp only [map_mul, map_inv]; group
  · convert mul_mem (mul_mem d b) (inv_mem d) using 1; simp only [map_mul, map_inv]; group
theorem unipotentCompact_unipotent_mul₂ {v : Pl k} {y g : G k p} (h : Uni y) (e : NK v g) : NK v (y * g) := by
  obtain ⟨z, a, b⟩ := e
  have : Uni (gv v y) := ((((reductionTheory_matrix_holds _ p).map _ (pv v)).2.2.2 y).2.2.2 0 (((reductionTheory_matrix_holds _ p).z0 y).2.1.1 h)).1
  exact ⟨_, uni_mul reductionTheory_matrix_holds _ _ a (uni_inv reductionTheory_matrix_holds _ this), by simpa using b⟩
theorem norm_det_of_unipotentCompact {v : Pl k} {g : G k p} (e : NK v g) : ‖(gv v g).val.det‖ = 1 := by
  obtain ⟨y, a, b⟩ := e
  have := EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ (adelic_analysis_basis_statement k) v _ b
  rwa [Units.val_mul, det_mul, show y.val.det = 1 from congrArg Units.val (((reductionTheory_matrix_holds _ p).z0 y).2.2.2.2.2.2 a), one_mul] at this
theorem lnd_le_ginf_add_log_det {g : G k p} (h : ∀ v, ‖(gv v g).val.det‖ ≤ 1) (w) : lnd g ≤ lnd (jE (glInfiniteComponent g) : G k p) + Real.log ‖(gv w g).val.det‖ := by
  have C := adelicAnalysis_aux_three_holds k p
  have O := (reduction_theory_aux_two k p).lnd.2.1
  have := (adelic_analysis_logarithm_statement k).le (GeneralLinearGroup.det ((jE (glInfiniteComponent g) * finitePlaceEmbedding w (gv w g))⁻¹ * g)) 1 ⟨by
    rw [EulerFactorisationIwasawaSplitting.infinitePart_det₃, show glInfiniteComponent ((jE (glInfiniteComponent g) * finitePlaceEmbedding w (gv w g))⁻¹ * g) = 1 by simp [(C.jE _).1, (C.jF w _).1]]; simp, fun v => by
    rw [EulerFactorisationIwasawaSplitting.localPart_det, map_mul, map_inv, map_mul, (C.jE _).2, one_mul]
    by_cases e : v = w
    · subst e; simp [(C.jF v _).2.1]
    · simpa [(C.jF w _).2.2 v e] using h v⟩
  have e := O (jE (glInfiniteComponent g) * finitePlaceEmbedding w (gv w g)) ((jE (glInfiniteComponent g) * finitePlaceEmbedding w (gv w g))⁻¹ * g)
  have := s_Ra_adelesLocallyCompact k
  rw [mul_inv_cancel_left, O, logDet_jFin_eq_log_norm] at e
  simp only [Real.log_one, mul_zero, lnd] at *
  linarith

variable [AdeleTopologyProperties k]
theorem co_uni (c : k) {φ : AdelicBoundedContinuous k p} (h : IsInvariantRationalUnipotentFromRow p φ) {y} (hy : Uni y) (g) : co c 0 φ (y * g) = psi (algebraMap k _ c * sup 0 y) * co c 0 φ g :=
  (s_Rw_St_co2 k p c φ h 0).2.1 y g (((reductionTheory_matrix_holds _ p).z0 y).2.2.1.1 hy)
theorem co_fix (c : k) {φ : G k p → ℂ} {y} (h : ∀ g, φ (g * y) = φ g) (g) : co c 0 φ (g * y) = co c 0 φ g := by
  rw [← (s_Rw_St_co1 k p c).rt, funext h]

theorem det_off {S : Finset (Pl k)} (un : IsUnramifiedCharacterOff (1 : k) S) (h : p ≤ m) {φ : AdelicBoundedContinuous k (m + 1)} (i : IsInvariantRationalUnipotentFromRow (m + 1) φ) {v a} (hv : v ∉ S) (s : Sat v φ a) (ha : a.prod ≠ 0) {g : G k p}
    (ne : co 1 0 φ (up (h.trans m.le_succ) g) ≠ 0) : NK v g ∨ ‖(gv v g).val.det‖ ≤ 1 / 2 := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, Unif v ϖ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  have C := adelicAnalysis_aux_three_holds k p
  obtain ⟨l, ⟨y, x, y1, x1, e⟩, -⟩ := everyPlace_iwa_holds k v p ϖ hϖ (gv v g)
  obtain ⟨σ, hσ⟩ := s_Rw_St_fac k (m + 1) 1 D v ϖ a hD hϖ ha
  obtain ⟨f1, f2⟩ := hσ φ S 1 (up (h.trans m.le_succ) ((finitePlaceEmbedding v (y * dg fun j => ϖ ^ l j))⁻¹ * g)) i s hv (base_one hD un) (by
    rw [gv_up_comm reductionTheory_matrix_holds, map_mul, map_inv, (C.jF v _).2.1, e, inv_mul_cancel_left]; exact upperEmbedding_mem_maximalCompact _ x1)
  replace f2 := f2 (RankinSelbergIntegrals.padWithZeros (m + 1) l)
  rw [← mul_inv_cancel_left (finitePlaceEmbedding v (y * dg fun j => ϖ ^ l j)) g, map_mul (finitePlaceEmbedding v) y, mul_assoc, map_mul, co_uni 1 i ((uni_up _).2 (show Uni (finitePlaceEmbedding v y) from IntegralEulerProduct.emb_uni _ y y1)),
    ← map_mul (finitePlaceEmbedding v) y, map_mul (up _), RankinSelbergPairLocalFactors.up_jFin _ v (dg _), RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow] at ne
  simp only [RankinSelbergUnfoldingValue.diagonal_unit_one_of_commRing, one_mul] at f1 f2
  rw [f2] at ne
  have an : Antitone (RankinSelbergIntegrals.padWithZeros (m + 1) l) := by
    by_contra c; exact ne (by rw [(f1 fun z => ne (by rw [z]; simp)).1.zero _ c]; simp)
  have l0 : ∀ j, 0 ≤ l j := fun j => by
    simpa [RankinSelbergIntegrals.padWithZeros, h.not_gt] using an (Fin.le_last (j.castLE (h.trans m.le_succ)))
  by_cases z : ∀ j, l j = 0
  · exact .inl ⟨_, uni_inv reductionTheory_matrix_holds _ y1, by
      rw [e, mul_assoc, inv_mul_cancel_left]; exact mul_mem (diagonal_mem_maximalCompact₄ fun j => by simp [z]) x1⟩
  obtain ⟨j, hj⟩ := not_forall.1 z
  have q2 := (numberFieldPlaces_residueCard_holds k).1 v
  have n1 : ‖ϖ.val‖ ≤ 1 / 2 := by rw [IntegralEulerProduct.norm_unif (adelic_analysis_basis_statement k) v ϖ hϖ, one_div]; exact inv_anti₀ two_pos q2
  have n0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  right
  rw [e, Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ (adelic_analysis_basis_statement k) v _ x1,
    show y.val.det = 1 from congrArg Units.val (((reductionTheory_matrix_holds _ p).z0 y).2.2.2.2.2.2 y1), one_mul, mul_one, TestFunctionGauge.diagonalGL_val₇, det_diagonal, norm_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow]
  refine (mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => zpow_le_one₀ n0 (by linarith) (l0 i))).trans ?_
  exact ((zpow_le_zpow_right_of_le_one₀ n0 (by linarith) (show 1 ≤ l j by have := l0 j; omega)).trans_eq (zpow_one _)).trans n1

theorem cutoff (S : Finset (Pl k)) {D : (Ad k)ˣ} (hD : IsDif D) (T : (Ad k)ˣ) (p : ℕ) : ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (u : J → Fin p → Ad k) (N₁ : (Ad k)ˣ), IsModulus₂ S N₁ ∧
    (∀ j i, pinf (u j i) = 0 ∧ (∀ v ∉ S, pv v (u j i) = 0) ∧ IsIntegralAdele₂ (N₁.val * u j i)) ∧ ∀ x : Fin p → Ad k, (∀ v ∈ S, ∀ i, ‖pv v (x i)‖ ≤ 1) →
      ∑ j, psi (x ⬝ᵥ u j) = 0 ∨ ((∀ j, psi (x ⬝ᵥ u j) = 1) ∧ ∀ v ∈ S, ∀ i, ‖pv v (x i)‖ ≤ ‖pv v T.val‖) := by
  have A := adelic_analysis_basis_statement k
  have P := adelic_analysis_additive_character k
  obtain ⟨Λ, Λ', hΛ, hΛ', _⟩ := KirillovFinitePlaces.lat A adelic_analysis_box_statement S p (D * T⁻¹).val
  have := Fintype.ofFinite (Λ ⧸ Λ')
  have n0 : ∀ v, pv v (D * T⁻¹).val ≠ 0 := fun v => ((D * T⁻¹).isUnit.map (pv v)).ne_zero
  obtain ⟨N₁, m1, m2⟩ := exists_modulus_prescribed S (fun v => if ‖pv v (D * T⁻¹).val‖ ≤ 1 then 1 else (pv v (D * T⁻¹).val)⁻¹) fun v _ => by
    split_ifs with e
    exacts [by simp, ⟨inv_ne_zero (n0 v), by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 e).le⟩]
  have z : ∀ (o : Λ) i, pinf (o.1 i) = 0 := fun o i => norm_le_zero_iff.1 ((hΛ _).1 o.2 i).1.1
  refine ⟨Λ ⧸ Λ', this, inferInstance, fun j => (D * T⁻¹).val • j.out.1, N₁, m1, fun j i => ⟨by simp [z], fun v hv => by simp [((hΛ _).1 j.out.2 i).2 v hv], fun v => ?_⟩,
    fun x hx => or_iff_not_imp_left.2 fun ne => ?_⟩
  · beta_reduce
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, ← mul_assoc, norm_mul]
    by_cases e : v ∈ S
    · refine mul_le_one₀ ?_ (norm_nonneg _) (((hΛ _).1 j.out.2 i).1.2 v)
      rw [m2 v e]; split_ifs with d
      exacts [by rwa [one_mul], by rw [inv_mul_cancel₀ (n0 v), norm_one]]
    · simp [((hΛ _).1 j.out.2 i).2 v e]
  set f : Λ → ℂ := fun o => psi (x ⬝ᵥ (D * T⁻¹).val • o.1) with hf
  have fa : ∀ o o', f (o + o') = f o * f o' := fun o o' => by simp only [hf, AddSubgroup.coe_add, smul_add, dotProduct_add, P.1]
  have fq : ∀ o, f (QuotientAddGroup.mk (s := Λ') o).out = f o := fun o => by
    obtain ⟨⟨o', a⟩, b⟩ := QuotientAddGroup.mk_out_eq_add Λ' o
    rw [b, fa, show f o' = 1 from (P.2.2.2.2 _ fun v => ?_).trans (by simp [ee, dotProduct, z]), mul_one]
    rw [dotProduct, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [map_mul, norm_mul]
    by_cases e : v ∈ S
    · exact mul_le_one₀ (hx v e i) (norm_nonneg _) ((hΛ' _).1 a i v)
    · simp [((hΛ _).1 o'.2 i).2 v e]
  have f1 : ∀ o, f o = 1 := fun o => (mul_eq_right₀ ne).1 (by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (.addLeft (QuotientAddGroup.mk o)) _ _ fun j => ?_
    show f o * f j.out = f _
    rw [← fa, ← fq, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']; rfl)
  exact ⟨fun j => f1 _, fun v e i => KirillovFinitePlaces.cong A hD (fun o a => f1 ⟨o, (hΛ o).2 a⟩) e i⟩

end RootExchange₄
end GeneralLinearForms.Growth
