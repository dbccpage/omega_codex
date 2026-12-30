import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.IdempotentCut

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerRestrictionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section loc
variable {K : Type} [NormedField K] {m : ℕ}

theorem sum_bd (f g : Fin m → K) (A B : ℝ) (hA : 0 ≤ A) (hf : ∀ l, ‖f l‖ ≤ A) (hg : ∀ l, ‖g l‖ ≤ B) :
    ‖∑ l, f l * g l‖ ≤ m * (A * B) := by
  calc ‖∑ l, f l * g l‖ ≤ ∑ l, ‖f l * g l‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin m, A * B := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]; exact mul_le_mul (hf l) (hg l) (norm_nonneg _) hA
    _ = m * (A * B) := by simp

theorem t_bound (hm : MatApi K m) (y y1 o x : GL (Fin m) K) (t : Fin m → Kˣ) (R : ℝ) (hy : Uni y) (hy1 : Uni y1)
    (ho : ∀ a b, ‖o.inv a b‖ ≤ 1 ∧ ‖o.val a b‖ ≤ 1) (hx : ∀ a b, ‖x.val a b‖ ≤ R ∧ ‖x.inv a b‖ ≤ R)
    (he : y * dg t * o = y1 * x) (j : Fin m) : ‖((t j : Kˣ) : K)‖ ≤ m * R ∧ ‖(((t j)⁻¹ : Kˣ) : K)‖ ≤ m * R := by
  set z := y1⁻¹ * y
  have hz : Uni z := uni_mul hm _ _ (uni_inv' hm _ hy1) hy
  have hz' : Uni z⁻¹ := uni_inv' hm _ hz
  have e1 : x * o⁻¹ = z * dg t := by
    calc x * o⁻¹ = y1⁻¹ * (y1 * x) * o⁻¹ := by group
      _ = z * dg t := by show _ = (y1⁻¹ * y) * dg t; rw [← he]; group
  have e2 : o * x⁻¹ = (dg t)⁻¹ * z⁻¹ := by
    rw [← _root_.mul_inv_rev, ← e1, _root_.mul_inv_rev, inv_inv]
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (hx j j).1
  have d1 : (t j : K) = ∑ l, x.val j l * o.inv l j := by
    have h1 : (x * o⁻¹).val j j = ∑ l, x.val j l * o.inv l j := by rw [Units.val_mul, mul_apply]; rfl
    have h2 : (z * dg t).val j j = t j := by
      rw [Units.val_mul, show (dg t).val = diagonal fun i => (t i : K) from rfl, mul_diagonal, hz j j le_rfl, if_pos rfl,
        one_mul]
    rw [← h2, ← e1, h1]
  have d2 : (((t j)⁻¹ : Kˣ) : K) = ∑ l, o.val j l * x.inv l j := by
    have h1 : (o * x⁻¹).val j j = ∑ l, o.val j l * x.inv l j := by rw [Units.val_mul, mul_apply]; rfl
    have h2 : ((dg t)⁻¹ * z⁻¹).val j j = ((t j)⁻¹ : Kˣ) := by
      rw [Units.val_mul, show ((dg t)⁻¹ : GL (Fin m) K).val = diagonal fun i => (((t i)⁻¹ : Kˣ) : K) from rfl,
        diagonal_mul, hz' j j le_rfl, if_pos rfl, mul_one]
    rw [← h2, ← e2, h1]
  constructor
  · rw [d1]; simpa using sum_bd _ _ R 1 hR (fun l => (hx j l).1) (fun l => (ho l j).1)
  · rw [d2]; simpa using sum_bd _ _ 1 R zero_le_one (fun l => (ho j l).2) (fun l => (hx l j).2)
end loc

section selfDualEulerProduct_of_whittakerL1Bound
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localComponent_diagonal (v : Pl k) (t : Fin n → (Ad k)ˣ) : gv v (dg t) = dg (fun j => Units.map (pv v).toMonoidHom (t j)) := by
  apply Units.ext; apply Matrix.ext; intro a b
  rw [localComponent_val₃]; by_cases h : a = b
  · subst h; simp [dg]
  · simp [dg, h]

theorem unipotent_localComponent_of_unipotent (v : Pl k) (y : G k n) (hy : Uni y) : Uni (gv v y) := by
  intro a b h; rw [localComponent_val₃, hy a b h]; split_ifs <;> simp

theorem norm_gv_entries_le_one_of_mem_Om {C : ℝ} (o : G k n) (ho : o ∈ (BoundedEntriesSet₂ C : Set (G k n))) (v : Pl k) (a b : Fin n) :
    ‖(gv v o).inv a b‖ ≤ 1 ∧ ‖(gv v o).val a b‖ ≤ 1 := ⟨(ho a b).2.2 v, (ho a b).1.2 v⟩

theorem cpt_bound (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (Kc : Set (G k n)) (hK : IsCompact Kc) :
    ∃ R, ∀ x ∈ Kc, ∀ v ∈ S, ∀ a b, ‖pv v (x.val a b)‖ ≤ R ∧ ‖pv v (x.inv a b)‖ ≤ R := by
  set F : G k n → ℝ := fun x => ∑ v ∈ S, ∑ a, ∑ b, (‖pv v (x.val a b)‖ + ‖pv v (x.inv a b)‖)
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact (((hb.cont.2.2 v).1.comp (Units.continuous_val.matrix_elem a b)).norm).add
      (((hb.cont.2.2 v).1.comp (Units.continuous_coe_inv.matrix_elem a b)).norm)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨R, fun x hx v hv a b => ?_⟩
  have h0 : ∀ v a b, 0 ≤ ‖pv v (x.val a b)‖ + ‖pv v (x.inv a b)‖ := fun _ _ _ => by positivity
  have h1 : ‖pv v (x.val a b)‖ + ‖pv v (x.inv a b)‖ ≤ F x := by
    refine le_trans ?_ (Finset.single_le_sum (fun v _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h0 v a b) hv)
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => h0 v a b) (Finset.mem_univ a))
    exact Finset.single_le_sum (fun b _ => h0 v a b) (Finset.mem_univ b)
  have h2 : F x ≤ R := le_trans (Real.le_norm_self _) (hR x hx)
  constructor <;> linarith [norm_nonneg (pv v (x.val a b)), norm_nonneg (pv v (x.inv a b))]

theorem two_le_q (v : Pl k) : 2 ≤ q v := by
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  unfold q; exact_mod_cast (by omega : 2 ≤ Ideal.absNorm v.asIdeal)

theorem small_unit (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : (Ad k)ˣ, (∀ v, ‖pv v d.val‖ ≤ 1) ∧ ∀ v ∈ S, ‖pv v d.val‖ ≤ ε := by
  classical
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hu : ∀ v : Pl k, ∃ ϖ : (v.adicCompletion k)ˣ, ‖(ϖ : v.adicCompletion k)‖ ≤ 1 / 2 := by
    intro v
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
    have ev := v.valuedAdicCompletion_eq_valuation' π
    have hne : (π : v.adicCompletion k) ≠ 0 := by
      intro h; rw [h, map_zero, hπ] at ev; exact WithZero.exp_ne_zero ev.symm
    refine ⟨Units.mk0 _ hne, ?_⟩
    have := ((hb.nrm v (π : v.adicCompletion k)).2.1 1).1 (by rw [ev, hπ])
    rw [Units.val_mk0, this, _root_.zpow_neg, zpow_one]
    have := two_le_q v
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  choose ϖ hϖ using hu
  let f : ∀ v : Pl k, (v.adicCompletion k)ˣ := fun v => if v ∈ S then ϖ v ^ e else 1
  have hf : ∀ v, ‖((f v : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ 1 ∧ (v ∈ S → ‖((f v : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ ε) := by
    intro v
    by_cases hv : v ∈ S
    · have : ‖((f v : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ (1 / 2) ^ e := by
        simp only [f, if_pos hv, Units.val_pow_eq_pow_val, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hϖ v) e
      exact ⟨le_trans this (pow_le_one₀ (by norm_num) (by norm_num)), fun _ => le_trans this he.le⟩
    · simp [f, hv]
  obtain ⟨x, hx1, hx2⟩ := hb.ex 1 (fun v => (f v : v.adicCompletion k)) (Eventually.of_forall fun v => (hf v).1)
  obtain ⟨y, hy1, hy2⟩ := hb.ex 1 (fun v => ((f v)⁻¹ : (v.adicCompletion k)ˣ)) (by
    have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
    filter_upwards [this] with v hv; simp [f, hv])
  have hxy : x * y = 1 := hb.ext _ _ (by rw [map_mul, hx1, hy1, one_mul, map_one])
    (fun v => by rw [map_mul, hx2, hy2, Units.mul_inv, map_one])
  refine ⟨⟨x, y, hxy, by rw [mul_comm, hxy]⟩, fun v => ?_, fun v hv => ?_⟩
  · show ‖pv v x‖ ≤ 1; rw [hx2]; exact (hf v).1
  · show ‖pv v x‖ ≤ ε; rw [hx2]; exact (hf v).2 hv

theorem idem_exists (hb : AdeleComponentProperties k) (S : Finset (Pl k)) : ∃ e f : Ad k, e * e = e ∧ f * f = f ∧ e * f = 0 ∧ e + f = 1 ∧
    pinf e = 1 ∧ pinf f = 0 ∧ ∀ v, (v ∈ S → pv v e = 0 ∧ pv v f = 1) ∧ (v ∉ S → pv v e = 1 ∧ pv v f = 0) := by
  classical
  obtain ⟨e, he1, he2⟩ := hb.ex 1 (fun v => if v ∈ S then 0 else 1) (Eventually.of_forall fun v => by split_ifs <;> simp)
  obtain ⟨f, hf1, hf2⟩ := hb.ex 0 (fun v => if v ∈ S then 1 else 0) (Eventually.of_forall fun v => by split_ifs <;> simp)
  refine ⟨e, f, hb.ext _ _ (by rw [map_mul, he1, one_mul]) (fun v => by rw [map_mul, he2]; split_ifs <;> simp),
    hb.ext _ _ (by rw [map_mul, hf1, zero_mul]) (fun v => by rw [map_mul, hf2]; split_ifs <;> simp),
    hb.ext _ _ (by rw [map_mul, he1, hf1, mul_zero, map_zero]) (fun v => by rw [map_mul, he2, hf2, map_zero]; split_ifs <;> simp),
    hb.ext _ _ (by rw [map_add, he1, hf1, add_zero, map_one]) (fun v => by rw [map_add, he2, hf2, map_one]; split_ifs <;> simp),
    he1, hf1, fun v => ⟨fun hv => by simp [he2, hf2, hv], fun hv => by simp [he2, hf2, hv]⟩⟩

theorem eq_kU_mul_kU_of_complementary (e f : Ad k) (he : e * e = e) (hf : f * f = f) (hef : e * f = 0) (hs : e + f = 1) (x : Ad k) :
    x = kU e he x * kU f hf x := by
  rw [idempotentCut_apply, idempotentCut_apply, show 1 - e = f by linear_combination -hs, show (1 : Ad k) - f = e by linear_combination -hs]
  linear_combination (-x) * hs + (-x) * he + (-x) * hf + (-(x ^ 2 + 1)) * hef

theorem eq_idempotentCutUnits_mul (e f : Ad k) (he : e * e = e) (hf : f * f = f) (hef : e * f = 0) (hs : e + f = 1) (x : (Ad k)ˣ) :
    x = idempotentCutUnits e he x * idempotentCutUnits f hf x := Units.ext (by simpa [idempotentCutUnits] using eq_kU_mul_kU_of_complementary e f he hf hef hs x.val)

theorem pv_kU_eq (e : Ad k) (he : e * e = e) (v : Pl k) (x : Ad k) : pv v (kU e he x) = pv v e * pv v x + (1 - pv v e) := by
  simp [idempotentCut_apply]
theorem pinf_kU_eq (e : Ad k) (he : e * e = e) (x : Ad k) : pinf (kU e he x) = pinf e * pinf x + (1 - pinf e) := by
  simp [idempotentCut_apply]
end selfDualEulerProduct_of_whittakerL1Bound
