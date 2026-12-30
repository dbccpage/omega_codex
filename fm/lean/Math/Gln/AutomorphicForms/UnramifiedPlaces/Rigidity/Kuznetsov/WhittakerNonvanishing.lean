import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Cutoff

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At cv)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.Arcs (Bump zInf intAt muAt FarRight)
open Grand.Jacquet (RealMat realMat)
open GeneralLinearForms.EisensteinSums (IsTrivialAtInfinityAndOn)
namespace MainTerm
variable {n r : ℕ}

theorem map_up {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {m : ℕ} (h : m ≤ n) (a : GL (Fin m) R) :
    GeneralLinearGroup.map f (up h a) = up h (GeneralLinearGroup.map f a) := GeneralLinearForms.Proofs₂.BandIdentityComparison.map_up f h a
theorem localComponent_blockEmbedding_comm (v : Pl ℚ) (h : G ℚ r) : gv v (up r.le_succ h) = up r.le_succ (gv v h) := map_up _ _ _
theorem infiniteComponent_blockEmbedding (h : G ℚ r) : glInfiniteComponent (up r.le_succ h) = up r.le_succ (glInfiniteComponent h) := map_up _ _ _
theorem rat_up {m : ℕ} (h : m ≤ n) (a : GL (Fin m) ℚ) : (rat (up h a) : G ℚ n) = up h (rat a) := map_up _ _ _
theorem blockEmbedding_mem_maximalCompact₄ {v : Pl ℚ} {x : AdicGeneralLinear v r} (hx : x ∈ KO v r) : up r.le_succ x ∈ KO v (r + 1) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, map_up _ _ y⟩
theorem up_up {R : Type} [CommRing R] {m p : ℕ} (h : p ≤ m) (h' : m ≤ n) (a : GL (Fin p) R) : up h' (up h a) = up (h.trans h') a := by
  have e : inc R n m * inc R m p = inc R n p := by
    ext a b
    rw [mul_apply, Finset.sum_eq_single (Fin.castLE h b)]
    · simp [inc]
    · intro c _ hc
      have : c.val ≠ b.val := fun e => hc (Fin.ext e)
      simp [inc, this]
    · simp
  apply Units.ext
  show (1 + inc R n m * ((1 + inc R m p * (a.val - 1) * (inc R m p)ᵀ) - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R) =
    1 + inc R n p * (a.val - 1) * (inc R n p)ᵀ
  rw [add_sub_cancel_left, ← e, transpose_mul]
  simp only [Matrix.mul_assoc]
theorem cont_up : Continuous (up r.le_succ : G ℚ r → G ℚ (r + 1)) := Continuous.units_map _
  (continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const))

theorem split (S : Finset (Pl ℚ)) (h : G ℚ n) : ∃ x : G ℚ n, IsTrivialAtInfinityAndOn S x ∧ ∀ v ∉ S, gv v x = gv v h := by
  obtain ⟨x, h0, hx⟩ := (adelicAnalysis_aux_three_holds ℚ n).ex 1 (fun v => if v ∈ S then 1 else gv v h) (((adelicAnalysis_aux_three_holds ℚ n).ae h).mono fun v hv => by
    split_ifs
    exacts [one_mem _, hv])
  exact ⟨x, ⟨h0, fun v hv => by rw [hx, if_pos hv]⟩, fun v hv => by rw [hx, if_neg hv]⟩

theorem bc {f : Fn n} (h : Bc f) : ∃ F : AdelicBoundedContinuous ℚ n, ⇑F = f := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup f h.cont C hC, rfl⟩
theorem continuous_whittakerFunction {f : Fn n} (h : Bc f) : Continuous (whittakerFunction f) := by
  obtain ⟨F, rfl⟩ := bc h
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  rw [whittakerFunction, ← hL F]; exact (L F).continuous
theorem whittakerFunction_smul_of_isBoundedContinuous {f : Fn n} (h : Bc f) (c : ℂ) : whittakerFunction (c • f) = c • whittakerFunction f := by
  obtain ⟨F, rfl⟩ := bc h
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  have e : ⇑(L (c • F)) = co (1 : ℚ) 0 (c • ⇑F) := hL (c • F)
  rw [whittakerFunction, whittakerFunction, ← hL F, ← e, map_smul]; rfl

theorem exists_ne (hl : St_local) (S : Finset (Pl ℚ)) (φ : Fn (r + 1)) (a : Sys ℚ) (hb : Bc φ) (hc : IsCuspidalFunction₂ φ) (h0 : φ ≠ 0)
    (hs : ∀ v ∉ S, Sat v φ (a v)) (ha : ∀ v ∉ S, (0 : ℂ) ∉ a v) : ∃ h : G ℚ r, IsTrivialOff (S : Set (Pl ℚ)) h ∧ whittakerFunction φ (up r.le_succ h) ≠ 0 := by
  by_contra H
  have H' : ∀ h : G ℚ r, IsTrivialOff (S : Set (Pl ℚ)) h → co (1 : ℚ) 0 φ (up r.le_succ h) = 0 := fun h hh => by_contra fun e => H ⟨h, hh, e⟩
  obtain ⟨Sh, -, -, -, hSh⟩ := s_EisensteinSums_St_sh ℚ (r + 1) 1 S a 0 (hl.un _) fun u hu => ⟨by simpa using (hs u hu).1, ha u hu, by simp⟩
  have hW := hSh 0 φ hb.cont hc.1 fun u hu => by simpa [GeneralLinearForms.EisensteinSums.aZ] using hs u hu
  obtain ⟨F, rfl⟩ := bc hb
  have key : ∀ p ≤ r, ∀ (h : G ℚ r) x, IsTrivialAtInfinityAndOn S x → co (1 : ℚ) p F (up r.le_succ h * x) = 0 := by
    intro p
    induction p with
    | zero =>
      intro _ h x hx
      obtain ⟨y, hy, e⟩ := split S h
      have e1 : up r.le_succ h * x = up r.le_succ (h * y⁻¹) * (up r.le_succ y * x) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
      have e2 : IsTrivialOff (S : Set (Pl ℚ)) (h * y⁻¹) := fun v hv => by rw [map_mul, map_inv, e v hv, mul_inv_cancel]
      rw [e1, hW _ _ (fun v hv => by rw [localComponent_blockEmbedding_comm, e2 v hv, map_one]) ⟨by rw [map_mul, infiniteComponent_blockEmbedding, hy.1, hx.1, map_one, one_mul],
        fun v hv => by rw [map_mul, localComponent_blockEmbedding_comm, hy.2 v hv, hx.2 v hv, map_one, one_mul]⟩, H' _ e2, zero_mul]
    | succ p ih =>
      intro hp h x hx
      have lt : p + 1 < r + 1 := by omega
      have R := (s_Rw_St_co4 ℚ (r + 1) 1 F one_ne_zero hc).1 (p + 1) lt p.succ_pos (up r.le_succ h * x)
      have z : ∀ ξ : NonzeroVector ℚ (p + 1), co (1 : ℚ) (p + 1 - 1) F (rat (up lt.le (rep ξ.1)) * (up r.le_succ h * x)) = 0 := fun ξ => by
        rw [rat_up, ← up_up hp r.le_succ, ← mul_assoc, ← map_mul]
        exact ih (by omega) _ x hx
      simp only [z] at R
      exact (R (by simp)).unique hasSum_zero
  refine h0 (Continuous.ext_on (s_EisensteinSums_St_dens ℚ (r + 1) S) F.continuous continuous_zero ?_)
  rintro _ ⟨γ, x, hx, rfl⟩
  have := key r le_rfl 1 x hx
  rw [(s_Rw_St_co1 ℚ (r + 1) 1).top r _ le_rfl, map_one, one_mul] at this
  rw [hc.1 γ x fun a b h => absurd a.2 (by omega)]
  exact this

theorem fix_off (S : Finset (Pl ℚ)) {f : Fn n} (hf : Continuous f) (hs : SphOff S f) {x : G ℚ n} (hx : IsTrivialAtInfinityAndOn S x) (hK : ∀ v, gv v x ∈ KO v n) (g : G ℚ n) :
    f (g * x) = f g := by
  have hc := adelicAnalysis_aux_three_holds ℚ n
  refine hc.lev (↑S)ᶜ 1 f hf (fun v hv => GeneralLinearForms.Proofs₂.WhittakerBasePoint.level_singleton_of_maximalCompact_invariant₂ hc f v (hs v hv) 1) x g ⟨?_, fun v hv => hx.2 v (by simpa using hv), fun v => ⟨hK v, fun a b => ?_⟩⟩
  · rw [hx.1, Units.val_one, sub_self, norm_zero]
  · have h1 : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion ℚ)) a b‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    rw [Units.val_one, map_one, norm_one, Matrix.sub_apply, sub_eq_add_neg]
    exact (((adelic_analysis_basis_statement ℚ).nrm v _).2.2 _).2.trans (max_le ((hc.ko v _).1 (hK v) a b).1 (by rw [norm_neg]; exact h1))

theorem mem_maximalCompact_of_zero_kernel_ne_zero {v : Pl ℚ} {i : ℕ} (h : KvApi r v (fun _ => 0) i) {g : AdicGeneralLinear v r} (hg : kv v (fun _ => 0) i g ≠ 0) : g ∈ KO v r := by
  have I := h.supp g hg
  have e := h.scale 0 g
  simp only [mul_zero] at e
  have o : (ordDet g).toNat = 0 := by
    by_contra c
    rw [zero_pow c, zero_mul] at e
    exact hg e
  have d : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
  have o' : Arcs.ordAt g.val.det = 0 :=
    le_antisymm (Int.toNat_eq_zero.1 o) (GeneralLinearForms.Arcs.RecursiveChain.ord_nonneg d (GeneralLinearForms.Arcs.RecursiveChain.int_det I))
  refine GeneralLinearForms.Arcs.RecursiveChain.mem_max.2 ⟨I, ?_⟩
  rw [GeneralLinearForms.Arcs.RecursiveChain.norm_ord d, o', neg_zero, zpow_zero]

theorem step_ind {v : Pl ℚ} {U : Set (AdicGeneralLinear v n)} (hc : IsCompact U) (ho : IsOpen U) (x₀ : AdicGeneralLinear v n) :
    Step fun x : AdicGeneralLinear v n => if x₀⁻¹ * x ∈ U then (1 : ℂ) else 0 := by
  have c : Continuous fun x : AdicGeneralLinear v n => x₀⁻¹ * x := continuous_const.mul continuous_id
  have hc' : IsCompact {x : AdicGeneralLinear v n | x₀⁻¹ * x ∈ U} := (Homeomorph.mulLeft x₀⁻¹).isCompact_preimage.2 hc
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro' hc' hc'.isClosed fun x hx => ?_⟩
  · by_cases h : x₀⁻¹ * x ∈ U
    · filter_upwards [(ho.preimage c).mem_nhds h] with y hy
      have hy' : x₀⁻¹ * y ∈ U := hy
      simp only [h, hy', if_true]
    · filter_upwards [hc'.isClosed.isOpen_compl.mem_nhds h] with y hy
      have hy' : x₀⁻¹ * y ∉ U := hy
      simp only [h, hy', if_false]
  · have hx' : x₀⁻¹ * x ∉ U := hx
    simp only [hx', if_false]

theorem exists_bump (g : GL (Fin n) (EE ℚ)) {ε : ℝ} (hε : 0 < ε) : ∃ b : RealMat n n ℚ → ℝ, Bump (fun x => (b x : ℂ)) ∧ (∀ x, 0 ≤ b x) ∧
    ∀ h : G ℚ n, (glInfiniteComponent h = g → b (rm h) = 1) ∧ (b (rm h) ≠ 0 → ‖(g⁻¹ * glInfiniteComponent h).val - 1‖ ≤ ε) := by
  have c : Continuous fun y : RealMat n n ℚ => Matrix.of y.curry := continuous_matrix fun i j => continuous_apply (i, j)
  have hU : IsOpen {x : RealMat n n ℚ | IsUnit (of x.curry)} := by
    simp only [Matrix.isUnit_iff_isUnit_det]
    exact (Units.isOpen (R := mixedEmbedding.mixedSpace ℚ)).preimage c.matrix_det
  have hV : IsOpen {x : RealMat n n ℚ | ‖(g⁻¹).val * of x.curry - 1‖ < ε} :=
    isOpen_lt (continuous_norm.comp ((continuous_const.mul c).sub continuous_const)) continuous_const
  let x₀ : RealMat n n ℚ := fun p => g.val p.1 p.2
  have e₀ : of x₀.curry = g.val := rfl
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) ((hU.inter hV).mem_nhds (x := x₀)
    ⟨by rw [Set.mem_setOf_eq, e₀]; exact g.isUnit, by rw [Set.mem_setOf_eq, e₀, Units.inv_mul, sub_self, norm_zero]; exact hε⟩)
  have es : tsupport (fun x => (b x : ℂ)) = tsupport b := by
    unfold tsupport; congr 1; ext x; simp
  refine ⟨b, ⟨Complex.ofRealCLM.contDiff.comp h3, h2.comp_left ofReal_zero, fun x hx => (h1 (es ▸ hx)).1⟩, fun x => (h4 ⟨x, rfl⟩).1, fun h => ⟨?_, fun e => ?_⟩⟩
  · rintro rfl; exact h5
  · exact le_of_lt (h1 (subset_tsupport _ e)).2

theorem exists_cut (hl : St_local) (hk : GodementJacquetKernelStatement) (hr : r ≥ 1) (S : Finset (Pl ℚ)) {h₀ : G ℚ r} (h0 : IsTrivialOff (S : Set (Pl ℚ)) h₀) {U : Set (G ℚ r)} (hU : U ∈ 𝓝 1) :
    ∃ (K : Cut r) (k : G ℚ r → ℝ), (∀ h, ker S K 0 h = k h) ∧ (∀ h, 0 ≤ k h) ∧ k h₀ = 1 ∧
      ∀ h, k h ≠ 0 → ∃ y ∈ U, ∃ x, IsTrivialAtInfinityAndOn S x ∧ (∀ v, gv v x ∈ KO v r) ∧ h = h₀ * y * x := by
  have C := adelicAnalysis_aux_three_holds ℚ r
  obtain ⟨ε, M, hε, hM, hN⟩ := C.nhd U hU S
  have N : ∀ v : Pl ℚ, ∃ m, princ v r m ⊆ {x : AdicGeneralLinear v r | ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv v M.val‖} := fun v => by
    refine hl.nhds v r _ (eventually_all.2 fun a => eventually_all.2 fun b => ?_)
    have c : Continuous fun x : AdicGeneralLinear v r => ‖(x.val - 1) a b‖ := ((Units.continuous_val.sub continuous_const).matrix_elem a b).norm
    refine c.continuousAt.eventually_le_const ?_
    simpa using GeneralLinearForms.Proofs₂.WhittakerBasePoint.localComponent_unit_ne_zero v M
  choose m hm using N
  obtain ⟨b, hb, b0, b1⟩ := exists_bump (glInfiniteComponent h₀) hε
  have P v := hl.grp v r (m v) (princ v r (m v)) (by simp)
  let K : Cut r := ⟨fun x => b x, hb, fun v x => if (gv v h₀)⁻¹ * x ∈ princ v r (m v) then 1 else 0, fun v => step_ind (P v).1 (P v).2.1 _⟩
  let Q (h : G ℚ r) : Prop := (∀ v ∈ S, (gv v h₀)⁻¹ * gv v h ∈ princ v r (m v)) ∧ ∀ v ∉ S, gv v h ∈ KO v r
  have A v := hk r hr v (fun _ => 0) (r + 1)
  refine ⟨K, fun h => if Q h then b (rm h) else 0, fun h => ?_, fun h => ?_, ?_, fun h hh => ?_⟩
  · show (b (rm h) : ℂ) * (∏ᶠ v, if v ∈ S then (if (gv v h₀)⁻¹ * gv v h ∈ princ v r (m v) then (1 : ℂ) else 0) else kv v (fun _ => 0) (r + 1) (gv v h)) = _
    by_cases q : Q h
    · rw [finprod_eq_one_of_forall_eq_one fun v => ?_, mul_one]
      · simp only [if_pos q]
      · by_cases e : v ∈ S
        · rw [if_pos e, if_pos (q.1 v e)]
        · rw [if_neg e, ((A v).inv _ (q.2 v e)).1]
    · have : ∃ v, (if v ∈ S then (if (gv v h₀)⁻¹ * gv v h ∈ princ v r (m v) then (1 : ℂ) else 0) else kv v (fun _ => 0) (r + 1) (gv v h)) = 0 := by
        by_contra c
        refine q ⟨fun v e => by_contra fun d => c ⟨v, by rw [if_pos e, if_neg d]⟩, fun v e => mem_maximalCompact_of_zero_kernel_ne_zero (A v) fun d => c ⟨v, by rw [if_neg e, d]⟩⟩
      obtain ⟨v, e⟩ := this
      rw [finprod_eq_zero _ v e, mul_zero]
      · simp only [if_neg q, ofReal_zero]
      · refine (eventually_cofinite.1 ((C.ae h).and S.eventually_cofinite_notMem)).subset fun u hu c => hu ?_
        show (if u ∈ S then _ else _) = _
        rw [if_neg c.2, ((A u).inv _ c.1).1]
  · show 0 ≤ if Q h then _ else _
    split_ifs
    exacts [b0 _, le_rfl]
  · have q : Q h₀ := ⟨fun v _ => by
      obtain ⟨J, e⟩ := (P v).2.2.1
      rw [inv_mul_cancel, ← e]; exact J.one_mem, fun v e => by rw [h0 v e]; exact one_mem _⟩
    show (if Q h₀ then _ else _) = _
    rw [if_pos q, (b1 h₀).1 rfl]
  · have q : Q h := by_contra fun c => hh (if_neg c)
    have hb' : b (rm h) ≠ 0 := fun c => hh ((if_pos q).trans c)
    obtain ⟨x, hx, e⟩ := split S h
    have e1 v (d : v ∉ S) : gv v (h₀⁻¹ * h * x⁻¹) = 1 := by simp [h0 v d, e v d]
    have e2 v (d : v ∈ S) : gv v (h₀⁻¹ * h * x⁻¹) = (gv v h₀)⁻¹ * gv v h := by simp [hx.2 v d]
    refine ⟨h₀⁻¹ * h * x⁻¹, hN _ ⟨?_, e1, fun v => ?_⟩, x, hx, fun v => ?_, by group⟩
    · rw [map_mul, map_mul, map_inv, map_inv, hx.1, inv_one, mul_one]; exact (b1 h).2 hb'
    · by_cases d : v ∈ S
      · rw [e2 v d]; exact ⟨(q.1 v d).1, hm v (q.1 v d)⟩
      · rw [e1 v d]; exact ⟨one_mem _, by simp⟩
    · by_cases d : v ∈ S
      · rw [hx.2 v d]; exact one_mem _
      · rw [e v d]; exact q.2 v d
end MainTerm
open MainTerm

theorem s_nonzero (hl : St_local) (hc : St_class) (hk : GodementJacquetKernelStatement) (hker : St_ker) : St_nonzero := by
  intro r hr S π φ h0 hφ hs
  have hb : Bc φ := hφ.toBc
  obtain ⟨h₀, a0, w0⟩ := exists_ne hl S φ π.sat hb hφ.cu h0 (fun v hv => π.sph v φ h0 hφ (hs v hv)) fun v _ z => by
    simpa using (((hc (r + 1) (by omega)).1 π).unit v).1 0 z
  set W : G ℚ r → ℂ := fun h => whittakerFunction φ (up r.le_succ h) with hW
  have cW : Continuous W := (continuous_whittakerFunction hb).comp cont_up
  have cR : Continuous fun h => (conj (W h₀) * W h).re := continuous_re.comp (continuous_const.mul cW)
  have p0 : 0 < (conj (W h₀) * W h₀).re := by
    rw [← normSq_eq_conj_mul_self, ofReal_re]; exact normSq_pos.2 w0
  have hU : {y | 0 < (conj (W h₀) * W (h₀ * y)).re} ∈ 𝓝 (1 : G ℚ r) :=
    (isOpen_lt continuous_const (cR.comp (continuous_const.mul continuous_id))).mem_nhds (by simpa using p0)
  obtain ⟨K, k, ek, k0, k1, hk'⟩ := exists_cut hl hk hr S a0 hU
  obtain ⟨c1, c2, -⟩ := hker r hr S K 0 fun _ _ _ => by simp
  have pos : ∀ h, k h ≠ 0 → 0 < (conj (W h₀) * W h).re := fun h hh => by
    obtain ⟨y, hy, x, hx, hK, rfl⟩ := hk' h hh
    have e : (fun g => φ (g * up r.le_succ x)) = φ := funext (fix_off S hb.cont hs
      ⟨by rw [infiniteComponent_blockEmbedding, hx.1, map_one], fun v d => by rw [localComponent_blockEmbedding_comm, hx.2 v d, map_one]⟩ fun v => by rw [localComponent_blockEmbedding_comm]; exact blockEmbedding_mem_maximalCompact₄ (hK v))
    have e' : W (h₀ * y * x) = W (h₀ * y) := by
      show co (1 : ℚ) 0 φ (up r.le_succ (h₀ * y * x)) = co (1 : ℚ) 0 φ (up r.le_succ (h₀ * y))
      rw [map_mul _ _ x, ← (s_Rw_St_co1 ℚ (r + 1) 1).rt 0 φ, e]
    rw [e']; exact hy
  refine ⟨K, fun z => ?_⟩
  have cl : Continuous (lnd : G ℚ r → ℝ) := (adelic_analysis_logarithm_statement ℚ).cont.comp GeneralLinearGroup.continuous_det
  let F : G ℚ r → ℂ := fun h => ker S K 0 h * cexp ((1 - 1 + r / 2) * lnd h) * W h
  have cF : Continuous F := (c1.mul (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp cl)))).mul cW
  have sF : HasCompactSupport F := c2.mul_right.mul_right
  have eF : ∀ h, (conj (W h₀) * F h).re = k h * Real.exp (r / 2 * lnd h) * (conj (W h₀) * W h).re := fun h => by
    have : conj (W h₀) * F h = ((k h * Real.exp (r / 2 * lnd h) : ℝ) : ℂ) * (conj (W h₀) * W h) := by
      simp only [F, ek]; push_cast; ring_nf
    rw [this, re_ofReal_mul]
  have I : 0 < ∫ h, (conj (W h₀) * F h).re ∂Measure.haar := by
    refine (continuous_re.comp (continuous_const.mul cF)).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := h₀)
      (sF.mul_left.comp_left zero_re) (fun h => ?_) ?_
    · show 0 ≤ (conj (W h₀) * F h).re
      rw [eF]
      by_cases e : k h = 0
      · rw [e, zero_mul, zero_mul]
      · exact mul_nonneg (mul_nonneg (k0 h) (Real.exp_pos _).le) (pos h e).le
    · show (conj (W h₀) * F h₀).re ≠ 0
      rw [eF, k1, one_mul]
      exact (mul_pos (Real.exp_pos _) p0).ne'
  have z' : ∫ h, F h ∂Measure.haar = 0 := z
  have J := reCLM.integral_comp_comm ((cF.integrable_of_hasCompactSupport (μ := Measure.haar) sF).const_mul (conj (W h₀)))
  rw [integral_const_mul, z', mul_zero, map_zero] at J
  exact I.ne' J

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
