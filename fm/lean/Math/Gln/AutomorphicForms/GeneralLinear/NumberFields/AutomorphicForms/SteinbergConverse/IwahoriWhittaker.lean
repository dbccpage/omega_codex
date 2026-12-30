import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.InvariantInnerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.FactorLevel

open NumberField IsDedekindDomain RamanujanSelberg Matrix MeasureTheory Filter Topology
open scoped Classical Pointwise ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Steinberg
namespace IwahoriWhittaker
open GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds Braid GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

variable (m v) in
def UpperUnipotentGroup₂ : Subgroup (AdicGeneralLinear v m) where
  carrier := {y | Uni y}
  one_mem' _ _ _ := one_apply
  mul_mem' ha hb := let M := reductionTheory_matrix_holds _ m; (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 ha) ((M.z0 _).1.1 hb))
  inv_mem' ha := let M := reductionTheory_matrix_holds _ m; (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 ha))
def ch (y : AdicGeneralLinear v m) : ℂ := psi (ev v (sup 0 y))
theorem unipotentChar_mul₂ {y y' : AdicGeneralLinear v m} (h : y ∈ UpperUnipotentGroup₂ m v) (h' : y' ∈ UpperUnipotentGroup₂ m v) : ch (y * y') = ch y * ch y' := by
  rw [ch, (reductionTheory_matrix_holds _ m).sup 0 y y' h h', Proofs₂.LocalEmbeddingUnipotent.localToAdele_add, (adelic_analysis_additive_character k).1]; rfl
def un (N : Subgroup (AdicGeneralLinear v m)) (g : AdicGeneralLinear v m) : ℂ := if h : ∃ y, y ∈ N ∧ y⁻¹ * g ∈ iwahoriSet₅ v m then ch h.choose else 0
theorem exists_mul_iwahori_of_whittaker_ne_zero {N : Subgroup (AdicGeneralLinear v m)} {g} (h : un N g ≠ 0) : ∃ y ∈ N, ∃ x ∈ IwahoriGroup m v, g = y * x := by
  by_contra! c
  exact h (dite_eq_right fun ⟨y, hy, hx⟩ => c y hy _ hx (by simp))
theorem X_uni {a i : Fin m} (h : a.val + 1 = i.val) (c : v.adicCompletion k) : X a i c ∈ UpperUnipotentGroup₂ m v ∧ sup 0 (X a i c) = c := by
  have n : a ≠ i := fun e => by rw [e] at h; omega
  have e (d b) : (X a i c).val d b = (if d = b then 1 else 0) + if d = a ∧ b = i then c else 0 := by
    rw [← mul_one (X a i c), X_mul n]; simp [one_apply, ite_and, eq_comm (a := i)]
  refine ⟨fun d b hb => ?_, ?_⟩
  · rw [e, ite_eq_right (c := _ ∧ _) (by rintro ⟨rfl, rfl⟩; omega), add_zero]
  · rw [sup, Finset.sum_eq_single a, Finset.sum_eq_single i] <;> simp +contextual [e, h, n, Fin.ext_iff]
    · omega
    exact fun d _ => Finset.sum_eq_zero fun b _ => by split_ifs <;> first | rfl | omega
def CompactUnipotentSubgroup (M : ℝ) : Subgroup (AdicGeneralLinear v m) := UpperUnipotentGroup₂ m v ⊓ PointStabilizerSubgroup v fun a => -M * m * a.val
theorem mem_compactUnipotentSubgroup_of_norm_le (hm : 4 ≤ m) {M : ℝ} (h0 : 0 ≤ M) {y : AdicGeneralLinear v m} (hy : y ∈ UpperUnipotentGroup₂ m v) (h : ∀ a b, ‖y.val a b‖ ≤ q v ^ (M + 1)) : y ∈ CompactUnipotentSubgroup M := by
  refine ⟨hy, by simpa using congr(‖($(((reductionTheory_matrix_holds _ m).z0 y).2.2.2.2.2.2 hy)).val‖), fun a b => ?_⟩
  rcases le_or_gt b a with e | e
  · rw [hy a b e]; exact (CompactUnipotentSubgroup M).one_mem.2.2 a b
  have : (a.val + 1 : ℝ) ≤ b.val := by exact_mod_cast e
  have : (m : ℝ) ≠ 0 := by positivity
  refine (h a b).trans (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
  rw [show (-M * m * a.val - -M * m * b.val) / m = M * (b.val - a.val) by field_simp; ring]; nlinarith

variable (hm : 4 ≤ m) (hU : IsUnramifiedCharacterOff 1 {v}ᶜ) {N : Subgroup (AdicGeneralLinear v m)} (hN : N ≤ UpperUnipotentGroup₂ m v)
include hm hU
theorem unipotentChar_eq_one_of_mem_iwahori {y : AdicGeneralLinear v m} (h : y ∈ IwahoriGroup m v) : ch y = 1 := by
  have := (Proofs₂.LocalHeckeEigenvalue₂.dif_iff adelic_analysis_basis_statement adelic_analysis_aux_one hU 1).2 (by simp) (sup 0 y)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg one_pos.le fun a _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg one_pos.le fun b _ => ?_)
  · simpa [ch] using this
  split_ifs with e; swap; · simp
  have m0 : (m : ℝ) ≠ 0 := by positivity
  refine (disc hm (c := a) (d := b) (u := -m) fun j hj => ?_).trans_eq (by simp [← e.2, m0])
  have h1 := h.2 a b
  rw [hj, exp_le hm] at h1
  beta_reduce at h1
  have : j * m ≤ (a.val : ℤ) - b.val := by exact_mod_cast h1
  have := cases_mul j m
  have : j * m ≤ -m := by omega
  exact_mod_cast this
include hN
theorem iwahoriWhittaker_mul_eq_char {y x} (hy : y ∈ N) (hx : x ∈ IwahoriGroup m v) : un N (y * x) = ch y := by
  have h : ∃ z, z ∈ N ∧ z⁻¹ * (y * x) ∈ iwahoriSet₅ v m := ⟨y, hy, by rwa [inv_mul_cancel_left]⟩
  have h1 : h.choose⁻¹ * y ∈ IwahoriGroup m v := (mul_mem_cancel_right hx).1 (by rw [mul_assoc]; exact h.choose_spec.2)
  rw [un, dite_eq_left h]
  conv_rhs => rw [← mul_inv_cancel_left h.choose y, unipotentChar_mul₂ (hN h.choose_spec.1) (hN (mul_mem (inv_mem h.choose_spec.1) hy)), unipotentChar_eq_one_of_mem_iwahori hm hU h1, mul_one]
theorem iwahoriWhittaker_one : un N 1 = 1 := by simpa [unipotentChar_eq_one_of_mem_iwahori hm hU (one_mem _)] using iwahoriWhittaker_mul_eq_char hm hU hN N.one_mem (one_mem _)
theorem un_mul_mul_of_mem {y x} (hy : y ∈ N) (hx : x ∈ IwahoriGroup m v) (g) : un N (y * g * x) = ch y * un N g := by
  by_cases h : ∃ y ∈ N, ∃ x ∈ IwahoriGroup m v, g = y * x
  · obtain ⟨y', hy', x', hx', rfl⟩ := h
    rw [← mul_assoc, mul_assoc, iwahoriWhittaker_mul_eq_char hm hU hN (mul_mem hy hy') (mul_mem hx' hx), iwahoriWhittaker_mul_eq_char hm hU hN hy' hx', unipotentChar_mul₂ (hN hy) (hN hy')]
  · rw [not_not.1 (mt exists_mul_iwahori_of_whittaker_ne_zero h), mul_zero]
    by_contra c
    obtain ⟨y', hy', x', hx', e⟩ := exists_mul_iwahori_of_whittaker_ne_zero c
    exact h ⟨_, mul_mem (inv_mem hy) hy', _, mul_mem hx' (inv_mem hx), by rw [mul_assoc, ← mul_assoc y', ← e]; group⟩
theorem iwahoriWhittaker_fixed_iwahori : Fix v (.id _) (iwahoriSet₅ v m) (un N) := fun x hx g => by simpa [unipotentChar_eq_one_of_mem_iwahori hm hU (one_mem _)] using un_mul_mul_of_mem hm hU hN N.one_mem hx g
theorem un_mul_left_of_mem {y} (hy : y ∈ N) (g) : un N (y * g) = ch y * un N g := by simpa using un_mul_mul_of_mem hm hU hN hy (one_mem _) g
theorem op_left {A : Module.End ℂ (AdicGeneralLinear v m → ℂ)} (hA : ∀ y, Commute (LinearMap.funLeft ℂ ℂ (y * ·)) A) {y} (hy : y ∈ N) (g) : A (un N) (y * g) = ch y * A (un N) g := by
  have : LinearMap.funLeft ℂ ℂ (y * ·) (un N) = ch y • un N := funext (un_mul_left_of_mem hm hU hN hy)
  have e := congr($((hA y).eq) (un N) g)
  rwa [Module.End.mul_apply, Module.End.mul_apply, this, map_smul] at e
omit hU hN in
theorem E_left (i) (y : AdicGeneralLinear v m) : Commute (LinearMap.funLeft ℂ ℂ (y * ·)) (E hm (.id _) i) :=
  LinearMap.ext fun φ => funext fun g => by simp [E, eP, LinearMap.funLeft_apply, mul_assoc]
theorem kill (h0 : CompactUnipotentSubgroup 0 ≤ N) {i : Fin m} (hi : i.val ≠ 0) : eP v (.id _) i (un N) = 0 := by
  obtain ⟨a, l, R⟩ := ex_root (v := v) hm i
  have ai : a.val + 1 = i.val := by have := R.nx; have := Layer.succ_mod a; omega
  have nl : ‖l‖ = q v := by simp [R.nl, ← ai]
  have hJ := parahoricMean_fixed_parahoric (i := i) (iwahoriWhittaker_fixed_iwahori hm hU hN)
  have hl := fun y (hy : y ∈ N) => op_left hm hU hN (E_left hm i) hy 1
  have h1 : eP v (.id _) i (un N) 1 = 0 := by
    have := mt (Proofs₂.LocalHeckeEigenvalue₂.dif_iff adelic_analysis_basis_statement adelic_analysis_aux_one hU l).1 (nl ▸ hq.not_ge)
    push Not at this
    obtain ⟨x, hx, h⟩ := this
    have lx : ‖l * x‖ ≤ q v := by rw [norm_mul, nl]; exact mul_le_of_le_one_right q0.le hx
    have e := hl _ (h0 ⟨(X_uni ai (l * x)).1, X_mem R.ne (by simpa [← ai] using lx)⟩)
    have e' := hJ _ (X_mem R.ne (c := l * x) (by simpa [R.iff, R.ne.symm, ← R.nl, nl] using lx)) 1
    rw [mul_one, ch, (X_uni ai _).2] at e
    rw [one_mul] at e'
    exact by_contra fun c => h (by simpa using (mul_eq_right₀ c).1 (e.symm.trans e'))
  ext g
  by_contra c
  obtain ⟨x, hx, h⟩ := parahoricProjection_eq_smul_sum (v := v) hm i
  obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := .univ) (f := fun o => un N (g * x o)) fun e => c (by simp [h, e, -Fintype.sum_option])
  obtain ⟨y, hy, z, hz, e⟩ := exists_mul_iwahori_of_whittaker_ne_zero ho
  refine c ((hJ _ (hx o) g).symm.trans ?_)
  rw [MonoidHom.id_apply, e]
  exact (hJ _ (I_le hm i hz) y).trans (by simpa [E, h1] using hl y hy)
theorem zero {i : Fin m} (hi : i.val = 0) : eP v (.id _) i (un N) 1 = (q v + 1 : ℂ)⁻¹ := by
  obtain ⟨a, l, R⟩ := ex_root (v := v) hm i
  have (t : Res v) : un N (r a i l (s t)) = 0 := by_contra fun c => by
    obtain ⟨y, hy, z, hz, e⟩ := exists_mul_iwahori_of_whittaker_ne_zero c
    have hr := R.r_J (s_le t)
    have := (R.I_iff ((mul_mem_cancel_right (I_le hm i hz)).1 (e ▸ hr))).2 (by
      rw [hN hy a i (by rw [Fin.le_def]; omega), ite_eq_right R.ne]; simpa using R.l0)
    simpa [r_val R.ne R.l0] using (R.I_iff hr).1 (e ▸ mul_mem this hz)
  simp [R.form (iwahoriWhittaker_fixed_iwahori hm hU hN), T_apply, this, iwahoriWhittaker_one hm hU hN]

theorem bound (he : Even m) (h256 : 256 ≤ q v) (h0 : CompactUnipotentSubgroup 0 ≤ N) {x} (hx : N ≤ PointStabilizerSubgroup v x) (t) : ‖lay v (.id _) t (un N) 1 - 1‖ ≤ 1 / 2 := by
  have hI := Braid.top (v := v) fun a : Fin m => a.val
  have := hI.1.locallyCompactSpace_of_mem_nhds_of_group (hI.2.mem_nhds (IwahoriGroup m v).one_mem)
  have : R1Space (AdicGeneralLinear v m) := have : RegularSpace (AdicGeneralLinear v m) := IsTopologicalGroup.regularSpace _; inferInstance
  borelize (AdicGeneralLinear v m)
  let μ : Measure (AdicGeneralLinear v m) := Measure.haar.inv
  obtain ⟨Θ, hΘ⟩ := ex_lp μ
  have ip {f g} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : inner ℂ (Θ f) (Θ g) = ∫ y, g y * conj (f y) ∂μ :=
    integral_congr_ae (by filter_upwards [hΘ f hf, hΘ g hg] with y h h'; simp [h, h'])
  have tr {f : AdicGeneralLinear v m → ℂ} (hf : MemLp f 2 μ) (x) : MemLp (fun y => f (y * x)) 2 μ := hf.comp_measurePreserving (measurePreserving_mul_right μ x)
  let V : Submodule ℂ (AdicGeneralLinear v m → ℂ) := ⟨⟨⟨{f | MemLp f 2 μ ∧ Fix v (.id _) (iwahoriSet₅ v m) f}, fun h h' => ⟨h.1.add h'.1, fun x hx g => congrArg₂ (· + ·) (h.2 x hx g) (h'.2 x hx g)⟩⟩,
    MemLp.zero, fun _ _ _ => rfl⟩, fun c _ h => ⟨h.1.const_smul c, fun x hx g => congrArg (c * ·) (h.2 x hx g)⟩⟩
  have S : Spc (.id _) V Θ := ⟨⟨he, hm, h256⟩, fun _ h => h.2, fun f h i => ⟨by
    obtain ⟨x, -, e⟩ := parahoricProjection_eq_smul_sum (v := v) hm i
    exact e _ _ f ▸ (memLp_finsetSum' _ fun _ _ => tr h.1 _).const_smul _, parahoricMean_fixed_iwahori hm h.2⟩, fun f hf g hg x =>
    (ip (tr hf.1 x) (tr hg.1 x)).trans ((integral_mul_right_eq_self (fun y => g y * conj (f y)) x).trans (ip hf.1 hg.1).symm)⟩
  have fx := iwahoriWhittaker_fixed_iwahori hm hU hN
  have hf : un N ∈ V := by
    refine ⟨Continuous.memLp_of_hasCompactSupport (IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_))
      (.intro ((Braid.top x).1.mul hI.1) fun g hg => by_contra fun c => ?_), fx⟩
    · filter_upwards [(hI.2.preimage (continuous_const_mul g⁻¹)).mem_nhds (by rw [Set.mem_preimage, inv_mul_cancel]; exact (IwahoriGroup m v).one_mem)] with y hy
      simpa using fx _ hy g
    · obtain ⟨y, hy, z, hz, rfl⟩ := exists_mul_iwahori_of_whittaker_ne_zero c
      exact hg (Set.mul_mem_mul (hx hy) hz)
  have n0 : 0 < ‖Θ (un N)‖ := norm_pos_iff.2 fun e => by
    refine (hI.2.measure_pos μ ⟨1, (IwahoriGroup m v).one_mem⟩).ne' (measure_mono_null (fun y hy => ?_) ((hΘ _ hf.1).symm.trans (e ▸ Lp.coeFn_zero ..)))
    have := fx y hy 1
    rw [one_mul, iwahoriWhittaker_one hm hU hN] at this
    exact fun c => one_ne_zero (this.symm.trans c)
  have isq (w : Lp ℂ 2 μ) : inner ℂ w w = (‖w‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K w
  have key {A : Module.End ℂ (AdicGeneralLinear v m → ℂ)} (hA : ∀ y, Commute (LinearMap.funLeft ℂ ℂ (y * ·)) A) (h : A (un N) ∈ V) :
      inner ℂ (Θ (un N)) (Θ (A (un N))) = A (un N) 1 * ‖Θ (un N)‖ ^ 2 := by
    rw [← isq, ip hf.1 h.1, ip hf.1 hf.1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    by_cases c : un N g = 0
    · simp [c]
    obtain ⟨y, hy, z, hz, rfl⟩ := exists_mul_iwahori_of_whittaker_ne_zero c
    have := h.2 z hz 1
    simp only [one_mul, MonoidHom.id_apply] at this
    simp only [op_left hm hU hN hA hy, this, iwahoriWhittaker_mul_eq_char hm hU hN hy hz]; ring
  let o : Fin m := ⟨0, by omega⟩
  have e0 : ‖Θ (eP v (.id _) o (un N))‖ ≤ 1 / 4 * ‖Θ (un N)‖ := by
    have a := S.half hf hf o
    rw [isq, ← inner_conj_symm] at a
    have b := congr(‖$(a.trans (congrArg _ (key (E_left hm o) (S.mem _ hf o))))‖)
    have c : ‖E hm (.id _) o (un N) 1‖ ≤ 16⁻¹ := by
      change ‖eP _ _ _ _ _‖ ≤ _
      rw [zero hm hU hN rfl, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real]
      exact inv_anti₀ (by norm_num) (le_trans (by linarith) (le_abs_self _))
    simp only [norm_pow, Complex.norm_real, norm_norm, RCLike.norm_conj, norm_mul] at b
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [b]; nlinarith [sq_nonneg ‖Θ (un N)‖]
  have b := ((S.main hf 0).2.2.2 fun i hi => kill hm hU hN h0 hi.pos.ne').2 t t.zero_le
  rw [Finset.sum_eq_single o (fun i _ hi => by simp [kill hm hU hN h0 (mt (Fin.ext (b := o)) hi)]) (by simp)] at b
  have c := norm_inner_le_norm (𝕜 := ℂ) (Θ (un N)) (Θ (lay v (.id _) t (un N)) - Θ (un N))
  rw [inner_sub_right, layer_eq₂ hm, key (fun y => Layer.L_comm (E_left hm · y) t) (by rw [← layer_eq₂]; exact (S.main hf t).1), isq, ← layer_eq₂ hm] at c
  have d : ‖lay v (.id _) t (un N) 1 - 1‖ * ‖Θ (un N)‖ ^ 2 ≤ _ := le_of_eq_of_le (by rw [← sub_one_mul]; simp) c
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero] at b
  change ‖_ - Θ (un N)‖ ≤ _ at b
  refine le_of_mul_le_mul_right (d.trans ?_) (pow_pos n0 2)
  nlinarith
end IwahoriWhittaker
open IwahoriWhittaker Braid GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds

theorem steinbergTwistSinglePlace_holds (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : SteinbergTwistSinglePlace k := fun v m he hm hU h256 => by
  refine ⟨fun y g hy => un_mul_left_of_mem hm hU le_rfl hy g, iwahoriWhittaker_fixed_iwahori hm hU le_rfl, iwahoriWhittaker_one hm hU le_rfl, fun i hi => kill hm hU le_rfl inf_le_left hi, fun t => ?_⟩
  obtain ⟨ι, _, c, x, -, h⟩ := braid_layer_combination (v := v) he hm t
  have ev (g : AdicGeneralLinear v m) : ∀ᶠ M in atTop, un (CompactUnipotentSubgroup M) g = un (UpperUnipotentGroup₂ m v) g := by
    by_cases e : ∃ y ∈ UpperUnipotentGroup₂ m v, ∃ x ∈ IwahoriGroup m v, g = y * x
    · obtain ⟨y, hy, z, hz, rfl⟩ := e
      have := (tendsto_rpow_atTop_of_base_gt_one _ (hq (v := v))).comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
      filter_upwards [eventually_ge_atTop 0, eventually_all.2 fun a => eventually_all.2 fun b => this.eventually_ge_atTop ‖y.val a b‖] with M h0 h1
      rw [iwahoriWhittaker_mul_eq_char hm hU (N := CompactUnipotentSubgroup M) inf_le_left (mem_compactUnipotentSubgroup_of_norm_le hm h0 hy h1) hz, iwahoriWhittaker_mul_eq_char hm hU le_rfl hy hz]
    · refine .of_forall fun M => (by_contra fun c => ?_ : _ = (0 : ℂ)).trans (not_not.1 (mt exists_mul_iwahori_of_whittaker_ne_zero e)).symm
      obtain ⟨y, hy, z⟩ := exists_mul_iwahori_of_whittaker_ne_zero c
      exact e ⟨y, hy.1, z⟩
  obtain ⟨M, h0, h1⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun o => ev (x o))).exists
  have := bound hm hU (N := CompactUnipotentSubgroup M) inf_le_left he h256 (fun y hy => ⟨hy.1, hy.2.1, fun a b => ?_⟩) inf_le_right t
  · have e := (h _ _ _ (iwahoriWhittaker_fixed_iwahori hm hU (N := CompactUnipotentSubgroup M) inf_le_left)).1
    have e' := (h _ _ _ (iwahoriWhittaker_fixed_iwahori hm hU (N := UpperUnipotentGroup₂ m v) le_rfl)).1
    beta_reduce at e e'
    change ‖lay v (.id _) t (un (UpperUnipotentGroup₂ m v)) 1 - 1‖ ≤ _
    simpa only [e, e', one_mul, MonoidHom.id_apply, h1] using this
  rcases le_or_gt b a with e | e
  · rw [hy.1 a b e]; exact (CompactUnipotentSubgroup M).one_mem.2.2 a b
  have : (a.val : ℝ) ≤ b.val := by exact_mod_cast e.le
  refine (hy.2.2 a b).trans ((exp_le hm).2 ?_)
  have := mul_nonneg (mul_nonneg h0 m.cast_nonneg) (sub_nonneg.2 this)
  beta_reduce; linarith

end GeneralLinearForms.Steinberg
