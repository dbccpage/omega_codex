import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.EulerProductLogarithm
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.AdelicEulerProduct

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump zInf intAt muAt FarRight placeNormNegPow)
open GeneralLinearForms.Arcs.LocalHaarMeasure GeneralLinearForms.Arcs.MatrixEulerProduct

namespace EulerP
variable {r : ℕ} {v : Pl ℚ}

theorem continuous_localKernel₂ {c : ℕ → ℂ} {i : ℕ} (A : KvApi r v c i) : Continuous (kv v c i : AdicGeneralLinear v r → ℂ) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ (RamanujanBound.Statement.maximalCompact r v : Set (AdicGeneralLinear v r)) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (RamanujanBound.Cusp.Bounded.isOpen_maximalCompact.mem_nhds (by simp))
  filter_upwards [this] with y hy
  rw [← ((A.inv _ hy).2 x).2, mul_inv_cancel_left]

theorem continuous_apow (s : ℂ) : Continuous (absPow₂ s : AdicGeneralLinear v r → ℂ) :=
  (continuous_ofReal.comp Units.continuous_val.matrix_det.norm).cpow continuous_const fun x =>
    ofReal_mem_slitPlane.2 (norm_pos_iff.2 (det_ne x))

theorem power_eq_exp_logDet (w : ℂ) (y : G ℚ r) : Grand.Edge.power w y = cexp (w * lnd y) := by
  have : RamanujanBound.Change.detPos y = -lnd y := by rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
  simp [Grand.Edge.power, this]

theorem convolutionAt_eq (k : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ) (F : Fn r) : convolutionAt v (k v) F = opv k F v := funext fun _ => Arcs.LocalHaarMeasure.int _

theorem fix_off {T : Finset (Pl ℚ)} {F : Fn r} (hc : Continuous F) (hF : SphOff T F) {y : G ℚ r} (g : G ℚ r) (h1 : glInfiniteComponent y = 1) (h2 : ∀ v ∈ T, gv v y = 1)
    (h3 : ∀ v, gv v y ∈ KO v r) : F (g * y) = F g := by
  have C := adelicAnalysis_aux_three_holds ℚ r
  refine C.lev (T : Set (Pl ℚ))ᶜ 1 F hc (fun v hv z g hz => ?_) y g ⟨by simp [h1], fun v hv => h2 v (by simpa using hv), fun v => ⟨h3 v, fun a b => ?_⟩⟩
  · have J := C.jF v (gv v z)
    have : z = finitePlaceEmbedding v (gv v z) := C.ext _ _ (J.1.symm ▸ Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))) fun w => by
      by_cases e : w = v
      · subst e; exact J.2.1.symm
      · rw [J.2.2 w e]; exact hz.2.1 w e
    rw [this]
    exact hF v hv _ (hz.2.2 v).1 g
  ·
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (((adelic_analysis_basis_statement ℚ).nrm v _).2.2 _).2.trans (max_le ?_ ?_)
    · simpa using ((C.ko v _).1 (h3 v) a b).1
    · rw [one_apply]; split_ifs <;> simp

end EulerP
open EulerP

theorem s_euler (hkv : GodementJacquetKernelStatement) (hker : St_ker) : St_euler := by
  intro r hr T c B κ F e E s hc hB hF hT hs h1 h2 hE
  let c' : Coef := fun i v => if v ∈ T then 0 else c i v
  have hc' : ∀ i v, ‖c' i v‖ ≤ 1 := fun i v => by
    simp only [c']
    split_ifs with h
    exacts [by simp, hc i v h]
  have A := fun v => hkv r hr v (c' · v) (r + 1)
  have hκ : ∀ v ∉ T, κ v = kv v (c' · v) (r + 1) := fun v hv => by simp only [c', if_neg hv]; exact (h2 v hv).1
  let k : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ := fun v x => κ v x * absPow₂ s x
  let k₀ : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ := fun v x => kv v (c' · v) (r + 1) x * absPow₂ s x
  have e0 : ∀ v ∉ T, k v = k₀ v := fun v hv => by simp only [k, k₀, hκ v hv]
  have c0 : ∀ v, Continuous (k₀ v) := fun v => (continuous_localKernel₂ (A v)).mul (continuous_apow s)
  have o0 : ∀ v, ∀ a ∈ RamanujanBound.Statement.maximalCompact r v, k₀ v a = 1 := fun v a ha => by
    simp [k₀, absPow₂, ((A v).inv a ha).1, (mem_K.1 ha).2]
  have ck : ∀ v, Continuous (k v) := fun v => by
    by_cases hv : v ∈ T
    exacts [(h1 v hv).1.mul (continuous_apow s), e0 v hv ▸ c0 v]
  have ik : ∀ v, Integrable (k v) (muAt r v) := fun v => by
    by_cases hv : v ∈ T
    exacts [(h1 v hv).2, e0 v hv ▸ ((A v).int (fun l => hc' l v) s hs).1]
  have i0 : Integrable (gl k₀ (archimedeanZetaIntegrand B s)) Measure.haar := by
    have := (hker r hr ∅ ⟨B, hB, fun _ => 0, fun _ => ⟨.const 0, .zero⟩⟩ c' fun i v _ => hc' i v).2.2.2.2 s hs
    refine this.congr (Eventually.of_forall fun x => ?_)
    refine Eq.trans ?_ (gl_power (T := ∅) (k := fun v => kv v (c' · v) (r + 1)) (fun v _ a ha => ((A v).inv a ha).1) s x).symm
    rw [power_eq_exp_logDet]
    simp only [ker, Finset.notMem_empty, if_false]
    rfl
  have i1 := int_gl o0 c0 ck (continuous_archimedeanZetaIntegrand hB) ik i0 T
  have e1 : (fun v => if v ∈ T then k v else k₀ v) = k := funext fun v => by
    split_ifs with hv
    exacts [rfl, (e0 v hv).symm]
  rw [e1] at i1
  have M := EulerP.main (T := T) (fun v hv a ha => e0 v hv ▸ o0 v a ha) ck ik (continuous_archimedeanZetaIntegrand hB)
    (by rw [kerS_empty, integrable_indicator_iff Grand.Cusp.isOpen_unitsOff.measurableSet]; exact Arcs.CuspClassStability.integrable_inf hB s) i1
    (F := F) ⟨hF.cont, hF.bdd⟩ (fun y g a b d => fix_off hF.cont hT g a b fun v => Grand.Cusp.mem_unitsOff.1 d v (by simp))
    (fun v hv g hg => convolutionAt_eq k F ▸ (h2 v hv).2 g hg) hE
  rw [kerS_empty, int_ind] at M
  have e2 : (fun v => convolutionAt v fun x => κ v x * absPow₂ s x) = fun v h => opv k h v := funext fun v => funext fun h => convolutionAt_eq k h
  rw [e2, zInf, sub_add_cancel]
  simp only [one_mul]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) M
  refine congrArg (· * F x) ?_
  rw [← power_eq_exp_logDet]
  exact (gl_power (T := T) (k := κ) (fun v hv a ha => hκ v hv ▸ ((A v).inv a ha).1) s x).symm

namespace EulerP
variable {r : ℕ} {v : Pl ℚ}

theorem hasSum_ord {f : AdicGeneralLinear v r → ℂ} (hf : Integrable f (muAt r v)) (h0 : ∀ x, f x ≠ 0 → IsIntegralAt₂ x) :
    HasSum (fun j : ℕ => intAt fun x : AdicGeneralLinear v r => if ordDet x = j then f x else 0) (intAt f) := by
  have hm : ∀ j : ℕ, MeasurableSet {x : AdicGeneralLinear v r | ordDet x = j} := fun j => (lc_ord.isOpen_fiber (j : ℤ)).measurableSet
  have h := hasSum_integral_iUnion (μ := muAt r v) (f := f) hm
    (fun i j hij => Set.disjoint_left.2 fun x (a : ordDet x = i) (b : ordDet x = j) => hij (by exact_mod_cast a.symm.trans b)) hf.integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    by_contra e
    exact hx (Set.mem_iUnion.2 ⟨(ordDet x).toNat, (Int.toNat_of_nonneg (ord_nonneg (det_ne x) (norm_det_le _ (h0 x e)))).symm⟩)] at h
  simp only [Arcs.LocalHaarMeasure.int]
  convert h using 2 with j
  rw [← integral_indicator (hm j)]
  congr 1
  funext x
  simp [Set.indicator_apply]

theorem isBoundedContinuous_whittakerFunction {n : ℕ} {φ : Fn n} (h : Bc φ) : Bc (whittakerFunction φ) := by
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  obtain ⟨C, hC⟩ := h.bdd
  have := hL (BoundedContinuousFunction.ofNormedAddCommGroup φ h.cont C hC)
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at this
  rw [whittakerFunction, ← this]
  exact ⟨BoundedContinuousFunction.continuous _, _, BoundedContinuousFunction.norm_coe_le_norm _⟩

theorem whittakerFunction_zero {n : ℕ} : whittakerFunction (0 : Fn n) = 0 := by
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  have := hL 0
  rw [map_zero] at this
  exact this.symm

theorem up_mem_maximalCompact {x : AdicGeneralLinear v r} (hx : x ∈ KO v r) : up r.le_succ x ∈ KO v (r + 1) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, Proofs₂.BandIdentityComparison.map_up _ _ y⟩

theorem up_mul (g : G ℚ r) (x : AdicGeneralLinear v r) : up r.le_succ (g * finitePlaceEmbedding v x) = up r.le_succ g * finitePlaceEmbedding v (up r.le_succ x) := by
  rw [map_mul, Proofs₂.RankinSelbergPairLocalFactors.up_jFin]

theorem qpow_shift_pow (s : ℂ) (j : ℕ) : placeNormNegPow v (s - 1 + r / 2) ^ j = qs v s ^ j * (q v ^ ((j : ℝ) * (1 - r / 2)) : ℝ) := by
  have h2 : 2 ≤ q v := (numberFieldPlaces_residueCard_holds ℚ).1 v
  have h0 : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q v ≠ 0)
  have e : placeNormNegPow v (s - 1 + r / 2) = (q v : ℂ) ^ (-(s - 1 + r / 2)) := rfl
  rw [e, qs, ofReal_cpow (by linarith), ← cpow_nat_mul, ← cpow_nat_mul, ← cpow_add _ _ h0]
  congr 1
  push_cast
  ring

theorem local_factor (hr : 1 ≤ r) (hkv : GodementJacquetKernelStatement) {c e : ℕ → ℂ} (hc : ∀ i, ‖c i‖ = 1) {X s : ℂ} (hX : ‖X‖ ≤ 1) (hs : r + 2 ≤ s.re)
    {φ : Fn (r + 1)} (hφ : Bc φ) (g : G ℚ r) (he : ∀ j, eulerFactorCoeff v c j (loc v φ (up r.le_succ g)) = e j * loc v φ (up r.le_succ g) 1) :
    convolutionAt v (fun x => kv v (fun l => X * c l) (r + 1) x * absPow₂ (s - 1 + r / 2) x) (fun h => whittakerFunction φ (up r.le_succ h)) g =
      (∑' j, (X * qs v s) ^ j * e j) * whittakerFunction φ (up r.le_succ g) := by
  have A := hkv r hr v (fun l => X * c l) (r + 1)
  have hw := isBoundedContinuous_whittakerFunction hφ
  obtain ⟨C, hC⟩ := hw.bdd
  have hi := (A.int (fun l => by rw [norm_mul, hc, mul_one]; exact hX) (s - 1 + r / 2) (by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp; linarith)).1
  have hm : Continuous fun x : AdicGeneralLinear v r => whittakerFunction φ (up r.le_succ (g * finitePlaceEmbedding v x)) :=
    hw.cont.comp ((Proofs₂.LastRowFamilies.cont_up _).comp (continuous_const.mul RamanujanBound.Cusp.continuous_matrixAt))
  have h := hasSum_ord (hi.mul_bdd hm.aestronglyMeasurable (Eventually.of_forall fun x => hC _)) fun x hx =>
    A.supp x (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  rw [← tsum_mul_right]
  refine h.tsum_eq.symm.trans (tsum_congr fun j => ?_)
  have e1 : whittakerFunction φ (up r.le_succ g) = loc v φ (up r.le_succ g) 1 := by rw [loc, map_one, mul_one]
  rw [e1, mul_assoc, ← he, eulerFactorCoeff, mul_pow, ← mul_assoc, mul_assoc (X ^ j), ← qpow_shift_pow, Arcs.LocalHaarMeasure.int, Arcs.LocalHaarMeasure.int, ← integral_const_mul]
  congr 1
  funext x
  split_ifs with hx
  · have e2 : absPow₂ (s - 1 + r / 2) x = placeNormNegPow v (s - 1 + r / 2) ^ ordDet x := cpow_ord (det_ne x)
    rw [(hkv r hr v c (r + 1)).scale, e2, hx, up_mul, loc, Int.toNat_natCast, zpow_natCast]
    ring
  · rw [mul_zero]

theorem foldr_congr {α β : Type} {f f' : α → β → β} (b : β) : ∀ L : List α, (∀ a ∈ L, f a = f' a) → L.foldr f b = L.foldr f' b
  | [], _ => rfl
  | a :: L, h => by rw [List.foldr_cons, List.foldr_cons, h a (by simp), foldr_congr b L fun a' h' => h a' (by simp [h'])]

theorem tr_le {n : ℕ} {σ : Class n} (A : CuspidalClassProperties σ) (v : Pl ℚ) : ‖σ.tr v‖ ≤ n := by
  by_cases h : σ.sat v = 0
  · simp [Class.tr, h]
  · refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_congr rfl (A.unit v).1]
    simp [(A.unit v).2 h]

end EulerP

theorem s_factor (hloc : St_local) (hcl : St_class) (hkv : GodementJacquetKernelStatement) (heu : St_euler) (hun : St_unram) : St_factor := by
  intro r hr
  obtain ⟨C₀, hC₀⟩ := hun r hr
  have hq : ∀ v : Pl ℚ, 1 ≤ q v := fun v => one_le_two.trans ((numberFieldPlaces_residueCard_holds ℚ).1 v)
  have hsum := number_field_places_second_quadratic_statement ℚ
  set C := |C₀| + 1 with hC
  have C0 : 0 < C := by positivity
  have hfin : ∀ᶠ v : Pl ℚ in cofinite, 4 * C ≤ q v := by
    filter_upwards [(hsum 2 one_lt_two).tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (by positivity : 0 < 4 * C) (-2)))] with v hv
    by_contra h
    exact hv.not_ge (Real.rpow_le_rpow_of_nonpos (by linarith [hq v]) (not_le.1 h).le (by norm_num))
  refine ⟨(eventually_cofinite.1 hfin).toFinset, fun S hS c hc w hw => ?_⟩
  have A := (hcl (r + 1) (by omega)).1
  have hex : ∀ (σ : Class (r + 1)) (v : Pl ℚ), ∃ e : ℕ → ℂ, e 0 = 1 ∧ (∀ j, ‖e j‖ ≤ C ^ j) ∧ (v ∉ S → e 1 = (∑ i ∈ Finset.range (r + 1), c i v) * σ.tr v ∧
      (σ.sat v ≠ 0 → ∀ W : AdicGeneralLinear v (r + 1) → ℂ, IsSph v (σ.sat v) W → ∀ j, eulerFactorCoeff v (c · v) j W = e j * W 1)) := fun σ v => by
    by_cases h : v ∉ S ∧ σ.sat v ≠ 0
    · obtain ⟨e, a, b, d, f⟩ := hC₀ v (σ.sat v) (c · v) (((A σ).unit v).2 h.2) ((A σ).unit v).1 fun i => hc i v h.1
      refine ⟨e, a, fun j => (d j).trans ((le_abs_self _).trans ?_), fun _ => ⟨b, fun _ => f⟩⟩
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) j
    · refine ⟨fun j => 0 ^ j, pow_zero _, fun j => ?_, fun hv => ?_⟩
      · rw [norm_pow, norm_zero]; exact pow_le_pow_left₀ le_rfl C0.le j
      · have : σ.sat v = 0 := by by_contra e; exact h ⟨hv, e⟩
        exact ⟨by simp [Class.tr, this], fun e => (e this).elim⟩
  choose e e0 eb ee using hex
  have hT : ∀ v ∉ insert w S, v ≠ w ∧ v ∉ S := fun v hv => by simpa [not_or] using hv
  obtain ⟨D, d1, d2, ⟨L, d3⟩, d4⟩ := EulerP.prod (fun v : Pl ℚ => q v) hq hsum C C0.le (insert w S)
    (fun v hv => by by_contra h; exact (hT v hv).2 (hS (by simpa using h))) e e0 eb
    (fun σ v => ((listB r c v).sum * conj (σ.tr v)).re) (fun v => ‖(listB r c v).sum‖ * (r + 1 : ℕ))
    (fun σ v => (abs_re_le_norm _).trans (by
      rw [norm_mul, norm_conj]; exact mul_le_mul_of_nonneg_left (tr_le (A σ) v) (norm_nonneg _)))
    (fun σ v hv => by
      rw [(ee σ v (hT v hv).2).1, ← conj_re (_ * σ.tr v), map_mul, map_sum]
      rfl)
  refine ⟨D, d1, d2, ⟨L, fun σ _ s hs => d3 σ s hs.1⟩, r + 2, fun s hs K σ φ hφ hsp => ?_⟩
  by_cases h0 : φ = 0
  · simp [h0, zI, zeta, whittakerFunction_zero]
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hb : Bc φ := hφ.toFa.toAu.toBc
  have hw' := isBoundedContinuous_whittakerFunction hb
  have hs' : (r : ℝ) + 1 ≤ (s - 1 + r / 2).re := by simp; linarith
  have key : ∀ (X E : ℂ) (c' : Coef), ‖X‖ ≤ 1 → (∀ i, c' i w = c i w) → (∀ i, ∀ v ∉ insert w S, c' i v = X * c i v) →
      HasProd (fun v => if v ∈ insert w S then 1 else ∑' j, (X * qs v s) ^ j * e σ v j) E →
      zI S K c' φ s = E * zInf K.B (s - 1 + r / 2 - (r - 1) / 2) ((insert w S).toList.foldr (fun v => convolutionAt v fun x =>
        (if v ∈ S then K.κ v x else kv v (c · v) (r + 1) x) * absPow₂ (s - 1 + r / 2) x) fun h => whittakerFunction φ (up r.le_succ h)) 1 := by
    intro X E c' hX a b hE
    have := heu r hr (insert w S) c' K.B (fun v x => if v ∈ S then K.κ v x else kv v (c' · v) (r + 1) x) (fun h => whittakerFunction φ (up r.le_succ h)) _ E
      (s - 1 + r / 2) (fun i v hv => by rw [b i v hv, norm_mul, hc i v (hT v hv).2, mul_one]; exact hX) K.bump
      ⟨hw'.cont.comp (Proofs₂.LastRowFamilies.cont_up _), hw'.bdd.imp fun _ h _ => h _⟩ (fun v hv x hx g => ?_) hs' (fun v hv => ?_) (fun v hv => ?_) hE
    · refine this.trans ?_
      rw [foldr_congr _ _ fun v hv => ?_]
      rcases Finset.mem_insert.1 (Finset.mem_toList.1 hv) with rfl | h
      · simp only [a]
      · simp only [if_pos h]
    · show whittakerFunction φ _ = whittakerFunction φ _
      rw [up_mul, whittakerFunction, ← (s_Rw_St_co1 ℚ (r + 1) 1).rt]
      congr 1
      exact funext fun y => hsp v hv _ (up_mem_maximalCompact hx) y
    · by_cases h : v ∈ S
      · simp only [if_pos h]
        exact ⟨(K.step v).1.continuous, ((K.step v).1.continuous.mul (continuous_apow _)).integrable_of_hasCompactSupport (K.step v).2.mul_right⟩
      · obtain rfl := (Finset.mem_insert.1 hv).resolve_right h
        simp only [if_neg h, a]
        exact ⟨continuous_localKernel₂ (hkv r hr _ _ _), ((hkv r hr _ _ _).int (fun l => (hc l _ h).le) _ hs').1⟩
    · have h := (hT v hv).2
      simp only [if_neg h, true_and, b _ v hv]
      intro g hg
      have hsat := σ.sph v φ h0 hφ (hsp v hv)
      have hg' : gv v (up r.le_succ g) = 1 := (Proofs₂.BandIdentityComparison.map_up _ _ g).trans ((congrArg _ hg).trans (map_one _))
      exact local_factor hr hkv (fun i => hc i v h) hX hs.le hb g
        ((ee σ v h).2 (fun z => by simpa [z] using hsat.1) _ ((hloc.wh v r φ _ hφ.toFa.toAu hg').2 _ hsat))
  rw [key 1 (D σ s) c norm_one.le (fun _ => rfl) (fun _ _ _ => (one_mul _).symm) (by simp only [one_mul]; exact d4 σ s (by linarith)),
    key 0 1 (only w c) (by simp) (fun _ => if_pos rfl) (fun i v hv => by rw [only, if_neg (hT v hv).1, zero_mul]) ?_, one_mul]
  convert hasProd_one with v
  split_ifs
  · rfl
  · rw [tsum_eq_single 0 fun j hj => by simp [hj]]
    simp [e0]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
