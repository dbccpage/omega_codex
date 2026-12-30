import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.UnramifiedKernel.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.IndependentSubfamily.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au}
def nearOneFilter₃ (X : ClosedCurveField p) : Filter X.Au where
  sets := {A | HoldsNearIdentity₃ X (· ∈ A)}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, h, k⟩ l => ⟨S, h, fun s hs => l (k s hs)⟩
  inter_sets := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, h.union h', fun s hs => ⟨k s (Fx_le_Fx_of_subset Set.subset_union_left hs), k' s (Fx_le_Fx_of_subset Set.subset_union_right hs)⟩⟩
theorem nearOne_iff_eventually {P : X.Au → Prop} : HoldsNearIdentity₃ X P ↔ ∀ᶠ s in nearOneFilter₃ X, P s := Iff.rfl
theorem tendsto_res_nearOneFilter : Tendsto X.res (nearOneFilter₃ X) (𝓝 1) := fun A h => by
  obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset A).1 h
  exact ⟨X.c '' T, T.finite_toSet.image _, fun s hs => hT _ fun x hx => X.c.injective ((c_res_eq_apply_c s x).trans (mem_Fx_iff_forall_apply_eq.1 hs _ ⟨x, hx, rfl⟩))⟩
def twistedConstAction (s : X.Au) : ℂ_[p] →+ ℂ_[p] := (AddMonoidHom.mulLeft (zC p (X.χ s))).comp (MulSemiringAction.toRingHom _ _ (X.res s)).toAddMonoidHom
theorem twistedConstAction_apply (s : X.Au) (x) : twistedConstAction s x = zC p (X.χ s) * X.res s • x := rfl
theorem galois_smul_mul_complex (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y := map_mul (MulSemiringAction.toRingHom _ _ σ) x y
theorem twistedConstAction_mul (a b : X.Au) (x) : twistedConstAction (a * b) x = twistedConstAction a (twistedConstAction b x) := by
  simp only [twistedConstAction_apply, map_mul, Units.val_mul]
  rw [galois_smul_mul_complex, galois_smul_zC, mul_assoc]
  exact congrArg _ (congrArg _ (mul_smul (X.res a : padicAbsGaloisGroup p) _ _))
theorem twistedAction_mul₃ (a : X.Au) (x y) : twistedConstAction a (x * y) = twistedConstAction a x * X.res a • y := by
  rw [twistedConstAction_apply, twistedConstAction_apply, galois_smul_mul_complex, mul_assoc]
theorem twistedConstAction_of_fixes_constants {a : X.Au} (h : a ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (x) : twistedConstAction a x = x := by
  rw [twistedConstAction_apply, chi_eq_one_of_mem_Fx_Cs h, res_eq_one_iff_fixes_Cs.2 h, Units.val_one, map_one, one_mul]
  exact one_smul (padicAbsGaloisGroup p) x
theorem norm_twistedConstAction_le (a : X.Au) (x) : ‖twistedConstAction a x‖ ≤ ‖x‖ := by
  rw [twistedConstAction_apply, norm_mul, norm_padicAbsGalois_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_zC_le_one _)
theorem tendsto_twistedConstAction (x : ℂ_[p]) : Tendsto (twistedConstAction · x) (nearOneFilter₃ X) (𝓝 x) := by
  have c : Continuous fun σ : padicAbsGaloisGroup p => zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) * σ • x :=
    (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp padicCyclotomicChar_cont).mul (continuous_padicAbsGalois_orbit x)
  exact (c.tendsto' 1 x (by rw [map_one, Units.val_one, map_one, one_mul]; exact one_smul (padicAbsGaloisGroup p) x)).comp tendsto_res_nearOneFilter
theorem coboundary_of_vanishing_on_geometric (t2 : T2) (hp : p ≠ 2) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {S : Set X.Ω} (fs : S.Finite) {k : X.Au → ℂ_[p]} (co : ∀ a ∈ X.PointwiseFixingSubgroup S, ∀ b ∈ X.PointwiseFixingSubgroup S, k (a * b) = k a + twistedConstAction a (k b))
    (ge : ∀ a ∈ X.PointwiseFixingSubgroup S, a ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → k a = 0) (sm : Tendsto k (nearOneFilter₃ X) (𝓝 0)) : ∃ c, ∀ a ∈ X.PointwiseFixingSubgroup S, k a = twistedConstAction a c - c := by
  let E := (X.PointwiseFixingSubgroup S).map X.res
  have op : ∀ S' : Set X.Ω, S'.Finite → ∀ᶠ σ in 𝓝 (1 : padicAbsGaloisGroup p), ∃ s ∈ X.PointwiseFixingSubgroup S', X.res s = σ := fun S' f => by
    obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V v).2.2.2 S' f
    exact mem_of_superset U.mem_nhds_one fun σ m => (hU σ m).imp fun s a => ⟨a.1, a.2.2⟩
  have o : IsOpen (E : Set (padicAbsGaloisGroup p)) := Subgroup.isOpen_of_mem_nhds _ (op S fs)
  have : CompactSpace E := isCompact_iff_compactSpace.1 (E.isClosed_of_isOpen o).isCompact
  choose f f1 f2 using fun e : E => e.2
  have wd : ∀ a ∈ X.PointwiseFixingSubgroup S, ∀ b ∈ X.PointwiseFixingSubgroup S, X.res a = X.res b → k b = k a := fun a ha b hb e => by
    have := co a ha _ (mul_mem (inv_mem ha) hb)
    rwa [mul_inv_cancel_left, ge _ (mul_mem (inv_mem ha) hb) (res_eq_one_iff_fixes_Cs.1 (by rw [map_mul, map_inv, e, inv_mul_cancel])), map_zero, add_zero] at this
  have c2 : ∀ a b : E, k (f (a * b)) = k (f a) + twistedConstAction (f a) (k (f b)) := fun a b =>
    (wd _ (mul_mem (f1 a) (f1 b)) _ (f1 _) (by rw [map_mul, f2, f2, f2]; rfl)).trans (co _ (f1 a) _ (f1 b))
  obtain ⟨c, hc⟩ := t2 p E E.subtype (k ∘ f) hp continuous_subtype_val (by rwa [E.range_subtype]) (Metric.continuous_iff'.2 fun a ε e => by
    obtain ⟨T, ft, hT⟩ := sm (Metric.ball_mem_nhds 0 e)
    have : Tendsto (fun x : E => (a⁻¹ * x).1) (𝓝 a) (𝓝 1) := (continuous_subtype_val.comp (continuous_const.mul continuous_id)).tendsto' _ _ (by simp)
    refine (this.eventually (op _ (fs.union ft))).mono fun x ⟨s, s1, s2⟩ => ?_
    have q := c2 a (a⁻¹ * x)
    rw [mul_inv_cancel_left, wd s (Fx_le_Fx_of_subset Set.subset_union_left s1) _ (f1 _) (s2.trans (f2 _).symm)] at q
    rw [dist_eq_norm, Function.comp, Function.comp, q, add_sub_cancel_left]
    exact (norm_twistedConstAction_le _ _).trans_lt (mem_ball_zero_iff.1 (hT s (Fx_le_Fx_of_subset Set.subset_union_right s1))))
    fun a b => ⟨(c2 a b).trans (by rw [twistedConstAction_apply, ClosedCurveField.χ, MonoidHom.comp_apply, f2]; rfl), fun e => ge _ (f1 a) (res_eq_one_iff_fixes_Cs.1 ((f2 a).trans e))⟩
  exact ⟨c, fun a ha => (wd _ (f1 ⟨_, a, ha, rfl⟩) a ha (f2 _)).trans (hc ⟨_, a, ha, rfl⟩)⟩
theorem eval_sum_smul_of_mem {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {ι : Type} [Fintype ι] (a : ι → Qb p) {G : ι → X.Ω} (h : ∀ i, G i ∈ V) : ∑ i, a i • G i ∈ V ∧ X.ev V (∑ i, a i • G i) = ∑ i, a i * X.ev V (G i) := by
  simp only [Algebra.smul_def, ← c_eq_algebraMap₂]
  exact ⟨sum_mem fun i _ => mul_mem (c_mem_valuationSubring v _) (h i), (place_ev_sum v _ _ fun i _ => mul_mem (c_mem_valuationSubring v _) (h i)).trans (Finset.sum_congr rfl fun i _ => place_ev_c_mul v _ (h i))⟩
theorem logarithmic_form_eq_form_of_class (hp : p ≠ 2) {M : IntermediateField (Qb p) X.Ω} {g : ℕ} (tM : t ∈ M) (nB : B.Nonempty) (gn : IsFunctionFieldOfGenus (Qb p) M g) (h : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (n := 0) 1) :
    (∃ (n : ℕ) (G : Fin n → X.Ω), ∀ f, ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) f → f ∈ Submodule.span (Qb p) (Set.range G)) ∧ ∀ F, ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) F → ∃ l ∈ unipotentHomSpace h, ∀ W ∈ X.PP t Bᶜ, cr X t 1 l W = X.ev W F := by
  obtain ⟨n, V, s, x, rp, cg, xM, sur, -⟩ := inertia_presentation_of_base padicSimpson_w0 curveGroupComparison_holds p X hp t B M g tM nB gn h
  obtain ⟨G, lg, sp⟩ := logarithmicFormsExist_of_hypotheses padicSimpson_w0 curveGroupComparison_holds p X hp t B M g tM nB gn h n V rp
  obtain ⟨b, -, hb⟩ := (fv_holds p X hp t B M g tM nB gn h).2
  refine ⟨⟨_, G, sp⟩, ?_⟩
  have Jt : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup {t} := Fx_le_Fx_of_subset (by simpa)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    obtain ⟨b, hb⟩ := nB
    obtain ⟨W, y⟩ := (((ev_holds₂ p X hp).2 t h.1).2.1 b).1
    obtain ⟨i, -⟩ := rp.2 W _ _ (.inl ⟨PP_mono (by simpa) y, rfl, rfl⟩)
    exact Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let Φ := cornerLinearMap (corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds) hp h
  let P : unipotentHomSpace h →ₗ[ℂ_[p]] (Ix g → ℂ_[p]) := LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _
  let P' : unipotentHomSpace h →ₗ[ℂ_[p]] (Fin m → ℂ_[p]) := LinearMap.funLeft _ _ (s ∘ Fin.succ) ∘ₗ Submodule.subtype _
  let T : Submodule ℂ_[p] (X.PP t Bᶜ → ℂ_[p]) := Submodule.span _ (Set.range fun i W => X.ev W (G i))
  have mT (F) (hF : ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) F) : (fun W : X.PP t Bᶜ => (X.ev W F : ℂ_[p])) ∈ T := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp F hF)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => a i, funext fun W => ?_⟩
    rw [(eval_sum_smul_of_mem W.2.1 a fun i => (lg i).2.1 W W.2).2, coe_Qb_eq_algebraMap, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl
  have : FiniteDimensional ℂ_[p] T := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have le : (LinearMap.ker Φ).map P ≤ Submodule.span ℂ_[p] (Set.range fun i => b i ∘ x) := by
    rintro _ ⟨l, e, rfl⟩
    obtain ⟨a, ha⟩ := (hb l).1 ⟨l.2, fun W w => congrFun e ⟨W, w⟩⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, funext fun i => Eq.trans (by simp) (ha _ (xM i)).symm⟩
  obtain ⟨-, on⟩ := finrank_eq_and_range_eq_of_count P P' Φ T (g := g) (m := m) (by simp) (by simp) ((finrank_range_le_card _).trans (by simp)) (fun ⟨α, r⟩ => by
    obtain ⟨l, a, b, c⟩ := sur α (Fin.cons (-∑ i, r i) r) (by simp [Fin.sum_univ_succ])
    exact ⟨⟨l, a⟩, Prod.ext b (funext fun i => congrFun c i.succ)⟩) (by
    rintro _ ⟨l, rfl⟩
    obtain ⟨k, a, H, h1, h2, -⟩ := hv_holds₂ p X hp t B _ l l.2 Jt nB
    convert T.sum_mem (t := Finset.univ) fun i _ => T.smul_mem (a i) (mT _ (h1 i)) using 1
    exact funext fun W => (h2 W W.2).trans (by simp))
    (fun l e => funext fun i => f3_res hp l.2 Jt nB (fun W w => congrFun e ⟨W, w⟩) _ (pl_of_pm_homomorphismSpace (rp.1 i.succ).choose_spec.choose_spec) _ (cg _).1 (cg _).2.1)
    ((Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans (by simp)))
  intro F hF
  obtain ⟨l, e⟩ : _ ∈ LinearMap.range Φ := on ▸ mT F hF
  exact ⟨l, l.2, fun W w => congrFun e ⟨W, w⟩⟩
def twistedMapAction (s : X.Au) (l : X.Au → ℂ_[p]) (g : X.Au) : ℂ_[p] := twistedConstAction s (l (s⁻¹ * g * s))
variable {T : Set X.Ω}
theorem mem_fixing_union_iff₂ {S : Set X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup (S ∪ T) ↔ s ∈ X.PointwiseFixingSubgroup S ∧ s ∈ X.PointwiseFixingSubgroup T := by rw [Fx_union_eq_inf, Subgroup.mem_inf]
theorem cuspWeight_A {h : IsUnramifiedContinuousRep X t B J (n := 0) 1} {l} : l ∈ unipotentHomSpace h ↔ IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1] := Iff.rfl
theorem inv_conj_mem_fx_union {s g : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup T) (hg : g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) : s⁻¹ * g * s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := by
  rw [mem_fixing_union_iff₂] at hg ⊢
  exact ⟨mul_mem (mul_mem (inv_mem hs) hg.1) hs, fz_geo s hg.2⟩
theorem smul_mem_pp_compl {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t (X.c '' B))) {V : X.ValuationRings} (v : V ∈ X.PP t Bᶜ) : s • V ∈ X.PP t Bᶜ := by
  obtain ⟨st, sb⟩ := mem_Fx_insert_iff.1 hs
  refine ⟨Pl_smul_valuationSubring v.1 s, st ▸ apply_mem_smul_valuationSubring_iff.2 v.2.1, fun m => v.2.2 ?_⟩
  have e := ev_smul_apply_eq_res_ev v.1 s v.2.1
  rw [st] at e
  have := mem_Fx_iff_forall_apply_eq.1 sb _ ⟨_, m, rfl⟩
  rw [e] at m this
  rwa [X.c.injective (s.injective (this.trans (c_res_eq_apply_c s _)))] at m
theorem cuspWeight_ac_A (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) (n := 0) 1) {l} (hl : l ∈ unipotentHomSpace h) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup T) (hs' : s ∈ X.PointwiseFixingSubgroup (insert t (X.c '' B))) :
    twistedMapAction s l ∈ unipotentHomSpace h ∧ ∀ V ∈ X.PP t Bᶜ, cr X t 1 (twistedMapAction s l) (s • V) = X.res s • cr X t 1 l V := by
  obtain ⟨l1, l2, l3⟩ := (homomorphismSpace_rc h).1 hl
  have st := (mem_Fx_insert_iff.1 hs').1
  have m : (fun g => X.res s • l (s⁻¹ * g * s)) ∈ unipotentHomSpace h := (homomorphismSpace_rc (l := fun g => X.res s • l (s⁻¹ * g * s)) h).2 ⟨fun a ha b hb => by
    rw [show s⁻¹ * (a * b) * s = s⁻¹ * a * s * (s⁻¹ * b * s) by group, l1 _ (inv_conj_mem_fx_union hs ha) _ (inv_conj_mem_fx_union hs hb)]
    exact map_add (MulSemiringAction.toRingHom _ _ (X.res s)) _ _, fun ε e => gm_imp (f3_gm (l2 ε e) s) fun g k => by rwa [norm_padicAbsGalois_smul], fun V v g hg e => by
    rw [l3 _ (smul_mem_pp_compl (inv_mem hs') v) _ (inv_conj_mem_fx_union (T := {t}) (mem_Fx_singleton_iff.2 st) hg) (by rw [mul_smul, smul_inv_smul, mul_smul, e])]
    exact map_zero (MulSemiringAction.toRingHom _ _ (X.res s))⟩
  refine ⟨(unipotentHomSpace h).smul_mem (zC p (X.χ s)) m, fun V v => ?_⟩
  have k := (fieldNaturality_holds p X hp t B _ 2 _ (cuspWeight_A.1 hl) V v).2.1 s
  rw [st, th_congr_germ (σ := fun g => !![1, X.res s • l (s⁻¹ * g * s); 0, 1]) (gm_of_forall fun g => by
    ext i j
    fin_cases i <;> fin_cases j
    · exact smul_one (X.res s : padicAbsGaloisGroup p)
    · rfl
    · exact smul_zero (X.res s : padicAbsGaloisGroup p)
    · exact smul_one (X.res s : padicAbsGaloisGroup p))] at k
  exact (congrFun ((cornerLinearMap (corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds) hp h).map_smul (zC p (X.χ s)) ⟨_, m⟩) ⟨_, smul_mem_pp_compl hs' v⟩).trans (congrFun (congrFun k 0) 1)
theorem additive_map_pow {l : X.Au → ℂ_[p]} (h : ∀ s ∈ J, ∀ s' ∈ J, l (s * s') = l s + l s') {g : X.Au} (hg : g ∈ J) (n : ℕ) : l (g ^ n) = n * l g :=
  fz_pow (G := J) (T := fun s => l s) (fun a b => h _ a.2 _ b.2) ⟨g, hg⟩ n
theorem weight_zero_on_whole_group (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) (n := 0) 1) (Jt : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ≤ X.PointwiseFixingSubgroup {t}) (ft : T.Finite) {l} (hl : l ∈ unipotentHomSpace h) (w : F0 X l) :
    ∀ᶠ s in nearOneFilter₃ X, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), l (s * g * s⁻¹) = X.res s • l g := by
  obtain ⟨S, fs, hS⟩ := w
  refine ⟨S ∪ T, fs.union ft, fun s hs g hg => ?_⟩
  obtain ⟨R, fr, hR⟩ := hS s (Fx_le_Fx_of_subset Set.subset_union_left hs)
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (finiteIndex_Fx_subgroupOf ev_holds₂ hp h.1 Jt fr).index_ne_zero ⟨g, hg⟩
  have := hR (g ^ n) (by rw [Fx_union_eq_inf]; exact ⟨hn, h.2.2.1 (pow_mem hg n)⟩)
  have m := inv_conj_mem_fx_union (inv_mem (Fx_le_Fx_of_subset Set.subset_union_right hs)) hg
  rw [inv_inv] at m
  beta_reduce at this
  rw [← conj_pow, additive_map_pow ((homomorphismSpace_rc h).1 hl).1 m, additive_map_pow ((homomorphismSpace_rc h).1 hl).1 hg, galois_smul_mul_complex, ← map_natCast (zC p), galois_smul_zC, map_natCast] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') this
theorem exists_weight_one_class_with_form (t2 : T2) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) (n := 0) 1) (ft : T.Finite) {m : ℕ} {e : Fin m → X.Au → ℂ_[p]} (li : LinearIndependent ℂ_[p] fun i (g : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) => e i g)
    (w : ∀ i, ∀ᶠ s in nearOneFilter₃ X, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), e i (s * g * s⁻¹) = X.res s • e i g)
    (sp : ∀ l ∈ unipotentHomSpace h, (∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = 0) → ∃ a : Fin m → ℂ_[p], ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), l g = ∑ i, a i * e i g)
    {l} (hl : l ∈ unipotentHomSpace h) {G : X.Ω} (hG : ∀ V ∈ X.PP t Bᶜ, G ∈ V ∧ cr X t 1 l V = X.ev V G) :
    ∃ c : Fin m → ℂ_[p], ∀ᶠ s in nearOneFilter₃ X, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), (l - ∑ i, c i • e i) (s * g * s⁻¹) = twistedConstAction s ((l - ∑ i, c i • e i) g) := by
  classical
  obtain ⟨S, fs, hS⟩ := (eventually_all.2 w).and (show ∀ᶠ s in nearOneFilter₃ X, s ∈ X.PointwiseFixingSubgroup T ∧ s G = G ∧ s ∈ X.PointwiseFixingSubgroup (insert t (X.c '' B)) from
    ⟨T ∪ insert G (insert t (X.c '' B)), ft.union (((h.2.1.image _).insert _).insert _), fun s hs => by rwa [Fx_union_eq_inf, Subgroup.mem_inf, mem_Fx_insert_iff] at hs⟩)
  obtain ⟨l1, l2, -⟩ := (homomorphismSpace_rc h).1 hl
  have ex : ∀ s, ∃ a : Fin m → ℂ_[p], s ∈ X.PointwiseFixingSubgroup S → ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), twistedMapAction s l g - l g = ∑ i, a i * e i g := fun s => by
    by_cases hs : s ∈ X.PointwiseFixingSubgroup S
    · obtain ⟨-, a, b, c⟩ := hS s hs
      obtain ⟨d, f⟩ := cuspWeight_ac_A hp h hl a c
      refine (sp _ (sub_mem d hl) fun V v => ?_).imp fun _ k _ => k
      have v' := smul_mem_pp_compl (inv_mem c) v
      have := f _ v'
      rw [(hG _ v').2, padicAbsGalois_smul_coe, smul_inv_smul] at this
      refine (congrFun ((cornerLinearMap (corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds) hp h).map_sub ⟨_, d⟩ ⟨_, hl⟩) ⟨V, v⟩).trans (sub_eq_zero.2 (this.trans ?_))
      have q := ev_smul_apply_eq_res_ev v'.1 s (hG _ v').1
      rw [smul_inv_smul, b] at q
      exact (congrArg _ q.symm).trans (hG V v).2.symm
    · exact ⟨0, fun k => absurd k hs⟩
  choose k hk using ex
  have un : ∀ a b : Fin m → ℂ_[p], (∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), ∑ i, a i * e i g = ∑ i, b i * e i g) → a = b := fun a b q =>
    funext ((Fintype.linearIndependent_iffₛ.1 li) a b (funext fun g => by simpa using q g g.2))
  have tw : ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ (a : Fin m → ℂ_[p]), ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), twistedConstAction s (∑ i, a i * e i g) = ∑ i, twistedConstAction s (a i) * e i (s * g * s⁻¹) := fun s hs a g hg => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [twistedAction_mul₃, (hS s hs).1 i g hg]
  obtain ⟨z, y⟩ := h.2.1.infinite_compl.nonempty
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t h.1).2.1 z).1
  have tl : Tendsto l (automorphismGermFilter X) (𝓝 0) := by simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_germFilter_one_of_rc (cuspWeight_A.1 hl)) 0) 1
  have sm : ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), Tendsto (fun s => ∑ i, k s i * e i g) (nearOneFilter₃ X) (𝓝 0) := fun g hg => by
    have t1 : Tendsto (fun s => g⁻¹ * (s⁻¹ * g * s)) (nearOneFilter₃ X) (automorphismGermFilter X) := fun A ⟨R, fr, hR⟩ => ⟨R ∪ g '' R, fr.union (fr.image _), fun s hs => hR _ (by
      rw [mem_fixing_union_iff₂] at hs ⊢
      exact ⟨by simpa [mul_assoc] using mul_mem (f3_conj (inv_mem hs.2)) hs.1, mul_mem (inv_mem (h.2.2.1 hg)) (fz_geo s (h.2.2.1 hg))⟩)⟩
    have t2 : Tendsto (fun s => twistedConstAction s (l (g⁻¹ * (s⁻¹ * g * s)))) (nearOneFilter₃ X) (𝓝 0) := squeeze_zero_norm (fun s => norm_twistedConstAction_le _ _) (by simpa using (tl.comp t1).norm)
    have := ((tendsto_twistedConstAction (X := X) (l g)).add t2).sub_const (l g)
    rw [add_zero, sub_self] at this
    refine this.congr' ⟨S, fs, fun s hs => ?_⟩
    change _ = ∑ i, _
    rw [← hk s hs g hg, ← map_add, ← l1 _ hg _ (mul_mem (inv_mem hg) (inv_conj_mem_fx_union (hS s hs).2.1 hg)), mul_inv_cancel_left, twistedMapAction]
  have ex : ∀ i, ∃ c, ∀ a ∈ X.PointwiseFixingSubgroup S, k a i = twistedConstAction a c - c := fun i => coboundary_of_vanishing_on_geometric t2 hp v.1 fs (k := (k · i)) (fun a ha b hb => congrFun (un (k (a * b)) (fun i => k a i + twistedConstAction a (k b i)) fun g hg => by
      have n := inv_conj_mem_fx_union (hS a ha).2.1 hg
      have := tw a ha (k b) _ n
      rw [← hk b hb _ n, show a * (a⁻¹ * g * a) * a⁻¹ = g by group] at this
      simp only [add_mul, Finset.sum_add_distrib, ← this, ← hk _ (mul_mem ha hb) g hg, ← hk a ha g hg, twistedMapAction, twistedConstAction_mul, map_sub, mul_inv_rev, mul_assoc]
      ring) i)
    (fun a ha ga => congrFun (un (k a) 0 fun g hg => by
      rw [← hk a ha g hg, twistedMapAction, twistedConstAction_of_fixes_constants ga, fz_cg l1 (by rw [Fx_union_eq_inf]; exact ⟨(hS a ha).2.1, ga⟩) hg]; simp) i) (by
      have key : ∀ u ∈ Submodule.span ℂ_[p] (Set.range (flip fun i (g : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) => e i g)), Tendsto (fun s => ∑ i, k s i * u i) (nearOneFilter₃ X) (𝓝 0) := fun u hu => by
        induction hu using Submodule.span_induction with
        | mem _ q => obtain ⟨g, rfl⟩ := q; exact sm g g.2
        | zero => simpa using tendsto_const_nhds
        | add _ _ _ _ a b => simpa [mul_add, Finset.sum_add_distrib] using a.add b
        | smul c _ _ a => simpa [Finset.mul_sum, mul_left_comm] using a.const_mul c
      simpa [Pi.single_apply] using key (Pi.single i 1) (by rw [span_flip_eq_top_iff_linearIndependent.2 li]; trivial))
  choose c hc using ex
  refine ⟨c, S, fs, fun s hs g hg => ?_⟩
  have m := inv_conj_mem_fx_union (inv_mem (hS s hs).2.1) hg
  rw [inv_inv] at m
  have := hk s hs _ m
  rw [twistedMapAction, show s⁻¹ * (s * g * s⁻¹) * s = g by group] at this
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, tw s hs c g hg]
  simp only [hc _ s hs, sub_mul, Finset.sum_sub_distrib] at this
  linear_combination -this
end ProPGrothendieck.HyperbolicCurves
