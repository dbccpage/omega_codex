import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Normal
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff spn InCuspidalClass)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl IsTrivialOffPlaces)
variable {n r : ℕ} {v : Pl ℚ}

theorem cmp (n : ℕ) : AdelicAnalysis.AdelicGLComponentProperties ℚ n := adelicAnalysis_aux_three_holds ℚ n
theorem bas : AdelicAnalysis.AdeleComponentProperties ℚ := adelic_analysis_basis_statement ℚ

theorem mean {A H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group H] (J : A →* H) (K : Subgroup A) (hK : IsCompact (K : Set A))
    (P : (H → ℂ) → Prop) (hP : ∀ᶠ x in 𝓝 (1 : A), ∀ f, P f → ∀ g, f (g * J x) = f g) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → A), Nonempty ι ∧ (∀ i, x i ∈ K) ∧ ∀ f, P f → ∀ k ∈ K, ∀ g, ∑ i, f (g * J k * J (x i)) = ∑ i, f (g * J (x i)) := by
  let U : Subgroup K :=
    { carrier := {x | ∀ f, P f → ∀ g, f (g * J x.1) = f g}
      one_mem' := fun f _ g => by simp
      mul_mem' := fun {a b} ha hb f hf g => by rw [Subgroup.coe_mul, map_mul, ← mul_assoc, hb f hf, ha f hf]
      inv_mem' := fun {a} ha f hf g => by rw [← ha f hf, Subgroup.coe_inv, map_inv, inv_mul_cancel_right] }
  have hU : IsOpen (U : Set K) := U.isOpen_of_mem_nhds (g := 1) (by
    have h : ∀ᶠ x : K in 𝓝 1, ∀ f, P f → ∀ g, f (g * J x.1) = f g := (continuous_subtype_val.tendsto' (1 : K) (1 : A) rfl).eventually hP
    exact h)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have := U.quotient_finite_of_isOpen hU
  let _ : Fintype (K ⧸ U) := Fintype.ofFinite _
  refine ⟨K ⧸ U, inferInstance, fun c => c.out.1, ⟨(1 : K)⟩, fun c => c.out.2, fun f hf k hk g => ?_⟩
  refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun c => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U ((⟨k, hk⟩ : K) * c.out)
  have e : MulAction.toPerm (⟨k, hk⟩ : K) c = (((⟨k, hk⟩ : K) * c.out : K) : K ⧸ U) := (MulAction.Quotient.coe_smul_out U _ c).symm
  beta_reduce
  rw [e, hu, Subgroup.coe_mul, map_mul, ← mul_assoc, u.2 f hf, Subgroup.coe_mul, map_mul, ← mul_assoc]

theorem on_eq {y : G ℚ n} (h : glInfiniteComponent y = 1) (h' : ∀ w ≠ v, gv w y = 1) : finitePlaceEmbedding v (gv v y) = y := by
  refine (cmp n).ext _ _ (by rw [((cmp n).jF v _).1, h]) fun w => ?_
  by_cases e : w = v
  · subst e; rw [((cmp n).jF w _).2.1]
  · rw [((cmp n).jF v _).2.2 w e, h' w e]
theorem on_eq' {y : G ℚ n} (h : IsTrivialOffPlaces {v} y) : finitePlaceEmbedding v (gv v y) = y := on_eq h.1 fun w e => h.2 w (by simpa using e)
theorem norm_sub_one_le_of_mem_maximalCompact₃ {x : AdicGeneralLinear v n} (h : x ∈ KO v n) (a b : Fin n) : ‖(x.val - 1) a b‖ ≤ 1 := by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine ((bas.nrm v _).2.2 _).2.trans (max_le (((cmp n).ko v x).1 h a b).1 ?_)
  rw [norm_neg, Matrix.one_apply]
  split_ifs <;> simp
theorem maximalCompact_isCompact (L : St_local) (v : Pl ℚ) (n : ℕ) : IsCompact (KO v n : Set (AdicGeneralLinear v n)) := by
  have e : princ v n 0 = (KO v n : Set (AdicGeneralLinear v n)) := Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, fun i j => by simpa using norm_sub_one_le_of_mem_maximalCompact₃ h i j⟩⟩
  exact e ▸ (L.grp v n 0 _ (by simp)).1
theorem cont_j : Continuous (finitePlaceEmbedding v : AdicGeneralLinear v n → G ℚ n) := GeneralLinearForms.Proofs₂.ZetaIntegralOneSide.jFin_cont bas v
theorem cont_up : Continuous (up r.le_succ : AdicGeneralLinear v r → AdicGeneralLinear v (r + 1)) := Continuous.units_map _
  (continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const))
theorem blockEmbedding_localEmbedding_comm₂ (x : AdicGeneralLinear v r) : up r.le_succ (finitePlaceEmbedding v x : G ℚ r) = finitePlaceEmbedding v (up r.le_succ x) := GeneralLinearForms.Proofs₂.ZetaIntegralOneSide.blockEmbedding_localEmbedding_comm v x
theorem blockEmbedding_mem_maximalCompact_succ {x : AdicGeneralLinear v r} (h : x ∈ KO v r) : up r.le_succ x ∈ KO v (r + 1) := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v x h
theorem uni_up {R : Type} [CommRing R] {y : GL (Fin r) R} (h : Uni y) : Uni (up r.le_succ y) := fun i j hij => by
  show (1 + inc R (r + 1) r * (y.val - 1) * (inc R (r + 1) r)ᵀ : Matrix _ _ R) i j = _
  rw [Matrix.add_apply, Matrix.one_apply, add_eq_left, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [inc, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [Matrix.sub_apply, h a b (by rw [Fin.le_def] at hij ⊢; omega), Matrix.one_apply]; simp
  all_goals simp
theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := fun _ _ _ => Matrix.one_apply
theorem diagonal_zpow_zero₂ (ϖ : (v.adicCompletion ℚ)ˣ) : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := Units.ext (by simp [dg])
theorem sph_lev {f : Fn n} (h : Sph v f) (M : (Ad ℚ)ˣ) : Lev {v} M f := fun y g hy => by
  have e : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
  rw [← on_eq (v := v) e fun w hw => hy.2.1 w hw]
  exact h _ (hy.2.2 v).1 g
theorem lev_sph {f : Fn n} (h : Lev {v} 1 f) : Sph v f := fun x hx g =>
  GeneralLinearForms.Proofs₂.WhittakerTranslateBound.fix_lev adelicAnalysis_aux_three_holds (Set.mem_singleton v) h hx (fun a b => by rw [Units.val_one, map_one, norm_one]; exact norm_sub_one_le_of_mem_maximalCompact₃ hx a b) g
theorem isSphericalForBlock_of_spherical {f : Fn (r + 1)} (h : Sph v f) : IsSphericalForBlock v f := fun _ hx g => h _ (blockEmbedding_mem_maximalCompact_succ hx) g
theorem lvl_lev {f : Fn n} (h : Lvl f) : ∃ M, Lev {v} M f :=
  let ⟨M, _, hM⟩ := h
  ⟨M, fun y g hn => hM y g ⟨hn.1, fun w hw => absurd (Set.mem_univ w) hw, hn.2.2⟩⟩

variable (v) in
def IsUniformlySmoothAt (P : Fn n → Prop) : Prop := ∀ᶠ x in 𝓝 (1 : AdicGeneralLinear v n), ∀ f, P f → ∀ g, f (g * finitePlaceEmbedding v x) = f g
theorem Smo_Lev_holds (M : (Ad ℚ)ˣ) : IsUniformlySmoothAt v (Lev (n := n) {v} M) := by
  have h : (finitePlaceEmbedding v : AdicGeneralLinear v n → G ℚ n) ⁻¹' {y | Near Set.univ 1 M y} ∈ 𝓝 1 :=
    cont_j.continuousAt.preimage_mem_nhds (by rw [map_one]; exact (cmp n).opn 1 M one_pos)
  filter_upwards [h] with x hx f hf g
  have := hx.2.2 v
  rw [((cmp n).jF v x).2.1] at this
  exact GeneralLinearForms.Proofs₂.WhittakerTranslateBound.fix_lev adelicAnalysis_aux_three_holds (Set.mem_singleton v) hf this.1 this.2 g
variable (v) in
def IsTranslationCombination (T : Fn n → Fn n) : Prop := ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (x : ι → AdicGeneralLinear v n), ∀ f g, T f g = ∑ i, c i * f (g * finitePlaceEmbedding v (x i))
theorem act_map {A H : Type} [Group A] [Group H] (j : A → H) (μ : A →₀ ℂ) (f : H → ℂ) (g : H) : act (μ.mapDomain j) f g = μ.sum fun y c => c * f (g * j y) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem blockAction_apply (ν : AdicGeneralLinear v r →₀ ℂ) (f : Fn (r + 1)) (g : G ℚ (r + 1)) : blockAction v ν f g = ν.sum fun y c => c * f (g * finitePlaceEmbedding v (up r.le_succ y)) := by
  rw [blockAction, actAt, act_map]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem isTranslationCombination_blockAction (ν : AdicGeneralLinear v r →₀ ℂ) : IsTranslationCombination v (blockAction v ν) :=
  ⟨ν.support, inferInstance, fun y => ν y, fun y => up r.le_succ y, fun f g => by
    rw [blockAction_apply, Finsupp.sum]; exact (Finset.sum_coe_sort _ _).symm⟩
theorem op_act {ν : G ℚ n →₀ ℂ} (h : ∀ y ∈ ν.support, IsTrivialOffPlaces {v} y) : IsTranslationCombination v (act ν) :=
  ⟨ν.support, inferInstance, fun y => ν y, fun y => gv v y, fun f g => by
    rw [act, Finsupp.sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun y _ => by rw [on_eq' (h y y.2)]⟩
theorem isTranslationCombination_rightTranslate (c : ℂ) (x : AdicGeneralLinear v n) : IsTranslationCombination v fun f g => c * f (g * finitePlaceEmbedding v x) := ⟨Unit, inferInstance, fun _ => c, fun _ => x, fun f g => by simp⟩
namespace IsTranslationCombination
variable {T T' : Fn n → Fn n}
theorem eq (h : IsTranslationCombination v T) : ∃ μ, T = actAt v μ := by
  obtain ⟨ι, _, c, x, h⟩ := h
  refine ⟨∑ i, Finsupp.single (x i) (c i), funext fun f => funext fun g => ?_⟩
  rw [h, actAt, act_map, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  exact Finset.sum_congr rfl fun i _ => (Finsupp.sum_single_index (h := fun y c => c * f (g * finitePlaceEmbedding v y)) (zero_mul _)).symm
theorem comp (h : IsTranslationCombination v T) (h' : IsTranslationCombination v T') : IsTranslationCombination v fun f => T (T' f) := by
  obtain ⟨ι, _, c, x, h⟩ := h
  obtain ⟨ι', _, c', x', h'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun p => c p.1 * c' p.2, fun p => x p.1 * x' p.2, fun f g => ?_⟩
  simp only [h, h', Fintype.sum_prod_type, Finset.mul_sum, map_mul, mul_assoc]
theorem lin (h : IsTranslationCombination v T) (c : ℂ) (f f' : Fn n) : T (c • f + f') = c • T f + T f' := by
  obtain ⟨ι, _, c, x, h⟩ := h
  funext g
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem whittaker_comm (h : IsTranslationCombination v T) {f : Fn n} (hf : Continuous f) : whittakerFunction (T f) = T (whittakerFunction f) := by
  obtain ⟨μ, rfl⟩ := h.eq
  exact s_RecurrencesAndSeparation_St_coL ℚ n 1 0 _ f hf
theorem has (h : IsTranslationCombination v T) {σ : Class n} (A : CuspidalClassProperties σ) {f : Fn n} (hf : σ.Has f) : σ.Has (T f) := by
  obtain ⟨μ, rfl⟩ := h.eq
  exact (A.keep f hf).2.1 _
theorem isUniformlySmoothAt_image (h : IsTranslationCombination v T) {P : Fn n → Prop} (hP : IsUniformlySmoothAt v P) : IsUniformlySmoothAt v fun f' => ∃ f, P f ∧ f' = T f := by
  obtain ⟨ι, _, c, x, h⟩ := h
  have : ∀ i, ∀ᶠ u in 𝓝 (1 : AdicGeneralLinear v n), ∀ f, P f → ∀ g, f (g * finitePlaceEmbedding v ((x i)⁻¹ * u * x i)) = f g := fun i =>
    (((continuous_const.mul continuous_id).mul continuous_const).tendsto' (1 : AdicGeneralLinear v n) 1 (by simp)).eventually hP
  filter_upwards [eventually_all.2 this] with u hu
  rintro _ ⟨f, hf, rfl⟩ g
  rw [h, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hu i f hf (g * finitePlaceEmbedding v (x i))]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
end IsTranslationCombination

theorem whittakerFunction_rightTranslate₂ (f : Fn n) (y g : G ℚ n) : whittakerFunction (fun x => f (x * y)) g = whittakerFunction f (g * y) := (s_Rw_St_co1 ℚ n 1).rt 0 f y g
theorem whittaker_mul_eq_of_invariant {f : Fn n} {y : G ℚ n} (h : ∀ g, f (g * y) = f g) (g : G ℚ n) : whittakerFunction f (g * y) = whittakerFunction f g := by
  rw [← whittakerFunction_rightTranslate₂, funext h]
theorem whittaker_smul_add (c : ℂ) {f f' : Fn n} (h : Bc f) (h' : Bc f') : whittakerFunction (c • f + f') = c • whittakerFunction f + whittakerFunction f' := by
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  have := hL (c • BoundedContinuousFunction.ofNormedAddCommGroup f h.cont C hC + BoundedContinuousFunction.ofNormedAddCommGroup f' h'.cont C' hC')
  rw [map_add, map_smul, BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, hL, hL] at this
  exact this.symm
theorem whittakerFunction_zero_eq_zero : whittakerFunction (0 : Fn n) = 0 := by
  have h : Bc (0 : Fn n) := ⟨continuous_const, 0, fun _ => by simp⟩
  simpa using whittaker_smul_add (-1) h h
theorem loc_one (f : Fn n) (g : G ℚ n) : loc v f g 1 = whittakerFunction f g := by rw [loc, map_one, mul_one]
theorem psi_int (L : St_local) {x : v.adicCompletion ℚ} (h : ‖x‖ ≤ 1) : psi (RankinSelbergDefinitions.ev v x) = 1 := by
  simpa using (L.dual v 1).2 (by simp) x h
theorem loc_up (L : St_local) {f : Fn (r + 1)} (hf : Au f) (hs : IsSphericalForBlock v f) {g : G ℚ (r + 1)} (hg : gv v g = 1) {y κ : AdicGeneralLinear v r} (hy : Uni y) (hκ : κ ∈ KO v r) (x : AdicGeneralLinear v r) :
    ∃ c : ℂ, loc v f g (up r.le_succ (y * x * κ)) = c * loc v f g (up r.le_succ x) := by
  refine ⟨_, Eq.trans ?_ ((L.wh v r f g hf hg).1 _ _ (uni_up hy))⟩
  rw [map_mul, map_mul, loc, map_mul, ← mul_assoc, whittaker_mul_eq_of_invariant (hs κ hκ), loc]

theorem shintani (L : St_local) {a : Multiset ℂ} (hc : a.card = r + 1) (ha : a.prod ≠ 0) {W W' : AdicGeneralLinear v (r + 1) → ℂ} (h : IsSph v a W) (h' : IsSph v a W')
    {c c' : ℂ} (e0 : c * W 1 = c' * W' 1) (g : AdicGeneralLinear v (r + 1)) : c * W g = c' * W' g := by
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility ℚ 1 v).1
  have hq := (numberFieldPlaces_residueCard_holds ℚ).1 v
  let ψ := GeneralLinearForms.Proofs₂.HeckeWhittakerAction.chi v bas adelic_analysis_additive_character (1 : ℚ)
  have hψ : ∀ x, ψ x = psi (RankinSelbergDefinitions.ev v x) := fun x => by
    show psi (algebraMap ℚ (Ad ℚ) 1 * _) = _
    rw [map_one, one_mul]
  have P : ∀ W : AdicGeneralLinear v (r + 1) → ℂ, IsSph v a W → Pieri a fun l => W (dg fun j => ϖ ^ l j) * (√(q v) : ℂ) ^ twoRhoPairing l := fun W h => by
    refine shintaniFormula_holds ℚ v (r + 1) ϖ ψ W a hϖ (fun x hx => ?_) ?_ hc ha (fun y g hy => by rw [hψ]; exact h.1 y g hy) h.2.1 fun i hi g => h.2.2 g ϖ hϖ i hi
    · rw [hψ, psi_int L ((bas.nrm v x).1.2 hx)]
    · by_contra H
      push Not at H
      have h1 : ‖(ϖ.val)⁻¹‖ ≤ 1 := (L.dual v (ϖ.val)⁻¹).1 fun x hx => by
        have := H x ((bas.nrm v x).1.1 hx)
        rwa [hψ, div_eq_inv_mul] at this
      have h2 : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((bas.nrm v ϖ.val).2.1 1).1 hϖ
      rw [norm_inv, h2, _root_.zpow_neg_one, inv_inv] at h1
      linarith
  have p := P W h
  have p' := P W' h'
  have z := symmetric_functions_uniqueness (r + 1) a (fun l => c * (W (dg fun j => ϖ ^ l j) * (√(q v) : ℂ) ^ twoRhoPairing l) - c' * (W' (dg fun j => ϖ ^ l j) * (√(q v) : ℂ) ^ twoRhoPairing l))
    ⟨hc, ha, fun l hl => by rw [p.zero l hl, p'.zero l hl]; simp, fun l hl i hi => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.rule l hl i hi, p'.rule l hl i hi]; ring⟩ (by rw [diagonal_zpow_zero₂, ← mul_assoc, e0]; ring)
  obtain ⟨l, ⟨y, x, hy, hx, rfl⟩, -⟩ := everyPlace_iwa_holds ℚ v (r + 1) ϖ hϖ g
  have e := congrFun z l
  have ne : (√(q v) : ℂ) ^ twoRhoPairing l ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith)))
  have e1 : W (y * dg (fun j => ϖ ^ l j) * x) = _ := (h.2.1 x hx _).trans (h.1 y _ hy)
  have e2 : W' (y * dg (fun j => ϖ ^ l j) * x) = _ := (h'.2.1 x hx _).trans (h'.1 y _ hy)
  rw [e1, e2]
  refine mul_right_cancel₀ ne ?_
  simp only [Pi.zero_apply] at e
  linear_combination psi (RankinSelbergDefinitions.ev v (sup 0 y)) * e

theorem isFlatAutomorphic_mul_conj₂ {f f' : Fn n} (h : Fa f) (h' : Fa f') : Fa fun g => f g * conj (f' g) := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨⟨⟨h.cont.mul (continuous_conj.comp h'.cont), C * C', fun g => ?_⟩, fun γ g hγ => ?_⟩, fun x g => ?_⟩
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hC g) (hC' g) (norm_nonneg _) ((norm_nonneg _).trans (hC g))
  · simp only [h.inv γ g hγ, h'.inv γ g hγ]
  · simp only [h.flat x g, h'.flat x g]
theorem integrable_mul_conj_slabMeasure (H : HilbertSpaceProperties n) {f f' : Fn n} (h : Fa f) (h' : Fa f') : Integrable (fun g => f g * conj (f' g)) (slabMeasure n) := by
  have := H.fin
  obtain ⟨C, hC⟩ := (isFlatAutomorphic_mul_conj₂ h h').bdd
  exact Integrable.of_bound (isFlatAutomorphic_mul_conj₂ h h').cont.aestronglyMeasurable C (.of_forall hC)
theorem petersson_sum_left₃ (H : HilbertSpaceProperties n) {ι : Type} [Fintype ι] (c : ι → ℂ) {F : ι → Fn n} {f' : Fn n} (h : ∀ i, Fa (F i)) (h' : Fa f') :
    ip (fun g => ∑ i, c i * F i g) f' = ∑ i, c i * ip (F i) f' := by
  simp only [ip, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => (integrable_mul_conj_slabMeasure H (h i) h').const_mul _]
  simp only [integral_const_mul]
theorem petersson_smul_add_left (H : HilbertSpaceProperties n) (c : ℂ) {f f' ψ : Fn n} (h : Fa f) (h' : Fa f') (hψ : Fa ψ) : ip (c • f + f') ψ = c * ip f ψ + ip f' ψ := by
  simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [integral_add ((integrable_mul_conj_slabMeasure H h hψ).const_mul _) (integrable_mul_conj_slabMeasure H h' hψ), integral_const_mul]
theorem petersson_conj_symm₃ (f f' : Fn n) : ip f' f = conj (ip f f') := by
  rw [ip, ip, ← integral_conj]
  simp only [map_mul, conj_conj, mul_comm]
theorem petersson_rightTranslate₂ (H : HilbertSpaceProperties n) {f f' : Fn n} (h : Fa f) (h' : Fa f') (y : G ℚ n) : ip (fun g => f (g * y)) (fun g => f' (g * y)) = ip f f' :=
  H.right _ (isFlatAutomorphic_mul_conj₂ h h') y
theorem petersson_rightTranslate_left_of_fixed (H : HilbertSpaceProperties n) {f f' : Fn n} (h : Fa f) (h' : Fa f') {y : G ℚ n} (hy : ∀ g, f' (g * y) = f' g) : ip (fun g => f (g * y)) f' = ip f f' := by
  rw [← petersson_rightTranslate₂ H h h' y, funext hy]
theorem eq_zero_of_petersson_self (H : HilbertSpaceProperties n) {f : Fn n} (h : Fa f) (e : ip f f = 0) : f = 0 := by
  obtain ⟨E, hE⟩ := H.emb
  obtain ⟨-, -, h1, h2⟩ := hE 0 f f h h
  rw [h1, inner_self_eq_zero] at e
  exact H.zero f h (by rw [h2, e, norm_zero])

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Normal
