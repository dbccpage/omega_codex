import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.EulerProduct

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.EulerP
open GeneralLinearForms.Arcs NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (power)
open scoped Classical
open LocalHaarMeasure CuspClassStability MatrixEulerProduct
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {v : Place E}
variable {k k₀ : ∀ v : Place E, GL (Fin r) (Loc v) → ℂ} {W : GL (Fin r) (mixedEmbedding.mixedSpace E) → ℂ} {T : Finset (Place E)}

theorem integrable_mul_of_isBoundedContinuous {X : Type} [MeasurableSpace X] {μ : Measure X} {κ : X → ℂ} {j : X → GA r E} {h : GA r E → ℂ} (hh : Bc h) (hκ : Integrable κ μ)
    (hj : Measurable j) : Integrable (fun x => κ x * h (j x)) μ := by
  obtain ⟨hc, C, hC⟩ := hh
  exact hκ.mul_bdd (hc.measurable.comp hj).aestronglyMeasurable (Eventually.of_forall fun x => hC _)

theorem boundedContinuous_opv {h : GA r E → ℂ} (hh : Bc h) (hi : Integrable (k v) (muAt r v)) : Bc (opv k h v) := by
  have hm : ∀ g : GA r E, Measurable fun a => g * matrixAt v a := fun g => (continuous_const.mul continuous_matrixAt).measurable
  obtain ⟨C, hC⟩ := hh.2
  have hb : ∀ (g : GA r E) a, ‖k v a * h (g * matrixAt v a)‖ ≤ ‖k v a‖ * C := fun g a => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  refine ⟨continuous_of_dominated (fun g => (integrable_mul_of_isBoundedContinuous hh hi (hm g)).1) (fun g => Eventually.of_forall (hb g)) (hi.norm.mul_const C)
    (Eventually.of_forall fun a => continuous_const.mul (hh.1.comp (continuous_id.mul continuous_const))), _,
    fun g => norm_integral_le_of_norm_le (hi.norm.mul_const C) (Eventually.of_forall (hb g))⟩

theorem unfold' (hk : ∀ v, Continuous (k v)) (hi : ∀ v, Integrable (k v) (muAt r v)) (hW : Continuous W) (h0 : Integrable (kerS k W ∅) .haar) :
    ∀ (L : List (Place E)) (h : GA r E → ℂ), L.Nodup → Bc h →
    ∫ x, kerS k W L.toFinset x * h (prj L x) ∂.haar = ∫ x, kerS k W ∅ x * L.foldl (opv k) h (prj [] x) ∂.haar
  | [], _, _, _ => rfl
  | v :: L, h, hn, hh => by
    rw [List.nodup_cons] at hn
    have hv : v ∉ L.toFinset := by simpa using hn.1
    have h1 := integrable_mul_of_isBoundedContinuous hh (int_kerS hk hi hW h0 (v :: L).toFinset) (continuous_prj (v :: L)).measurable
    have h2 := (split' (r := r) (v := v)).integrable_comp_of_integrable h1
    have h3 := integral_map (split' (r := r) (v := v)).measurable.aemeasurable ((split' (r := r) (v := v)).map_eq.symm ▸ h1.aestronglyMeasurable)
    rw [split'.map_eq] at h3
    rw [List.foldl_cons, ← unfold' hk hi hW h0 L (opv k h v) hn.2 (boundedContinuous_opv hh (hi v)), h3]
    refine (integral_prod _ h2).trans ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := .haar) (s := comp v ⁻¹' maximalCompact r v)]
    · refine setIntegral_congr_fun (Grand.Jacquet.measurableSet_compact v) fun y hy => ?_
      simp only [Function.comp, opv]
      rw [← integral_const_mul]
      congr 1
      funext a
      rw [List.toFinset_cons, kerS_insert hv hy, prj, prj_mul _ _ _ hn.1, map_mul, comp_matrixAt, mul_inv_cancel_left, mul_assoc]
    · intro y hy
      rw [kerS, Set.indicator_of_notMem (fun h => hy (mem_unitsOff.1 h v hv)), zero_mul]

theorem foldl_congr : ∀ (L : List (Place E)) (h h' : GA r E → ℂ), v ∉ L → (∀ g, comp v g = 1 → h g = h' g) →
    ∀ g, comp v g = 1 → L.foldl (opv k) h g = L.foldl (opv k) h' g
  | [], _, _, _, e => e
  | w :: L, h, h', hv, e => by
    rw [List.mem_cons, not_or] at hv
    refine foldl_congr L _ _ hv.2 fun g hg => ?_
    simp only [opv]
    congr 1
    funext a
    rw [e _ (by rw [map_mul, hg, comp_matrixAt_ne hv.1, mul_one])]

theorem foldl_eigen {F : GA r E → ℂ} {e : Place E → ℂ} {g : GA r E} (hg : ∀ v, comp v g = 1) (L' : List (Place E)) :
    ∀ L : List (Place E), (L ++ L').Nodup → (∀ v ∈ L, ∀ g, comp v g = 1 → opv k F v g = e v * F g) →
      (L ++ L').foldl (opv k) F g = (L.map e).prod * L'.foldl (opv k) F g
  | [], _, _ => by simp
  | w :: L, hn, h => by
    rw [List.cons_append, List.nodup_cons] at hn
    rw [List.cons_append, List.foldl_cons, foldl_congr _ _ (e w • F) hn.1 (h w (by simp)) g (hg w), foldl_smul, Pi.smul_apply,
      foldl_eigen hg L' L hn.2 fun v hv => h v (by simp [hv]), List.map_cons, List.prod_cons, smul_eq_mul, mul_assoc]

variable (k W) in
def gl (x : GA r E) : ℂ := W (compArch x) * ∏ᶠ v, k v (comp v x)

theorem fin_eq (h1 : ∀ v ∉ T, ∀ a ∈ maximalCompact r v, k v a = 1) {S : Finset (Place E)} (hS : T ⊆ S) {x : GA r E} (hx : x ∈ unitsOff r S) :
    ∏ᶠ v, k v (comp v x) = ∏ v ∈ S, k v (comp v x) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra h
  exact hv (h1 v (fun e => h (hS e)) _ (mem_unitsOff.1 hx v h))

theorem gl_eq (h1 : ∀ v ∉ T, ∀ a ∈ maximalCompact r v, k v a = 1) {S : Finset (Place E)} (hS : T ⊆ S) {x : GA r E} (hx : x ∈ unitsOff r S) :
    gl k W x = W (compArch x) * ∏ v ∈ S, k v (comp v x) := by rw [gl, fin_eq h1 hS hx]

theorem cont_gl (h1 : ∀ v ∉ T, ∀ a ∈ maximalCompact r v, k v a = 1) (hk : ∀ v, Continuous (k v)) (hW : Continuous W) : Continuous (gl k W) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨S, h2, h3⟩ := ((eventually_unitsOff x).and (eventually_ge_atTop T)).exists
  refine ((hW.comp continuous_compArch).mul (continuous_finsetProd S fun v _ => (hk v).comp continuous_comp)).continuousAt.congr ?_
  filter_upwards [isOpen_unitsOff.mem_nhds h2] with y hy
  exact (gl_eq h1 h3 hy).symm

theorem int_gl (h1 : ∀ v, ∀ a ∈ maximalCompact r v, k₀ v a = 1) (hk₀ : ∀ v, Continuous (k₀ v)) (hk : ∀ v, Continuous (k v)) (hW : Continuous W)
    (hi : ∀ v, Integrable (k v) (muAt r v)) (h0 : Integrable (gl k₀ W) .haar) (T : Finset (Place E)) :
    Integrable (gl (fun v => if v ∈ T then k v else k₀ v) W) .haar := by
  have one : ∀ T : Finset (Place E), ∀ v ∉ T, ∀ a ∈ maximalCompact r v, (if v ∈ T then k v else k₀ v) a = 1 := fun T v hv a ha => by
    rw [if_neg hv, h1 v a ha]
  induction T using Finset.induction_on with
  | empty => simpa using h0
  | insert v T hv ih =>
    rw [← (split' (r := r) (v := v)).integrable_comp (cont_gl (one _) (fun w => by split_ifs; exacts [hk w, hk₀ w]) hW).aestronglyMeasurable]
    refine (ih.restrict.mul_prod (hi v)).congr ?_
    filter_upwards [ae_K] with p hp
    obtain ⟨y, a⟩ := p
    obtain ⟨S, h2, h3⟩ := ((eventually_unitsOff y).and (eventually_ge_atTop (insert v T))).exists
    have hvS : v ∈ S := h3 (Finset.mem_insert_self _ _)
    have h4 : ∀ w ≠ v, comp w (y * matrixAt v ((comp v y)⁻¹ * a)) = comp w y := fun w hw => by
      rw [map_mul, comp_matrixAt_ne hw, mul_one]
    have h5 : y * matrixAt v ((comp v y)⁻¹ * a) ∈ unitsOff r S := mem_unitsOff.2 fun w hw => by
      rw [h4 w fun e => hw (e ▸ hvS)]; exact mem_unitsOff.1 h2 w hw
    simp only [Function.comp]
    rw [gl_eq (one _) h3 h5, gl_eq (one _) ((Finset.subset_insert _ _).trans h3) h2, ← Finset.mul_prod_erase S _ hvS, ← Finset.mul_prod_erase S _ hvS,
      one T v hv _ hp, if_pos (Finset.mem_insert_self _ _), map_mul, compArch_matrixAt, mul_one, map_mul, comp_matrixAt, mul_inv_cancel_left]
    have h6 : ∏ w ∈ S.erase v, (if w ∈ insert v T then k w else k₀ w) (comp w (y * matrixAt v ((comp v y)⁻¹ * a))) =
        ∏ w ∈ S.erase v, (if w ∈ T then k w else k₀ w) (comp w y) := Finset.prod_congr rfl fun w hw => by
      have := Finset.ne_of_mem_erase hw
      simp only [h4 w this, Finset.mem_insert, this, false_or]
    rw [h6]
    ring

theorem gl_power {φ : Grand.Jacquet.RealMat r r E → ℂ} (h1 : ∀ v ∉ T, ∀ a ∈ maximalCompact r v, k v a = 1) (z : ℂ) (x : GA r E) :
    gl (fun v a => k v a * (‖a.1.det‖ : ℂ) ^ z) (archimedeanZetaIntegrand φ z) x = φ (Grand.Jacquet.realMat x.1) * (∏ᶠ v, k v (comp v x)) * power z x := by
  obtain ⟨S, hx, hS⟩ := ((eventually_unitsOff x).and (eventually_ge_atTop T)).exists
  rw [gl_eq (fun v hv a ha => by simp [h1 v hv a ha, (mem_K.1 ha).2]) hS hx, fin_eq h1 hS hx,
    power_eq_prj S.nodup_toList (by simpa using hx), power_prj _ _ _ S.nodup_toList, Finset.toList_toFinset]
  simp only [Finset.prod_mul_distrib, archimedeanZetaIntegrand, Grand.Jacquet.power_eq, Grand.Jacquet.detNorm_matrixAt]
  change φ (Grand.Jacquet.realMat x.1) * _ * _ = _
  ring

theorem main (h1 : ∀ v ∉ T, ∀ a ∈ maximalCompact r v, k v a = 1) (hk : ∀ v, Continuous (k v)) (hi : ∀ v, Integrable (k v) (muAt r v))
    (hW : Continuous W) (h0 : Integrable (kerS k W ∅) .haar) (hG : Integrable (gl k W) .haar) {F : GA r E → ℂ} (hF : Bc F)
    (hT : ∀ y g, compArch y = 1 → (∀ v ∈ T, comp v y = 1) → y ∈ unitsOff r ∅ → F (g * y) = F g) {e : Place E → ℂ}
    (he : ∀ v ∉ T, ∀ g, comp v g = 1 → opv k F v g = e v * F g) {P : ℂ} (hP : HasProd (fun v => if v ∈ T then 1 else e v) P) :
    ∫ x, gl k W x * F x ∂.haar = P * ∫ x, kerS k W ∅ x * T.toList.foldr (fun v h => opv k h v) F (prj [] x) ∂.haar := by
  have := countable_place (E := E)
  have hI := integrable_mul_of_isBoundedContinuous hF hG measurable_id
  have h2 := tendsto_setIntegral_of_monotone (s := fun S : Finset (Place E) => ((unitsOff r S : Subgroup (GA r E)) : Set (GA r E)))
    (fun _ => isOpen_unitsOff.measurableSet) (fun _ _ h => unitsOff_mono h) hI.integrableOn
  rw [Set.iUnion_eq_univ_iff.2 fun x => (eventually_unitsOff x).exists, Measure.restrict_univ] at h2
  refine tendsto_nhds_unique_of_eventuallyEq h2 (Tendsto.mul_const _ hP) ?_
  filter_upwards [eventually_ge_atTop T] with S hS
  have hn : ((S \ T).toList ++ T.toList.reverse).Nodup :=
    List.nodup_append'.2 ⟨Finset.nodup_toList _, List.nodup_reverse.2 T.nodup_toList, fun a h h' => by simp_all⟩
  have hL : ((S \ T).toList ++ T.toList.reverse).toFinset = S := by
    rw [List.toFinset_append, List.toFinset_reverse, Finset.toList_toFinset, Finset.toList_toFinset, Finset.sdiff_union_of_subset hS]
  have h3 := unfold' hk hi hW h0 _ F hn hF
  have h4 : ∏ v ∈ S, (if v ∈ T then 1 else e v) = ((S \ T).toList.map e).prod := by
    rw [Finset.prod_map_toList, ← Finset.prod_sdiff hS, Finset.prod_eq_one (s := T) fun v hv => if_pos hv, mul_one]
    exact Finset.prod_congr rfl fun v hv => if_neg (Finset.mem_sdiff.1 hv).2
  rw [h4, ← integral_const_mul]
  refine Eq.trans ?_ (h3.trans ?_)
  · rw [kerS, int_ind, hL]
    refine setIntegral_congr_fun isOpen_unitsOff.measurableSet fun x hx => ?_
    obtain ⟨a, b, c⟩ := rest_mem hn (hL.symm ▸ hx)
    have := hT _ (prj ((S \ T).toList ++ T.toList.reverse) x) a (fun v hv => b v (by simp [hv])) c
    rw [mul_inv_cancel_left] at this
    simp only [id]
    rw [gl_eq h1 hS hx, this]
  · congr 1
    funext x
    rw [foldl_eigen (e := e) (fun v => comp_prj_not x [] (by simp)) _ _ hn fun v hv => he v (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv)).2,
      List.foldl_reverse]
    ring

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.EulerP
