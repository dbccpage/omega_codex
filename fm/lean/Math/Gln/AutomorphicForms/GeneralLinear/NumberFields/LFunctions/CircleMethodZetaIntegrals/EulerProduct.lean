import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalEulerFactors

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal NNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

namespace MatrixEulerProduct
open LocalHaarMeasure CuspClassStability

theorem countable_place : Countable (Place E) := by
  have : Countable (𝓞 E) := (RingOfIntegers.basis E).repr.injective.countable
  choose F hF using fun v : Place E => IsNoetherian.noetherian v.asIdeal
  exact Function.Injective.countable (f := F) fun v w h => IsDedekindDomain.HeightOneSpectrum.ext (by rw [← hF v, ← hF w, h])

theorem foldl_smul (k : ∀ v : Place E, GL (Fin r) (Loc v) → ℂ) (c : ℂ) : ∀ (L : List (Place E)) (h : GA r E → ℂ),
    L.foldl (opv k) (c • h) = c • L.foldl (opv k) h
  | [], _ => rfl
  | v :: L, h => by
    rw [List.foldl_cons, List.foldl_cons, ← foldl_smul k c L]
    congr 1
    funext g
    simp only [opv, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_left_comm]

theorem foldl_eq {k : ∀ v : Place E, GL (Fin r) (Loc v) → ℂ} {P : (GA r E → ℂ) → Prop} {Y : Place E → (GA r E → ℂ) → GA r E → ℂ}
    {p : Place E → ℂ} (H : ∀ v h, P h → P (Y v h) ∧ opv k h v = p v • Y v h) : ∀ (L : List (Place E)) (h : GA r E → ℂ), P h →
    L.foldl (opv k) h = (L.map p).prod • L.foldl (fun h v => Y v h) h
  | [], _, _ => by simp
  | v :: L, h, hh => by
    rw [List.foldl_cons, List.foldl_cons, (H v h hh).2, foldl_smul, foldl_eq H L _ (H v h hh).1, smul_smul, List.map_cons, List.prod_cons]

theorem foldl_fix {X A : Type} {F : X → A → X} {x : X} : ∀ L : List A, (∀ a ∈ L, F x a = x) → L.foldl F x = x
  | [], _ => rfl
  | a :: L, h => by rw [List.foldl_cons, h a (by simp), foldl_fix L fun b hb => h b (by simp [hb])]

variable {α : Place E → Fin r → ℂ} {T : Finset (Place E)} {f : GA r E → ℂ} {φ : RealMat r r E → ℂ} {Ψ : ∀ v : Place E, Mv r v → ℂ}
  {c : Place E → ℂ} {z : ℂ}

theorem rest_mem {L : List (Place E)} (hn : L.Nodup) {x : GA r E} (hx : x ∈ unitsOff r L.toFinset) :
    compArch ((prj L x)⁻¹ * x) = 1 ∧ (∀ v ∈ L, comp v ((prj L x)⁻¹ * x) = 1) ∧ (prj L x)⁻¹ * x ∈ unitsOff r ∅ := by
  have h : ∀ v ∈ L, comp v ((prj L x)⁻¹ * x) = 1 := fun v hv => by rw [map_mul, map_inv, comp_prj x L hn hv, inv_mul_cancel]
  refine ⟨by rw [map_mul, map_inv, arch_prj, inv_mul_cancel], h, mem_unitsOff.2 fun v _ => ?_⟩
  by_cases hv : v ∈ L
  · rw [h v hv]; exact one_mem _
  · rw [map_mul, map_inv, comp_prj_not x L hv, inv_one, one_mul]
    exact mem_unitsOff.1 hx v (by simpa using hv)

theorem power_eq_prj {L : List (Place E)} (hn : L.Nodup) {x : GA r E} (hx : x ∈ unitsOff r L.toFinset) : power z x = power z (prj L x) := by
  obtain ⟨h1, -, h3⟩ := rest_mem hn hx
  have := fin_mem h3
  rw [h1, map_one, inv_one, one_mul] at this
  conv_lhs => rw [← mul_inv_cancel_left (prj L x) x, Grand.Jacquet.power_mul, power_principal this, mul_one]

theorem f_eq_prj (hf : InClass α f) (hT : IsForm T α f) {L : List (Place E)} (hn : L.Nodup) (hL : T ⊆ L.toFinset) {x : GA r E}
    (hx : x ∈ unitsOff r L.toFinset) (g : GA r E) : f (g * x) = f (g * prj L x) := by
  obtain ⟨h1, h2, h3⟩ := rest_mem hn hx
  obtain ⟨-, m, hm, h⟩ := hf
  have := Grand.Jacquet.of_principal (S := T) (P := fun κ => f (g * prj L x * κ) = f (g * prj L x)) hm (y := 1)
    (fun κ hκ => by rw [map_one, one_mul, h κ hκ]) (fun v hv y k hk e => by rw [← mul_assoc, (hT.2 v hv).1 k hk, e])
    (unitsOff_mono (Finset.empty_subset _) h3) h1 (fun v hv => by
      rw [h2 v (by simpa using hL hv), map_one]; exact one_mem _)
  rwa [mul_assoc, mul_inv_cancel_left] at this

def archimedeanZetaIntegrand (φ : RealMat r r E → ℂ) (z : ℂ) (y : GL (Fin r) (mixedEmbedding.mixedSpace E)) : ℂ :=
  φ (fun p => y.1 p.1 p.2) * power z (Spectrum.archGL y : GA r E)

theorem continuous_archimedeanZetaIntegrand (hφ : Bump φ) : Continuous (archimedeanZetaIntegrand φ z) :=
  (hφ.1.continuous.comp (continuous_pi fun p => Units.continuous_val.matrix_elem p.1 p.2)).mul
    ((Grand.Edge.continuous_power z).comp Spectrum.continuous_archGL)

theorem kerS_empty (k : ∀ v : Place E, GL (Fin r) (Loc v) → ℂ) : kerS k (archimedeanZetaIntegrand φ z) ∅ =
    ((unitsOff r ∅ : Subgroup (GA r E)) : Set (GA r E)).indicator fun x => φ (realMat x.1) * power z x :=
  Set.indicator_congr fun x hx => by
    simp only [Finset.prod_empty, mul_one]
    rw [power_eq_prj (L := []) List.nodup_nil hx]
    rfl

theorem int_ind (S : Finset (Place E)) (u w : GA r E → ℂ) : ∫ x, ((unitsOff r S : Subgroup (GA r E)) : Set (GA r E)).indicator u x * w x ∂.haar =
    ∫ x in ((unitsOff r S : Subgroup (GA r E)) : Set (GA r E)), u x * w x ∂.haar := by
  rw [← integral_indicator isOpen_unitsOff.measurableSet]
  exact congrArg _ (funext fun x => (Set.indicator_mul_left _ _ _).symm)

theorem truncatedLocalMatrixCharacter_zero₂ {v : Place E} (x : Mv r v) : truncatedLocalMatrixCharacter v 0 x = if ‖x‖ ≤ 1 then 1 else 0 := by
  simp [truncatedLocalMatrixCharacter]

theorem finprod_eq (hΨ : ∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0) {S : Finset (Place E)} (hS : T ⊆ S) {x : GA r E} (hx : x ∈ unitsOff r S) :
    (∏ᶠ v, Ψ v fun i j => ev v (x i j)) = ∏ v ∈ S, Ψ v fun i j => ev v (x i j) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra h
  refine hv ?_
  simp only [hΨ v fun e => h (hS e), truncatedLocalMatrixCharacter_zero₂]
  exact ite_eq_left (norm_iff.2 (Grand.Jacquet.mem_compact_iff.1 (mem_unitsOff.1 hx v h)).1)

theorem chi_eq {S : Finset (Place E)} {x : GA r E} (hx : x ∈ unitsOff r S) :
    chi c x = ∏ v ∈ S, c v ^ (ordAt (comp v x).1.det).toNat := by
  have e : ∀ v, ev v x.1.det = (comp v x).1.det := fun v => by rw [RingHom.map_det]; rfl
  simp only [chi, e]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra h
  refine hv ?_
  simp [ord_unit (mem_K.1 (mem_unitsOff.1 hx v h)).2]

variable (φ Ψ c z) in
def glob (x : GA r E) : ℂ := φ (realMat x.1) * (∏ᶠ v, Ψ v fun i j => ev v (x i j)) * chi c x * power z x

theorem glob_eq (hΨ : ∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0) {S : Finset (Place E)} (hS : T ⊆ S) {x : GA r E} (hx : x ∈ unitsOff r S) :
    glob φ Ψ c z x = archimedeanZetaIntegrand φ z (compArch x) * ∏ v ∈ S, localZetaIntegrand₂ (Ψ v) (c v) z (comp v x) := by
  rw [glob, finprod_eq hΨ hS hx, chi_eq hx, power_eq_prj S.nodup_toList (by simpa using hx), power_prj _ _ _ S.nodup_toList,
    Finset.toList_toFinset]
  simp only [localZetaIntegrand₂, Finset.prod_mul_distrib, archimedeanZetaIntegrand]
  change _ = φ (realMat x.1) * _ * ((∏ v ∈ S, Ψ v fun i j => ev v (x i j)) * _ * _)
  ring

theorem cont_glob (hφ : Bump φ) (hs : ∀ v, IsStep (Ψ v)) (hΨ : ∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0) : Continuous (glob φ Ψ c z) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨S, h1, h2⟩ := ((eventually_unitsOff x).and (eventually_ge_atTop T)).exists
  refine (((continuous_archimedeanZetaIntegrand (z := z) hφ).comp continuous_compArch).mul (continuous_finsetProd S fun v _ =>
    (continuous_kloc (c := c v) (z := z) (hs v)).comp continuous_comp)).continuousAt.congr ?_
  filter_upwards [isOpen_unitsOff.mem_nhds h1] with y hy
  exact (glob_eq hΨ h2 hy).symm

theorem int_glob (hr : 1 ≤ r) (hφ : Bump φ) (hs : ∀ v, IsStep (Ψ v)) (hc : ∀ v, ‖c v‖ ≤ 1) (hΨ : ∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0) (hz : r < z.re) :
    Integrable (glob φ Ψ c z) .haar := by
  have : NeZero r := ⟨by omega⟩
  choose M hM using fun v => (hs v).constant.continuous.bounded_above_of_compact_support (hs v).compact
  have hd : ∀ᶠ δ : ℝ in atTop, ∀ v ∈ T, ∀ x, Ψ v x ≠ 0 → ‖x‖ ≤ δ := by
    refine (eventually_all_finset T).2 fun v _ => ?_
    obtain ⟨R, hR⟩ := (hs v).compact.isCompact.isBounded.exists_norm_le
    filter_upwards [eventually_ge_atTop R] with δ h x hx
    exact (hR x (subset_tsupport _ hx)).trans h
  obtain ⟨δ, hδ, h0⟩ := (hd.and (eventually_gt_atTop 0)).exists
  have hB := Grand.Jacquet.bruhat_cellTest (S := T) (A := (0 : Mat r r E)) (fun v _ i j => by simp) h0 (hφ.2.1.toSchwartzMap hφ.1)
  refine ((Grand.Jacquet.integrable_power hB.1 hz).norm.mul_const (∏ v ∈ T, M v)).mono' (cont_glob hφ hs hΨ).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hM0 : 0 ≤ ∏ v ∈ T, M v := Finset.prod_nonneg fun v _ => (norm_nonneg _).trans (hM v 0)
  obtain ⟨S, h1, h2⟩ := ((eventually_unitsOff x).and (eventually_ge_atTop T)).exists
  rw [glob, finprod_eq hΨ h2 h1, chi_eq h1]
  by_cases hp : (∏ v ∈ S, Ψ v fun i j => ev v (x i j)) = 0
  · rw [hp, mul_zero, zero_mul, zero_mul, norm_zero]
    positivity
  have hcell : Grand.Jacquet.InCell T δ 0 x.1 := fun i j v => by
    rw [Matrix.zero_apply, sub_zero]
    by_cases hv : v ∈ S
    · have := Finset.prod_ne_zero_iff.1 hp v hv
      split_ifs with hT
      · exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => ev v (x i j)) i)).trans (hδ v hT _ this)
      · rw [hΨ v hT, truncatedLocalMatrixCharacter_zero₂] at this
        exact norm_iff.1 (by simpa using this : ‖(fun i j => ev v (x i j) : Mv r v)‖ ≤ 1) i j
    · rw [ite_eq_right fun e => hv (h2 e)]
      exact (Grand.Jacquet.mem_compact_iff.1 (mem_unitsOff.1 h1 v hv)).1 i j
  have b1 : ‖∏ v ∈ S, Ψ v fun i j => ev v (x i j)‖ ≤ ∏ v ∈ T, M v := by
    rw [← Finset.prod_sdiff h2, norm_mul, norm_prod, norm_prod]
    refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v hv => ?_)).trans
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hM v _)
    rw [hΨ v (Finset.mem_sdiff.1 hv).2, truncatedLocalMatrixCharacter_zero₂]
    split_ifs <;> simp
  have b2 : ‖∏ v ∈ S, c v ^ (ordAt (comp v x).1.det).toNat‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc v)
  rw [cellTest, ite_eq_left hcell, norm_mul, norm_mul, norm_mul, norm_mul]
  calc _ ≤ ‖φ (realMat x.1)‖ * (∏ v ∈ T, M v) * 1 * ‖power z x‖ := by gcongr
    _ = ‖power z x‖ * ‖φ (realMat x.1)‖ * ∏ v ∈ T, M v := by ring

end MatrixEulerProduct
open MatrixEulerProduct CuspClassStability

theorem s_euler : St_euler E := by
  intro r hr
  refine ⟨r, fun α β g T f φ Ψ c s hL hf hT hφ hΨ hc hs => funext fun x₀ => ?_⟩
  have := countable_place (E := E)
  set z : ℂ := s + (r - 1) / 2 with hz
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hz' : r < z.re := by simp [hz]; linarith
  set Y := fun v => yl (β v) (Ψ v) (c v * placeNormNegPow v s)
  set p := fun v => (pol (β v) (c v * placeNormNegPow v s))⁻¹
  set B := zInf φ s (T.toList.foldr Y f) x₀
  let k := fun v => localZetaIntegrand₂ (Ψ v) (c v) z
  have hI := hT.1.integrable (int_glob hr hφ (fun v => (hL v).2.1) (fun v => (hL v).2.2) hΨ hz') (measurable_const_mul x₀)
  have h1 := tendsto_setIntegral_of_monotone (s := fun S : Finset (Place E) => ((unitsOff r S : Subgroup (GA r E)) : Set (GA r E)))
    (fun _ => isOpen_unitsOff.measurableSet) (fun _ _ h => unitsOff_mono h) hI.integrableOn
  rw [Set.iUnion_eq_univ_iff.2 fun x => (eventually_unitsOff x).exists, Measure.restrict_univ] at h1
  have H : ∀ v h, InClass α h → InClass α (Y v h) ∧ opv k h v = p v • Y v h := fun v h hh =>
    local_step hr (hL v).1 (hL v).2.1 hh (hL v).2.2 (hc.imp (fun e => congrFun e v) fun e => e v) hs.le
  have h2 : Tendsto (fun S : Finset (Place E) => (∏ v ∈ S, p v) * B) atTop (𝓝 (act (glob φ Ψ c z) f x₀)) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop T] with S hS
    have hn : ((S \ T).toList ++ T.toList.reverse).Nodup :=
      List.nodup_append'.2 ⟨Finset.nodup_toList _, List.nodup_reverse.2 T.nodup_toList, fun a h h' => by simp_all⟩
    have hF : ((S \ T).toList ++ T.toList.reverse).toFinset = S := by
      rw [List.toFinset_append, List.toFinset_reverse, Finset.toList_toFinset, Finset.toList_toFinset, Finset.sdiff_union_of_subset hS]
    have h3 := unfold (k := k) (W := archimedeanZetaIntegrand φ z) (fun v => continuous_kloc (hL v).2.1) (fun v => integrable_kloc (hL v).2.1 (hL v).2.2 hz'.le)
      (continuous_archimedeanZetaIntegrand hφ) (by rw [kerS_empty, integrable_indicator_iff isOpen_unitsOff.measurableSet]; exact integrable_inf hφ z) x₀ _ f hn hT.1
    rw [foldl_eq H _ f hf, ← List.prod_toFinset p hn, List.foldl_append, foldl_fix (S \ T).toList, List.foldl_reverse, kerS_empty] at h3
    · simp only [kerS, int_ind, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ (∏ v ∈ _, p v), integral_const_mul] at h3
      rw [hF] at h3
      refine Eq.trans ?_ h3
      refine setIntegral_congr_fun isOpen_unitsOff.measurableSet fun x hx => ?_
      rw [glob_eq hΨ hS hx, f_eq_prj hf hT hn (hF.symm ▸ hS) (hF.symm ▸ hx)]
    · intro v hv
      have hv' : v ∉ T := (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv)).2
      simp only [Y, hΨ v hv']
      exact (hL v).1.unit f _ _ hf (hT.2 v hv')
  change act (glob φ Ψ c z) f x₀ = (∏' v, p v) * B
  by_cases hB : B = 0
  · simp only [hB, mul_zero] at h2 ⊢
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · have h3 : HasProd p (act (glob φ Ψ c z) f x₀ / B) := by
      have := h2.div_const B
      simp only [mul_div_cancel_right₀ _ hB] at this
      exact this
    rw [h3.tprod_eq, div_mul_cancel₀ _ hB]

end GeneralLinearForms.Arcs
