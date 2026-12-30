import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open Filter Topology
section
variable {I C : Type} [NormedField C] {𝒰 : Ultrafilter I}
theorem exists_tendsto_norm_boundedFamily (a : fnR C 𝒰) : ∃ r : ℝ, Tendsto (fun i => ‖a.1 i‖) 𝒰 (𝓝 r) := by
  obtain ⟨M, hM⟩ : Fn 𝒰 a.1 := a.2
  obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).ultrafilter_le_nhds (𝒰.map fun i => ‖a.1 i‖)
    (by
      rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
      exact hM.mono fun i hi => ⟨norm_nonneg _, hi⟩)
  exact ⟨r, hr⟩
def ultralimitNorm (a : fnR C 𝒰) : ℝ := (exists_tendsto_norm_boundedFamily a).choose
theorem ultralimitNorm_tendsto (a : fnR C 𝒰) : Tendsto (fun i => ‖a.1 i‖) 𝒰 (𝓝 (ultralimitNorm a)) := (exists_tendsto_norm_boundedFamily a).choose_spec
theorem ultralimitNorm_nonneg (a : fnR C 𝒰) : 0 ≤ ultralimitNorm a := ge_of_tendsto' (ultralimitNorm_tendsto a) fun _ => norm_nonneg _
theorem ultralimitNorm_mul (a b : fnR C 𝒰) : ultralimitNorm (a * b) = ultralimitNorm a * ultralimitNorm b :=
  tendsto_nhds_unique (ultralimitNorm_tendsto _) (((ultralimitNorm_tendsto a).mul (ultralimitNorm_tendsto b)).congr fun _ => (norm_mul _ _).symm)
theorem ultralimitNorm_add (a b : fnR C 𝒰) : ultralimitNorm (a + b) ≤ ultralimitNorm a + ultralimitNorm b :=
  le_of_tendsto_of_tendsto' (ultralimitNorm_tendsto _) ((ultralimitNorm_tendsto a).add (ultralimitNorm_tendsto b)) fun _ => norm_add_le _ _
theorem ultralimitNorm_neg (a : fnR C 𝒰) : ultralimitNorm (-a) = ultralimitNorm a :=
  tendsto_nhds_unique (ultralimitNorm_tendsto _) ((ultralimitNorm_tendsto a).congr fun _ => (norm_neg _).symm)
theorem ultralimitNorm_of_eventually {a : fnR C 𝒰} {r : ℝ} (h : ∀ᶠ i in 𝒰, ‖a.1 i‖ = r) : ultralimitNorm a = r :=
  tendsto_nhds_unique (ultralimitNorm_tendsto _) (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm))
def nullFamilyIdeal (C : Type) [NormedField C] (𝒰 : Ultrafilter I) : Ideal (fnR C 𝒰) where
  carrier := {a | ultralimitNorm a = 0}
  zero_mem' := ultralimitNorm_of_eventually (Eventually.of_forall fun _ => norm_zero)
  add_mem' := by
    intro a b ha hb
    have h := ultralimitNorm_add a b
    rw [Set.mem_ofPred_eq] at ha hb
    rw [ha, hb, add_zero] at h
    exact le_antisymm h (ultralimitNorm_nonneg _)
  smul_mem' := by
    intro c a ha
    rw [Set.mem_ofPred_eq] at ha
    rw [Set.mem_ofPred_eq, smul_eq_mul, ultralimitNorm_mul, ha, mul_zero]
theorem mem_nullFamilyIdeal_iff {a : fnR C 𝒰} : a ∈ nullFamilyIdeal C 𝒰 ↔ ultralimitNorm a = 0 := Iff.rfl
theorem ultralimitNorm_congr {a b : fnR C 𝒰} (h : a - b ∈ nullFamilyIdeal C 𝒰) : ultralimitNorm a = ultralimitNorm b := by
  have h1 := ultralimitNorm_add (a - b) b
  have h2 := ultralimitNorm_add (-(a - b)) a
  rw [mem_nullFamilyIdeal_iff] at h
  rw [ultralimitNorm_neg, h, zero_add, show -(a - b) + a = b by ring] at h2
  rw [h, zero_add, sub_add_cancel] at h1
  exact le_antisymm h1 h2
theorem exists_one_sub_mul_mem_nullFamilyIdeal {a : fnR C 𝒰} (ha : a ∉ nullFamilyIdeal C 𝒰) : ∃ b : fnR C 𝒰, 1 - b * a ∈ nullFamilyIdeal C 𝒰 := by
  have h0 : ultralimitNorm a ≠ 0 := ha
  have h1 := (ultralimitNorm_tendsto a).inv₀ h0
  have h2 : ∀ᶠ i in 𝒰, ‖a.1 i‖ ≠ 0 := (ultralimitNorm_tendsto a).eventually_ne h0
  have h3 : Fn 𝒰 fun i => (a.1 i)⁻¹ :=
    ⟨(ultralimitNorm a)⁻¹ + 1, (h1.eventually (eventually_le_nhds (lt_add_one _))).mono fun i hi => by rwa [norm_inv]⟩
  refine ⟨⟨_, h3⟩, ultralimitNorm_of_eventually (h2.mono fun i hi => ?_)⟩
  change ‖1 - (a.1 i)⁻¹ * a.1 i‖ = 0
  rw [inv_mul_cancel₀ (norm_ne_zero_iff.1 hi), sub_self, norm_zero]
instance nullFamilyIdeal_isMaximal : (nullFamilyIdeal C 𝒰).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have h1 : ultralimitNorm (1 : fnR C 𝒰) = 1 := ultralimitNorm_of_eventually (Eventually.of_forall fun _ => norm_one)
    rw [mem_nullFamilyIdeal_iff, h1] at h
    exact one_ne_zero h
  · obtain ⟨b, hb⟩ := exists_one_sub_mul_mem_nullFamilyIdeal hx
    have := J.add_mem (hJ hb) (J.mul_mem_left b hxJ)
    rwa [sub_add_cancel] at this
def standardPartField (C : Type) [NormedField C] (𝒰 : Ultrafilter I) : Type := fnR C 𝒰 ⧸ nullFamilyIdeal C 𝒰
instance standardPartField_field : Field (standardPartField C 𝒰) := Ideal.Quotient.field (nullFamilyIdeal C 𝒰)
def standardPartMk : fnR C 𝒰 →+* standardPartField C 𝒰 := Ideal.Quotient.mk (nullFamilyIdeal C 𝒰)
theorem standardPartMk_surjective : Function.Surjective (standardPartMk : fnR C 𝒰 → standardPartField C 𝒰) := Ideal.Quotient.mk_surjective
theorem standardPartMk_eq {a b : fnR C 𝒰} : standardPartMk a = standardPartMk b ↔ a - b ∈ nullFamilyIdeal C 𝒰 := Ideal.Quotient.eq
def standardPartNorm (x : standardPartField C 𝒰) : ℝ := ultralimitNorm (standardPartMk_surjective x).choose
theorem standardPartNorm_isProPPuncturedSphereGroup (a : fnR C 𝒰) : standardPartNorm (standardPartMk a) = ultralimitNorm a :=
  ultralimitNorm_congr (standardPartMk_eq.1 (standardPartMk_surjective (standardPartMk a)).choose_spec)
def standardPartAbs : AbsoluteValue (standardPartField C 𝒰) ℝ where
  toFun := standardPartNorm
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := standardPartMk_surjective x
    obtain ⟨b, rfl⟩ := standardPartMk_surjective y
    rw [← map_mul, standardPartNorm_isProPPuncturedSphereGroup, standardPartNorm_isProPPuncturedSphereGroup, standardPartNorm_isProPPuncturedSphereGroup, ultralimitNorm_mul]
  nonneg' _ := ultralimitNorm_nonneg _
  eq_zero' x := by
    obtain ⟨a, rfl⟩ := standardPartMk_surjective x
    change standardPartNorm _ = 0 ↔ _
    rw [standardPartNorm_isProPPuncturedSphereGroup, ← map_zero standardPartMk, standardPartMk_eq, sub_zero, mem_nullFamilyIdeal_iff]
  add_le' x y := by
    obtain ⟨a, rfl⟩ := standardPartMk_surjective x
    obtain ⟨b, rfl⟩ := standardPartMk_surjective y
    change standardPartNorm _ ≤ standardPartNorm _ + standardPartNorm _
    rw [← map_add, standardPartNorm_isProPPuncturedSphereGroup, standardPartNorm_isProPPuncturedSphereGroup, standardPartNorm_isProPPuncturedSphereGroup]
    exact ultralimitNorm_add a b
instance standardPartField_normedField : NormedField (standardPartField C 𝒰) := standardPartAbs.toNormedField
theorem norm_standardPartMk (a : fnR C 𝒰) : ‖standardPartMk a‖ = ultralimitNorm a := standardPartNorm_isProPPuncturedSphereGroup a
open Classical in
def standardPartOfFamily (𝒰 : Ultrafilter I) (a : I → C) : standardPartField C 𝒰 := if h : Fn 𝒰 a then standardPartMk ⟨a, h⟩ else 0
theorem stfL_coe_eq_standardPartMk (a : fnR C 𝒰) : standardPartOfFamily 𝒰 a.1 = standardPartMk a := dif_pos a.2
theorem li_standardPartField : IsStandardPartMap 𝒰 (standardPartOfFamily 𝒰 : (I → C) → standardPartField C 𝒰) where
  add a b ha hb := by
    rw [stfL_coe_eq_standardPartMk ⟨a, ha⟩, stfL_coe_eq_standardPartMk ⟨b, hb⟩, ← map_add]
    exact stfL_coe_eq_standardPartMk ((⟨a, ha⟩ : fnR C 𝒰) + (⟨b, hb⟩ : fnR C 𝒰))
  mul a b ha hb := by
    rw [stfL_coe_eq_standardPartMk ⟨a, ha⟩, stfL_coe_eq_standardPartMk ⟨b, hb⟩, ← map_mul]
    exact stfL_coe_eq_standardPartMk ((⟨a, ha⟩ : fnR C 𝒰) * (⟨b, hb⟩ : fnR C 𝒰))
  nrm a ha := by
    rw [stfL_coe_eq_standardPartMk ⟨a, ha⟩, norm_standardPartMk]
    exact ultralimitNorm_tendsto ⟨a, ha⟩
  sur x := by
    obtain ⟨a, rfl⟩ := standardPartMk_surjective x
    exact ⟨a.1, a.2, stfL_coe_eq_standardPartMk a⟩
variable {D : Type} [NormedField D] {l : (I → C) → D}
theorem li_hom_surjective (H : IsStandardPartMap 𝒰 l) : Function.Surjective H.hom := fun x => by
  obtain ⟨a, ha, rfl⟩ := H.sur x
  exact ⟨⟨a, ha⟩, rfl⟩
theorem isUltrametricDist_of_li [IsUltrametricDist C] (H : IsStandardPartMap 𝒰 l) : IsUltrametricDist D := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  obtain ⟨a, rfl⟩ := li_hom_surjective H x
  obtain ⟨b, rfl⟩ := li_hom_surjective H y
  rw [← map_add]
  exact le_of_tendsto_of_tendsto' (H.nrm _ (a + b).2) ((H.nrm _ a.2).max (H.nrm _ b.2))
    fun _ => IsUltrametricDist.norm_add_le_max _ _
theorem fn_of_isRoot_monic (P : Polynomial (fnR C 𝒰)) (hP : P.Monic) (x : I → C)
    (hx : ∀ i, (P.map (fnEv 𝒰 i)).IsRoot (x i)) : Fn 𝒰 x := by
  have hc : ∀ k, ∃ M : ℝ, ∀ᶠ i in 𝒰, ‖(P.coeff k).1 i‖ ≤ M := fun k => (P.coeff k).2
  choose M hM using hc
  refine ⟨((Finset.range P.natDegree).sup fun k => (M k).toNNReal : NNReal) + 1, ?_⟩
  have h1 : ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ Finset.range P.natDegree, ‖(P.coeff k).1 i‖ ≤ M k :=
    (eventually_all_finset _).2 fun k _ => hM k
  refine h1.mono fun i hi => ?_
  have hm := hP.map (fnEv 𝒰 i)
  have h2 := (hx i).norm_lt_cauchyBound hm.ne_zero
  rw [Polynomial.cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, hP.natDegree_map] at h2
  have h3 : ((Finset.range P.natDegree).sup fun k => ‖(P.map (fnEv 𝒰 i)).coeff k‖₊) ≤
      (Finset.range P.natDegree).sup fun k => (M k).toNNReal := by
    refine Finset.sup_mono_fun fun k hk => ?_
    rw [Polynomial.coeff_map, fnEv_apply, ← NNReal.coe_le_coe]
    exact (hi k hk).trans (Real.le_coe_toNNReal _)
  have h4 := h2.le.trans (add_le_add h3 le_rfl)
  exact_mod_cast h4
theorem isAlgClosed_of_li [IsAlgClosed C] (H : IsStandardPartMap 𝒰 l) : IsAlgClosed D := by
  refine IsAlgClosed.of_exists_root D fun p hp hi => ?_
  obtain ⟨P, rfl, hd, hP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ (li_hom_surjective H) p)) hp
  have hpos : 0 < P.natDegree := hd ▸ hi.natDegree_pos
  have hr : ∀ i, ∃ x, (P.map (fnEv 𝒰 i)).IsRoot x := fun i =>
    IsAlgClosed.exists_root _ (Polynomial.natDegree_pos_iff_degree_pos.1 (by rwa [hP.natDegree_map])).ne'
  choose x hx using hr
  let y : fnR C 𝒰 := ⟨x, fn_of_isRoot_monic P hP x hx⟩
  have hy : P.eval y = 0 := by
    refine Subtype.ext (funext fun i => ?_)
    have h1 : (P.map (fnEv 𝒰 i)).eval (fnEv 𝒰 i y) = 0 := hx i
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
    exact h1
  exact ⟨H.hom y, by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]⟩
end
theorem standardPartFieldExists_holds : StandardPartFieldExists := fun _ C _ _ _ 𝒰 =>
  ⟨⟨standardPartField C 𝒰, inferInstance, standardPartOfFamily 𝒰, li_standardPartField⟩, fun _ _ _ H => ⟨isUltrametricDist_of_li H, isAlgClosed_of_li H⟩⟩
end ProPGrothendieck.SeriesGrowthTranscendence
