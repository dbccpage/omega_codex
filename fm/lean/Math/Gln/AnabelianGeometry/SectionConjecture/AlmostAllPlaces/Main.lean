import Gln.AnabelianGeometry.SectionConjecture.Statement.FromHypotheses
import Gln.AnabelianGeometry.SectionConjecture.AlmostAllPlaces.LocalPointsAndRamification

set_option autoImplicit false

namespace SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity Filter Topology NumberField IsDedekindDomain

theorem naturalDensityOne_of_cofinite {K : Type} [Field K] [NumberField K] {S : Set (AnabelianReciprocityLaw.Place K)} (hS : S ∈ cofinite) :
    AnabelianReciprocityLaw.NaturalDensityOne S := by
  have hf (x : ℕ) : {v : AnabelianReciprocityLaw.Place K | v.asIdeal.absNorm ≤ x}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le x).preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext
  have ht : Tendsto (fun x : ℕ => ({v : AnabelianReciprocityLaw.Place K | v.asIdeal.absNorm ≤ x}.ncard : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n => ?_)
    have := AlmostAllPlaces.infinite_places K
    obtain ⟨T, rfl⟩ := Infinite.exists_subset_card_eq (AnabelianReciprocityLaw.Place K) n
    refine (eventually_ge_atTop (T.sup fun v => v.asIdeal.absNorm)).mono fun x hx => ?_
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun v hv => (Finset.le_sup (f := fun v : AnabelianReciprocityLaw.Place K => v.asIdeal.absNorm) hv).trans hx) (hf x)
  have h1 : Tendsto (fun x : ℕ => 1 - (Sᶜ.ncard : ℝ) / {v : AnabelianReciprocityLaw.Place K | v.asIdeal.absNorm ≤ x}.ncard) atTop (𝓝 1) := by
    simpa using (ht.const_div_atTop (Sᶜ.ncard : ℝ)).const_sub 1
  refine h1.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, (eventually_all_finite (mem_cofinite.1 hS)).2 fun v _ =>
    eventually_ge_atTop v.asIdeal.absNorm] with x hx hb
  have e : {v ∈ S | v.asIdeal.absNorm ≤ x} = {v : AnabelianReciprocityLaw.Place K | v.asIdeal.absNorm ≤ x} \ Sᶜ := by ext; simp [and_comm]
  rw [e, eq_div_iff hx.ne', sub_mul, div_mul_cancel₀ _ hx.ne', one_mul, sub_eq_iff_eq_add, ← Nat.cast_add]
  exact congrArg _ (Set.ncard_sdiff_add_ncard_of_subset hb (hf x)).symm

theorem lawAe_of_localToGlobal (h : AnabelianReciprocityLaw.LocalToGlobal) (hD : D) : OncePuncturedCaseAlmostEverywhere := by
  intro K _ _ X g hg hX hloc hram
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hu : X.toLaw.curvePlaces ∈ cofinite := hloc.mono fun v hv => by
    have : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
    let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
    obtain ⟨res, hr⟩ := hD.res K v j
    obtain ⟨F, _, _, S, hF⟩ := hv j res hr
    exact hF.model hr
  obtain ⟨M⟩ := h K X.toLaw 3 (X.isHyperbolic_toLaw g hg hX) (naturalDensityOne_of_cofinite hu) (X.finitelyRamified_toLaw 3 hram)
  exact ⟨_, _, _, _, Ext.realises_of_model M⟩

theorem fieldForm_of_ae (hRR : RiemannRochStatement) (hCa : Canon) (hRE : RiemannExistenceStatement) (hH : MochizukiHomTheorem) (hP : PAe) (hL : OncePuncturedCaseAlmostEverywhere) : FieldForm :=
  have hBa := basics hRR
  have hHu := hurwitz_of_canon hRR hBa hCa
  have h1 := i1 hRR hBa i0
  have hR3 := specialisation_infinite_of_finite hBa (r2 hRR hHu hBa (bertini hRR) i0 h1 (UnramifiedSpecialisation.r1 hRR hHu hBa i0 h1))
  have hG := AlmostAllGoodReduction.good_reduction_almost_all_valuations hRR hBa i0 h1 constExt
  have hB := change_of_constants_bijective hRE profinite_surface_group_properties maximal_unramified_outside_properties constExt hG hRR
  have hM := SurfaceGroups₃.nonabelian_centreFree_cusps_of_riemannExistence hRE profinite_surface_group_properties maximal_unramified_outside_properties constExt hRR hBa
  have hPt := ptAe_of hP hM hB maximal_unramified_outside_properties constExt completion_decomposition_inertia
  end_ae hL hH (exists_extension_of_section (sp hRR hR3 hG hB hRE profinite_surface_group_properties maximal_unramified_outside_properties constExt h1) hM hRE maximal_unramified_outside_properties constExt hRR) hPt
    (fr_of_ae hPt (cu hR3 hG maximal_unramified_outside_properties constExt i0 h1) profinite_surface_group_properties completion_decomposition_inertia constExt) hM profinite_surface_group_properties completion_decomposition_inertia constExt

end SectionsAndComplements.FunctionField₂

theorem SectionsAndComplements.sectionConjecture_ae (hLib : FunctionField₂.RiemannRochCurve.RiemannRochHypotheses) (hRE : FunctionField₂.RiemannExistenceStatement) (hH : FunctionField₂.MochizukiHomTheorem) (hP : FunctionField₂.PAe)
    (hL : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalToGlobal) : SectionConjecture :=
  SchemesToFields.sectionConjecture_of_fieldForm
    (FunctionField₂.fieldForm_of_ae (FunctionField₂.RiemannRochCurve.rr hLib) (FunctionField₂.RiemannRochCurve.canon hLib) hRE hH hP (FunctionField₂.lawAe_of_localToGlobal hL FunctionField₂.completion_decomposition_inertia))
