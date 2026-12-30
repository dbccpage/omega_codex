import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SurfaceGroupComparison

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
theorem exists_isProPSurfaceGroup (p : ℕ) [Fact p.Prime] (g : ℕ) (hp : p ≠ 2) (hg : 2 ≤ g) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
    (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (a b : Fin g → Q), ProP p Q ∧ IsProPSurfaceGroup p a b := by
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, -, hπ, -, h0, -⟩ := (ProfiniteSurfaceLocalTheorem.instances_section_condition p hp).2 g hg
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have h1 : IsProPSurfaceGroup p α β := ProSigmaSurfaceGroups.sf_of_sfS (Set.mem_univ p) (ProSigmaSurfaceGroups.profiniteSurface_of_preAll hg h0)
  have h2 := SurfaceActionWeightCriterion.sf_comp_mulEquiv (Subgroup.topEquiv (G := π.ker)).symm (continuous_id.subtype_mk _) continuous_subtype_val h1
  obtain ⟨⟨F, _, _, _, _, _, _, q, hq⟩, h3⟩ := ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p π.ker ⊤ isOpen_univ
  exact ⟨F, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, (h3 F q hq).1, ProSigmaSurfaceGroups.isProPSurfaceGroup_comp_proP_quotient isOpen_univ hq h2⟩
section
variable (Q : Type) [Group Q] [TopologicalSpace Q]
def endomorphismsEquicontinuous : Prop := ∀ U ∈ 𝓝 (1 : Q), ∀ᶠ x in 𝓝 (1 : Q), ∀ f : Q →* Q, Continuous f → f x ∈ U
def meS : Submonoid (Monoid.End Q) where
  carrier := {f | Continuous f}
  one_mem' := continuous_id
  mul_mem' := fun {f g} h k => show Continuous (f ∘ g) from Continuous.comp h k
def meM : Type := meS Q
instance continuous_end_monoid : Monoid (meM Q) := inferInstanceAs (Monoid (meS Q))
variable {Q}
def meF (f : meM Q) : Q →* Q := f.1
theorem continuous_endomorphism_apply (f : meM Q) : Continuous (meF f) := f.2
theorem endomorphism_mul_apply (f h : meM Q) (x : Q) : meF (f * h) x = meF f (meF h x) := rfl
theorem endomorphism_one_apply (x : Q) : meF 1 x = x := rfl
theorem endomorphism_coe_injective : Function.Injective fun f : meM Q => (meF f : Q → Q) := fun _ _ h => Subtype.ext (DFunLike.coe_injective h)
instance continuous_end_topologicalSpace : TopologicalSpace (meM Q) := .induced (fun f => (meF f : Q → Q)) inferInstance
theorem isEmbedding_meF : IsEmbedding fun f : meM Q => (meF f : Q → Q) := ⟨⟨rfl⟩, endomorphism_coe_injective⟩
theorem continuous_meF_apply (x : Q) : Continuous fun f : meM Q => meF f x := (continuous_apply x).comp isEmbedding_meF.continuous
theorem continuous_of_continuous_meF_apply {X : Type} [TopologicalSpace X] {F : X → meM Q} (h : ∀ x, Continuous fun t => meF (F t) x) : Continuous F :=
  isEmbedding_meF.continuous_iff.2 (continuous_pi h)
instance continuous_end_t2Space [T2Space Q] : T2Space (meM Q) := isEmbedding_meF.t2Space
variable [IsTopologicalGroup Q]
theorem continuous_meF_uncurry_of_equicontinuous (h : endomorphismsEquicontinuous Q) : Continuous fun x : meM Q × Q => meF x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h1 : Tendsto (fun x : meM Q × Q => meF x.1 y.2) (𝓝 y) (𝓝 (meF y.1 y.2)) := ((continuous_meF_apply y.2).comp continuous_fst).tendsto y
  have h2 : Tendsto (fun x : meM Q × Q => y.2⁻¹ * x.2) (𝓝 y) (𝓝 1) := (continuous_const.mul continuous_snd).tendsto' _ _ (inv_mul_cancel _)
  have h3 : Tendsto (fun x : meM Q × Q => meF x.1 (y.2⁻¹ * x.2)) (𝓝 y) (𝓝 1) := fun U hU =>
    (h2.eventually (h U hU)).mono fun x hx => hx _ (continuous_endomorphism_apply _)
  have h4 := h1.mul h3
  simp only [← map_mul, mul_inv_cancel_left, mul_one] at h4
  exact h4
theorem continuousMul_meM_of_equicontinuous (h : endomorphismsEquicontinuous Q) : ContinuousMul (meM Q) :=
  ⟨continuous_of_continuous_meF_apply fun x => (continuous_meF_uncurry_of_equicontinuous h).comp (continuous_fst.prodMk ((continuous_meF_apply x).comp continuous_snd))⟩
variable [CompactSpace Q]
theorem compactSpace_meM_of_equicontinuous [T2Space Q] (h : endomorphismsEquicontinuous Q) : CompactSpace (meM Q) := by
  refine IsClosedEmbedding.compactSpace ⟨isEmbedding_meF, isClosed_of_closure_subset fun F hF => ?_⟩
  have h1 : ∀ x y, F (x * y) = F x * F y := fun x y =>
    closure_minimal (t := {F : Q → Q | F (x * y) = F x * F y}) (by rintro _ ⟨f, rfl⟩; exact map_mul (meF f) x y) (isClosed_eq (by fun_prop) (by fun_prop)) hF
  have h2 : Continuous (MonoidHom.mk' F h1) := by
    refine continuous_of_continuousAt_one _ ?_
    rw [ContinuousAt, map_one, (closed_nhds_basis (1 : Q)).tendsto_right_iff]
    exact fun U hU => (h U hU.1).mono fun x hx =>
      closure_minimal (t := {F : Q → Q | F x ∈ U}) (by rintro _ ⟨f, rfl⟩; exact hx _ (continuous_endomorphism_apply f)) (hU.2.preimage (continuous_apply x)) hF
  exact ⟨⟨MonoidHom.mk' F h1, h2⟩, rfl⟩
theorem endomorphismsEquicontinuous_of_proP [TotallyDisconnectedSpace Q] {p : ℕ} [Fact p.Prime] {g : ℕ} {a b : Fin g → Q} (hP : ProP p Q) (h : IsProPSurfaceGroup p a b) : endomorphismsEquicontinuous Q := by
  intro U hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior U) isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨n, hn⟩ := hP N.toSubgroup N.isOpen inferInstance
  have hp : IsPGroup p (Q ⧸ N.toSubgroup) := IsPGroup.of_card hn
  have hf : {t : Q →* Q ⧸ N.toSubgroup | IsLocallyConstant t}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => (t ∘ a, t ∘ b)) (Set.toFinite _) fun t ht s hs e => ?_
    have hr : rel (t ∘ a) (t ∘ b) = 1 := by rw [← ProSigmaSurfaceGroups.map_surfaceRel, h.2.1, map_one]
    exact (h.2.2 _ hp _ _ hr).unique ⟨ht, rfl, rfl⟩ ⟨hs, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  have h1 : ∀ᶠ x in 𝓝 (1 : Q), ∀ t ∈ {t : Q →* Q ⧸ N.toSubgroup | IsLocallyConstant t}, t x = t 1 :=
    (eventually_all_finite hf).2 fun t ht => IsLocallyConstant.eventually_eq ht 1
  refine h1.mono fun x hx f hc => interior_subset (hN ?_)
  have h2 := hx ((QuotientGroup.mk' N.toSubgroup).comp f) ((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N.toSubgroup N.isOpen).comp_continuous hc)
  rw [map_one] at h2
  exact (QuotientGroup.eq_one_iff _).1 h2
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
