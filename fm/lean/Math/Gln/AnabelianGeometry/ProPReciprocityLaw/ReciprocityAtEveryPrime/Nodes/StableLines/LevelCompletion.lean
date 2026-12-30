import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GaloisActionOnPuncturedCurveGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.TorelliPowerCommutators

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
open Filter Topology Function Module

attribute [local instance] Descent.Levels.compactSpace_openSubgroup

variable {p : ℕ} [Fact p.Prime] {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
  {θ : Character p Q}

section inflation
variable {q : P →* Q} (hq : IsQuotientMap q)
include hq

theorem exists_comp_eq {f : P → PadicAlgCl p} (hf : f ∈ cohomology (θ.comp q)) (ker : ∀ x ∈ q.ker, f x = 0) :
    ∃ f' ∈ cohomology θ, f' ∘ q = f := by
  obtain ⟨cont, zero, add, conj⟩ := mem_cohomology.1 hf
  obtain ⟨f', rfl⟩ := (factorsThrough_iff (f := q) f).1 fun x y e => by
    by_cases h : θ (q x) = 1
    · simpa [ker (x⁻¹ * y) (by simp [e])] using (add x h (x⁻¹ * y) (by simp [e])).symm
    · rw [zero x h, zero y (by rwa [e] at h)]
  refine ⟨f', mem_cohomology.2 ⟨hq.continuous_iff.2 cont, ?_⟩, rfl⟩
  simp only [hq.surjective.forall]
  exact ⟨zero, by simpa using add, by simpa using conj⟩

theorem HasNoInvariants.finrank_le {M : Set (MulAut P)} {M' : Set (MulAut Q)} (h : HasNoInvariants θ M')
    (lifts : ∀ β ∈ M', FixesCharacter θ β ∧ ∃ α ∈ M, Continuous α ∧ ∀ x, q (α x) = β (q x)) {T : Finset P}
    (hT : ∀ f ∈ cohomology (θ.comp q), (∀ y ∈ T, f y = 0) → ∀ x ∈ q.ker, f x = 0) :
    finrank (PadicAlgCl p) (fixedSpace (memberAction (θ.comp q) '' M)) ≤ T.card ∧
      finrank (PadicAlgCl p) (fixedSpace (pullback (θ.comp q) (θ.comp q) '' M)) ≤ T.card := by
  obtain ⟨ι, hι⟩ : ∃ ι : cohomology θ →ₗ[PadicAlgCl p] cohomology (θ.comp q), ∀ f, (ι f).1 = f.1 ∘ q :=
    ⟨(LinearMap.funLeft _ _ q).restrict fun _ => comp_mem_cohomology q hq.continuous fun _ => rfl, fun _ => rfl⟩
  have injective : Injective ι := fun f g e => Subtype.ext (hq.surjective.injective_comp_right (by simp only [← hι, e]))
  have onto (f : cohomology (θ.comp q)) (hf : ∀ y : T, f.1 y = 0) : ∃ f', ι f' = f :=
    let ⟨f', mem, e⟩ := exists_comp_eq hq f.2 (hT f f.2 fun y hy => hf ⟨y, hy⟩)
    ⟨⟨f', mem⟩, Subtype.ext ((hι _).trans e)⟩
  have commute (β) (hβ : β ∈ M') : ∃ α ∈ M, ∀ f, ι (pullback θ θ β f) = pullback _ _ α (ι f) := by
    obtain ⟨fixes, α, hα, cont, e⟩ := lifts β hβ
    have : FixesCharacter (θ.comp q) α := ⟨cont, by simp [e, fixes.2]⟩
    exact ⟨α, hα, fun f => Subtype.ext (by simp [hι, fixes.coe_pullback, this.coe_pullback, comp_def, e])⟩
  let values (y : T) := memberClass (θ.comp q) y
  constructor
  · have := FiniteDimensional.span_of_finite (PadicAlgCl p) (Set.finite_range values)
    refine (Submodule.finrank_mono fun v hv => mem_span_of_iInf_ker_le_ker (L := values) fun f hf => ?_).trans
      ((finrank_range_le_card values).trans (by simp))
    obtain ⟨f, rfl⟩ := onto f ((Submodule.mem_iInf _).1 hf)
    refine LinearMap.congr_fun ((Submodule.eq_bot_iff _).1 h.1 (v ∘ₗ ι) (mem_fixedSpace.2 fun β hβ => ?_)) f
    obtain ⟨α, hα, e⟩ := commute β hβ
    exact LinearMap.ext fun f => (congrArg v (e f)).trans (LinearMap.congr_fun (mem_fixedSpace.1 hv α hα) (ι f))
  · refine (LinearMap.finrank_le_finrank_of_injective (f := .pi values ∘ₗ Submodule.subtype _) <|
      (injective_iff_map_eq_zero _).2 fun ⟨f, hf⟩ zero => ?_).trans (by simp)
    obtain ⟨f, rfl⟩ := onto f (congrFun zero)
    obtain rfl := (Submodule.eq_bot_iff _).1 h.2 f <| mem_fixedSpace.2 fun β hβ =>
      let ⟨α, hα, e⟩ := commute β hβ
      injective ((e f).trans (mem_fixedSpace.1 hf α hα))
    simp

end inflation

variable {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {z : J → D} {C : PuncturedCurve p z}
  {U₀ U : OpenNormalSubgroup D}

variable (C U) in
structure IsCompletionOfLevel (Y : Curve p (PadicAlgCl p) Q) (q : U.toSubgroup →* Q) : Prop where
  isQuotientMap : IsQuotientMap q
  ker : q.ker = (Subgroup.closure {x : U.toSubgroup | x.1 ∈ cuspidal z}).topologicalClosure
  lifts : ∀ᶠ σ in localGalois p, ∃ α ∈ C.monodromy U, ∀ x, q (α x) = Y.aut σ (q x)

theorem conjNormal_mem_monodromy (γ : D) : MulAut.conjNormal γ ∈ C.monodromy U := ⟨C.incl γ, by simp⟩

theorem IsCompletionOfLevel.apply_eq_zero {Y : Curve p (PadicAlgCl p) Q} {q : U.toSubgroup →* Q} (h : IsCompletionOfLevel C U Y q)
    {T : Finset U.toSubgroup} (mem : ∀ y ∈ T, y.1 ∈ cuspidal z)
    (hT : ∀ x : U.toSubgroup, x.1 ∈ cuspidal z → ∃ y ∈ T, ∃ u, u⁻¹ * x * u ∈ procyclicSubgroup y) (f)
    (hf : f ∈ cohomology (θ.comp q)) (zero : ∀ y ∈ T, f y = 0) : ∀ x ∈ q.ker, f x = 0 := by
  obtain ⟨cont, -, add, conj⟩ := mem_cohomology.1 hf
  replace add {x y} (hx : q x = 1) (hy : q y = 1) := add x (by simp [hx]) y (by simp [hy])
  have one : f 1 = 0 := by simpa using add q.map_one q.map_one
  let K : Subgroup U.toSubgroup :=
    { carrier := {x | x ∈ q.ker ∧ f x = 0}
      one_mem' := ⟨one_mem _, one⟩
      mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, by rw [add hx.1 hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem' hx := ⟨inv_mem hx.1, by simpa [one, hx.2] using (add hx.1 (q.ker.inv_mem hx.1)).symm⟩ }
  have closed : IsClosed (K : Set U.toSubgroup) :=
    .inter (s₁ := q.ker) (h.ker ▸ Subgroup.isClosed_topologicalClosure _) (isClosed_eq cont continuous_const)
  have cusp {x : U.toSubgroup} (hx : x.1 ∈ cuspidal z) : x ∈ q.ker := h.ker.ge (subset_closure (Subgroup.subset_closure hx))
  refine fun x hx => (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le K).2 fun x hx => ⟨cusp hx, ?_⟩) closed
    (h.ker.le hx)).2
  obtain ⟨y, hy, u, hu⟩ := hT x hx
  have gen : y ∈ K := ⟨cusp (mem y hy), zero y hy⟩
  have := (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 gen) closed hu).2
  simpa [this] using conj u⁻¹ x

variable [CompactSpace D] [TotallyDisconnectedSpace D] (A : C.Filling U₀)

theorem exists_isCompletionOfLevel (le : U.toSubgroup ≤ U₀.toSubgroup) (cusps : cuspidal z ∩ U₀ ⊆ U) {V : OpenNormalSubgroup A.Q}
    (hV : ∀ x, A.q x ∈ V.toSubgroup ↔ x.1 ∈ U.toSubgroup) : ∃ q, IsCompletionOfLevel C U (A.Y.restrict V.toOpenSubgroup) q := by
  have embedding : IsEmbedding (Subgroup.inclusion le) := .inclusion le
  refine ⟨(A.q.comp (Subgroup.inclusion le)).codRestrict V.toSubgroup fun x => (hV _).2 x.2,
    .of_surjective_continuous (fun ⟨y, hy⟩ => ?_) ((A.continuous.comp embedding.continuous).subtype_mk _), ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := A.surjective y
    exact ⟨⟨x, (hV x).1 hy⟩, rfl⟩
  · have : {x : U₀.toSubgroup | x.1 ∈ cuspidal z} = Subgroup.inclusion le '' {x | x.1 ∈ cuspidal z} :=
      Set.ext fun x => ⟨fun h => ⟨⟨x, cusps ⟨h, x.2⟩⟩, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
    rw [MonoidHom.ker_codRestrict, ← MonoidHom.comap_ker, A.ker, this, ← MonoidHom.map_closure]
    exact SetLike.ext' (embedding.closure_eq_preimage_closure_image _).symm
  have galois := Density.Torelli.eventually_mem_galois (A.Y.restrict V.toOpenSubgroup)
  rw [← C.map_eq_localGalois, eventually_map] at galois ⊢
  filter_upwards [galois, A.eventually_conj _ univ_mem, C.eventually_coe_levelAut U, C.eventually_coe_levelAut U₀]
    with e galois ⟨γ, _, hγ⟩ hU hU₀
  obtain ⟨u, rfl⟩ := A.surjective γ
  refine ⟨_, mul_mem (conjNormal_mem_monodromy u.1⁻¹) ⟨e, hU⟩, fun x => Subtype.ext ?_⟩
  rw [Curve.coe_restrict_aut (h := galois)]
  refine (congrArg A.q (a₂ := u⁻¹ * C.levelAut U₀ e (Subgroup.inclusion le x) * u) (Subtype.ext ?_)).trans ?_
  · simp [hU, hU₀]
  · simp [hγ, mul_assoc]

theorem exists_level (V₁ : OpenNormalSubgroup A.Q) : ∃ U₁ ≤ U₀, cuspidal z ∩ U₀ ⊆ U₁ ∧
    ∀ U ≤ U₁, cuspidal z ∩ U₀ ⊆ U → ∃ V ≤ V₁, ∃ q, IsCompletionOfLevel C U (A.Y.restrict V.toOpenSubgroup) q := by
  let B := (V₁.toSubgroup.comap A.q).map U₀.toSubgroup.subtype
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (B : Set D))
    (U₀.isOpen.isOpenMap_subtype_val _ (V₁.isOpen.preimage A.continuous)) B.one_mem
  have core : B.normalCore ≤ U₀.toSubgroup := B.normalCore_le.trans (Subgroup.map_subtype_le _)
  refine ⟨⟨⟨B.normalCore, Subgroup.isOpen_mono (Subgroup.normal_le_normalCore (N := N.toSubgroup).2 hN) N.isOpen⟩,
    B.normalCore_normal⟩, core, fun x ⟨hx, mem⟩ γ => ⟨⟨_, U₀.isNormal'.conj_mem x mem γ⟩, ?_, rfl⟩, fun U le cusps => ?_⟩
  · exact Subgroup.ker_le_comap _ _ <| A.ker.ge <| subset_closure <| Subgroup.subset_closure <| by
      simpa using C.act_mem_cuspidal (C.incl γ) hx
  let W := U.toSubgroup.subgroupOf U₀.toSubgroup
  have eq : (W.map A.q).comap A.q = W := Subgroup.comap_map_eq_self <| A.ker.trans_le <|
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x hx => cusps ⟨hx, x.2⟩)
      (U.isClosed.preimage continuous_subtype_val)
  have isOpen : IsOpen (W.map A.q : Set A.Q) := (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (.of_surjective_continuous A.surjective A.continuous)).isOpenMap _ (U.isOpen.preimage continuous_subtype_val)
  refine ⟨⟨⟨W.map A.q, isOpen⟩, .map inferInstance _ A.surjective⟩, ?_,
    exists_isCompletionOfLevel A (fun _ h => core (le h)) cusps (Subgroup.ext_iff.1 eq)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (Subgroup.mem_map_iff_mem (K := V₁.toSubgroup.comap A.q) (Subgroup.subtype_injective _)).1 (B.normalCore_le (le hx))

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
