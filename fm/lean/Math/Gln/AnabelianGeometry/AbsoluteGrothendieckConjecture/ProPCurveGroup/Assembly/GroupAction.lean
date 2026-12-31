import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Existence

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G M Ω : Type} [Group G] [Field M] [Field Ω] [Algebra M Ω]

theorem exists_conjugation_action (s : G →* RingAut Ω) (h : ∀ (σ : G) (z : M), ∃ z' : M, s σ (algebraMap M Ω z) = algebraMap M Ω z') :
    ∃ c : G →* MulAut (Ω ≃ₐ[M] Ω), ∀ (σ : G) (γ : Ω ≃ₐ[M] Ω) (z : Ω), c σ γ (s σ z) = s σ (γ z) := by
  have hi : ∀ (σ : G) (z : Ω), s σ (s σ⁻¹ z) = z := fun σ z => by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  choose c0 hc0 using fun σ : G => as_conj (M := M) (s σ) (fun z => by
    obtain ⟨z', hz'⟩ := h σ⁻¹ z
    exact ⟨z', by rw [← hz', hi]⟩)
  have hm : ∀ (σ τ : G) (γ : Ω ≃ₐ[M] Ω), c0 (σ * τ) γ = c0 σ (c0 τ γ) := fun σ τ γ => AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := (s (σ * τ)).surjective z
    rw [hc0, map_mul, RingAut.mul_apply, RingAut.mul_apply, hc0, hc0]
  have h1 : ∀ γ : Ω ≃ₐ[M] Ω, c0 1 γ = γ := fun γ => AlgEquiv.ext fun z => by
    have := hc0 1 γ z
    rwa [map_one] at this
  let A : G → MulAut (Ω ≃ₐ[M] Ω) := fun σ =>
    { toFun := c0 σ
      invFun := c0 σ⁻¹
      left_inv := fun z => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun z => by rw [← hm, mul_inv_cancel, h1]
      map_mul' := fun γ δ => AlgEquiv.ext fun z => by
        obtain ⟨z, rfl⟩ := (s σ).surjective z
        rw [hc0, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc0, hc0] }
  exact ⟨MonoidHom.mk' A fun σ τ => MulEquiv.ext (hm σ τ), hc0⟩

theorem isOpen_setOf_algEquiv_apply_eq [Algebra.IsAlgebraic M Ω] (z w : Ω) : IsOpen {γ : Ω ≃ₐ[M] Ω | γ z = w} := by
  rw [isOpen_iff_mem_nhds]
  intro γ hγ
  have h1 : ContinuousAt (fun δ : Ω ≃ₐ[M] Ω => γ⁻¹ * δ) γ := (continuous_const.mul continuous_id).continuousAt
  refine Filter.mem_of_superset (h1 (by simpa using as_open_fix z)) fun δ hδ => ?_
  have h2 : γ⁻¹ (δ z) = z := hδ
  show δ z = w
  rw [← show γ z = w from hγ]
  exact (γ.apply_symm_apply (δ z)).symm.trans (congrArg γ h2)

theorem continuous_algEquiv_of_eventually_eq [Algebra.IsAlgebraic M Ω] {X : Type} [TopologicalSpace X] (f : X → (Ω ≃ₐ[M] Ω))
    (h : ∀ (x : X) (z : Ω), {y : X | f y z = f x z} ∈ nhds x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have key : Filter.Tendsto (fun y => (f x)⁻¹ * f y) (nhds x) (nhds 1) := by
    intro s hs
    obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff M Ω s).1 hs
    let b := Module.finBasis M E
    have : (⋂ i, {y : X | f y (b i : Ω) = f x (b i)}) ∈ nhds x := Filter.iInter_mem.2 fun i => h x _
    refine Filter.mem_map.2 (Filter.mem_of_superset this fun y hy => hEs ?_)
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
    have h1 : (((f x)⁻¹ * f y).toLinearMap.comp E.val.toLinearMap) = E.val.toLinearMap :=
      b.ext fun i => by
        have : f y (b i : Ω) = f x (b i) := Set.mem_iInter.1 hy i
        show (f x)⁻¹ (f y (b i : Ω)) = b i
        rw [this]
        simp
    exact LinearMap.congr_fun h1 ⟨z, hz⟩
  simpa [ContinuousAt] using (tendsto_const_nhds (x := f x)).mul key

theorem continuous_semilinear_conj_action [Algebra.IsAlgebraic M Ω] [TopologicalSpace G] [IsTopologicalGroup G] (s : G →* RingAut Ω)
    (c : G →* MulAut (Ω ≃ₐ[M] Ω)) (hc : ∀ (σ : G) (γ : Ω ≃ₐ[M] Ω) (z : Ω), c σ γ (s σ z) = s σ (γ z))
    (hs : ∀ z : Ω, {σ : G | s σ z = z} ∈ nhds (1 : G)) : Continuous fun q : G × (Ω ≃ₐ[M] Ω) => c q.1 q.2 := by
  refine continuous_algEquiv_of_eventually_eq _ fun q z => ?_
  obtain ⟨σ, γ⟩ := q
  obtain ⟨w, rfl⟩ := (s σ).surjective z
  have h1 : ContinuousAt (fun q : G × (Ω ≃ₐ[M] Ω) => σ⁻¹ * q.1) (σ, γ) :=
    (continuous_const.mul continuous_fst).continuousAt
  have h2 := h1 (show _ ∈ nhds (σ⁻¹ * σ) by rw [inv_mul_cancel]; exact Filter.inter_mem (hs w) (hs (γ w)))
  have h3 := continuous_snd.continuousAt (x := (σ, γ)) ((isOpen_setOf_algEquiv_apply_eq w (γ w)).mem_nhds rfl)
  refine Filter.mem_of_superset (Filter.inter_mem h2 h3) ?_
  rintro ⟨τ, δ⟩ ⟨⟨a1, a2⟩, a3⟩
  have e : ∀ y : Ω, s (σ⁻¹ * τ) y = y → s τ y = s σ y := fun y hy => by
    conv_rhs => rw [← hy, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  show c τ δ (s σ w) = c σ γ (s σ w)
  rw [hc, ← e w a1, hc, show δ w = γ w from a3, e _ a2]
end

theorem curve_group_action_holds : Rho_Cut p := by
  intro M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π S G1 s hG1 hπ hs hf
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsGalois M Ω := inferInstance
  obtain ⟨c, hc⟩ := exists_conjugation_action s hs.2.1
  have hcc := continuous_semilinear_conj_action s c hc fun z => by
    obtain ⟨U, hU, h⟩ := hs.2.2 z
    exact Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds U.one_mem) fun σ hσ => h σ hσ
  have hc1 : ∀ σ : G1, Continuous (c σ) := fun σ => hcc.comp (continuous_const.prodMk continuous_id)
  have hk : ∀ (σ : G1) (γ : Ω ≃ₐ[M] Ω), π γ = 1 → π (c σ γ) = 1 := by
    intro σ γ hγ
    refine (hπ.2.2 _).2 fun N hN hNo hi hU => ?_
    refine (hπ.2.2 _).1 hγ (N.comap (c σ).toMonoidHom) (hN.comap _) (hNo.preimage (hc1 σ))
      (by rwa [Subgroup.index_comap_of_surjective _ (c σ).surjective]) fun V O δ hV hδ => ?_
    obtain ⟨a, ha⟩ := as_restr s hs.2.1
    let W : Place (Qb p) M := ⟨V.1.comap (a σ⁻¹).toRingHom, fun r => by
      have : a σ⁻¹ (algebraMap (Qb p) M r) = algebraMap (Qb p) M (((σ⁻¹ : G1) : padicAbsGaloisGroup p) r) :=
        (algebraMap M Ω).injective (by rw [← ha, hs.1])
      show a σ⁻¹ _ ∈ V.1
      rw [this]
      exact V.2.1 _, fun h => V.2.2 (by
        refine eq_top_iff.2 fun z _ => ?_
        obtain ⟨z, rfl⟩ := (a σ⁻¹).surjective z
        have h' : z ∈ V.1.comap (a σ⁻¹).toRingHom := by rw [h]; exact ValuationSubring.mem_top z
        exact h')⟩
    have hi' : ∀ z : Ω, s σ⁻¹ (s σ z) = z := fun z => by
      rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    refine hU W (O.comap (s σ⁻¹).toRingHom) (c σ δ) (fun hW => hV ?_) ⟨?_, fun z => ?_⟩
    · have : V = W := Subtype.ext (ValuationSubring.ext _ _ fun z => by
        obtain ⟨z, rfl⟩ := (a σ⁻¹).surjective z
        exact hf W hW σ⁻¹ z _ (ha σ⁻¹ z))
      exact this ▸ hW
    · ext z
      show s σ⁻¹ (algebraMap M Ω z) ∈ O ↔ a σ⁻¹ z ∈ V.1
      rw [ha, ← hδ.1]
      rfl
    · obtain ⟨z, rfl⟩ := (s σ).surjective z
      show s σ⁻¹ (s σ z) ∈ O ↔ s σ⁻¹ (c σ δ (s σ z)) ∈ O
      rw [hc, hi', hi']
      exact hδ.2 z
  choose r hr1 hr using fun σ : G1 => as_lift π (π.comp (c σ).toMonoidHom) hπ.1 hπ.2.1 (hπ.1.comp (hc1 σ)) (hk σ)
  have hr' : ∀ (σ : G1) (γ : Ω ≃ₐ[M] Ω), r σ (π γ) = π (c σ γ) := hr
  have hm : ∀ (σ τ : G1) (y : F), r (σ * τ) y = r σ (r τ y) := fun σ τ y => by
    obtain ⟨γ, rfl⟩ := hπ.2.1 y
    rw [hr', hr', hr', map_mul]
    rfl
  have h1 : ∀ y : F, r 1 y = y := fun y => by
    obtain ⟨γ, rfl⟩ := hπ.2.1 y
    rw [hr', map_one]
    rfl
  let A : G1 → MulAut F := fun σ =>
    { toFun := r σ
      invFun := r σ⁻¹
      left_inv := fun z => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun z => by rw [← hm, mul_inv_cancel, h1]
      map_mul' := map_mul (r σ) }
  let ρ1 : G1 →* MulAut F := MonoidHom.mk' A fun σ τ => MulEquiv.ext (hm σ τ)
  let H0 : Subgroup (padicInertiaSubgroup p) := G1.comap (padicInertiaSubgroup p).subtype
  let j : H0 →* G1 := ((padicInertiaSubgroup p).subtype.comp H0.subtype).codRestrict G1 fun τ => τ.2
  refine ⟨H0, ρ1, ρ1.comp j, ⟨hG1, ?_, fun _ => Iff.rfl, fun τ σ h => ?_⟩, fun σ γ γ' h => ?_⟩
  · have : CompactSpace G1 := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hG1).isCompact
    have hq : Continuous (Prod.map (id : G1 → G1) π) := continuous_id.prodMap hπ.1
    rw [(hq.isClosedMap.isQuotientMap hq (Function.surjective_id.prodMap hπ.2.1)).continuous_iff]
    exact (hπ.1.comp hcc).congr fun q => (hr' q.1 q.2).symm
  · rw [show σ = j τ from Subtype.ext h]
    rfl
  · have : γ' = c σ γ := AlgEquiv.ext fun z => by
      obtain ⟨z, rfl⟩ := (s σ).surjective z
      rw [h, hc]
    rw [this]
    exact (hr' σ γ).symm

end
end AbsoluteGrothendieck.CurveSurfaceGroup
