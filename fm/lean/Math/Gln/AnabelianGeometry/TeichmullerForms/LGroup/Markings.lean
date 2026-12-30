import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings.Semilinear
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.SurfaceType

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
open Function Polynomial

open AnabelianReciprocityLaw.Layers.Places

variable {k Ω k' Ω' : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Field k'] [Field Ω'] [Algebra k'[X] Ω']

def withInfinity {r : ℕ} (S : Fin r → k) : Fin (r + 1) → Option k := Fin.cons none (some ∘ S)

variable [Algebra (RatFunc k) Ω] [Algebra (RatFunc k') Ω'] {s : ℕ}

structure IsMarking (p : Fin s → Option k) (μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 s) : Prop where
  surjective : Surjective μ
  ker : μ.ker = inertiaOff Ω (Set.range p)
  cusp : ∀ i V, LiesOver V (p i) → ∃ d : ProSurface 0 s, μ '' inertiaAt k V = inn d '' inertia 0 i

variable {σ : k →+* k'} {J : Ω →+* Ω'} {p : Fin s → Option k}

private theorem coe_inertia (i : Fin s) :
    (inertia 0 i : Set (ProSurface 0 s)) = Set.range (power (η (SurfaceGroup.c i))) :=
  Set.ext fun _ => mem_inertia

theorem IsMarking.aut_comp {μ} (hμ : IsMarking (Ω := Ω) p μ) {α : Aut (ProSurface 0 s)}
    (π : Equiv.Perm (Fin s)) (hα : ∀ i, MapsCusp α (π i) i) : IsMarking (p ∘ π) (α.hom.comp μ) where
  surjective := (EquivLike.surjective α).comp hμ.surjective
  ker := by
    rw [π.surjective.range_comp, ← hμ.ker]
    exact Subgroup.ext fun γ => map_eq_one_iff α (EquivLike.injective α)
  cusp i V hV := by
    obtain ⟨d, hd⟩ := hμ.cusp _ V hV
    obtain ⟨d', hd'⟩ := (hα i).mul (mapsCusp_innerAut d _)
    exact ⟨d', (Set.image_comp α μ _).trans (by rw [hd, ← hd', Set.image_image]; rfl)⟩

variable [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  [IsScalarTower k'[X] (RatFunc k') Ω'] [IsAlgClosure (RatFunc k') Ω']

theorem IsMarking.eq_one_of_fixes [IsAlgClosed k] {μ} (hμ : IsMarking (Ω := Ω) p μ) {L : Type} [Field L]
    (q : integralClosure k[X] Ω →+* L) (hq : ∀ z, some z ∈ Set.range p → q (algebraMap k[X] _ (X - C z)) ≠ 0)
    (γ : Ω ≃ₐ[RatFunc k] Ω) (hγ : ∀ f, q (γ • f) = q f) : μ γ = 1 := by
  by_cases! h : ∀ z, q (algebraMap k[X] _ (X - C z)) ≠ 0
  · rw [eq_one_of_fixes_generic q h hγ, map_one]
  obtain ⟨z, hz⟩ := h
  obtain ⟨V, hV, hI⟩ := exists_place_of_vanishes z q hz
  exact hμ.ker.ge (inertiaAt_subset_inertiaOff (hq z · hz) hV (hI.ge hγ))

variable [CharZero k] [CharZero k']

theorem IsMarking.fill (hp : Injective p) {μ} (hμ : IsMarking (Ω := Ω) p μ) {r : ℕ} (h : r ≤ s) :
    IsMarking (p ∘ Fin.castLE h) ((hat (SurfaceGroup.fill h)).comp μ) where
  surjective := (hat_surjective (SurfaceGroup.fill_surjective h)).comp hμ.surjective
  cusp i V hV := by
    obtain ⟨d, hd⟩ := hμ.cusp _ V hV
    refine ⟨hat (SurfaceGroup.fill h) d, (Set.image_comp (hat _) μ _).trans ?_⟩
    simp [hd, coe_inertia, ← Set.range_comp, comp_def]
  ker := by
    let H := inertiaOff Ω (Set.range (p ∘ Fin.castLE h))
    have closed : IsClosed (H : Set (Ω ≃ₐ[RatFunc k] Ω)) := Subgroup.isClosed_topologicalClosure _
    have off (i : Fin s) : p i ∉ Set.range (p ∘ Fin.castLE h) ↔ r ≤ i.1 := by
      rw [Set.range_comp, hp.mem_set_image, Fin.range_castLE]; exact Nat.not_lt
    refine le_antisymm (fun γ hγ => ?_) (inertiaOff_le (isClosed_singleton.preimage
      ((hat (SurfaceGroup.fill h)).comp μ).continuous) fun z hz V hV γ hγ => ?_)
    · have normal : (H.map μ.toMonoidHom).Normal := .map inferInstance _ hμ.surjective
      have : μ.ker ≤ H := hμ.ker.trans_le <| inertiaOff_le closed fun z hz V =>
        inertiaAt_subset_inertiaOff fun h' => hz (Set.range_comp_subset_range _ _ h')
      refine (Subgroup.comap_map_eq_self this).le (Subgroup.topologicalClosure_minimal (t := H.map _) _ ?_
        (closed.isCompact.image μ.continuous).isClosed
        ((hat_eq_one_iff (SurfaceGroup.fill_surjective h)).1 hγ))
      rw [Subgroup.map_le_iff_le_comap, ker_fill]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨V, hV⟩ := exists_liesOver (Ω := Ω) (p i)
      obtain ⟨d, hd⟩ := hμ.cusp i V hV
      obtain ⟨δ, hδ, e⟩ := hd.ge ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩
      simpa [mul_assoc] using normal.conj_mem _ ⟨δ, inertiaAt_subset_inertiaOff ((off i).2 hi) hV hδ, e⟩ d⁻¹
    · change hat _ (μ γ) = 1
      by_cases hp : z ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hp
        obtain ⟨d, hd⟩ := hμ.cusp i V hV
        obtain ⟨x, hx, e⟩ := hd.le ⟨γ, hγ, rfl⟩
        obtain ⟨m, rfl⟩ := mem_inertia.1 hx
        have : ∀ m, power (1 : ProSurface 0 r) m = 1 := Completion.ext (by simp)
        simp [← e, ((off i).1 hz).not_gt, this]
      · rw [show μ γ = 1 from hμ.ker.ge (inertiaAt_subset_inertiaOff hp hV hγ), map_one]

variable [IsAlgClosed k]

theorem IsMarking.exists_comparison {p' : Fin s → Option k'} {μ μ'} (hμ : IsMarking p μ) (hμ' : IsMarking p' μ')
    (h : Semilinear σ J) (hp : ∀ i, (p i).map σ ∈ Set.range p') :
    ∃ α : Aut (ProSurface 0 s), ∀ γ, α (μ' γ) = μ (h.restrict γ) := by
  obtain ⟨f, hf⟩ : ∃ f : ProSurface 0 s →* ProSurface 0 s, ∀ γ, f (μ' γ) = μ (h.restrict γ) :=
    ⟨μ'.toMonoidHom.liftOfSurjective hμ'.surjective ⟨(μ.comp h.restrict).toMonoidHom, fun γ hγ =>
      hμ.ker.ge (h.restrict_mem_inertiaOff (Set.forall_mem_range.2 hp) (hμ'.ker.le hγ))⟩,
      MonoidHom.liftOfRightInverse_comp_apply μ'.toMonoidHom _ _ _⟩
  have comp : f ∘ μ' = μ ∘ h.restrict := funext hf
  have hc : Continuous f := (Topology.IsQuotientMap.of_surjective_continuous hμ'.surjective
    (map_continuous μ')).continuous_iff.2 (by rw [comp]; fun_prop)
  have hs : Surjective f := .of_comp (g := μ') (comp ▸ hμ.surjective.comp h.restrict_surjective)
  exact ⟨.ofBijective ⟨f, hc⟩ ⟨Completion.injective_of_surjective _ hs, hs⟩, hf⟩

theorem IsMarking.exists_aut {μ} (hμ : IsMarking p μ) {τ : k ≃+* k} {e : Ω ≃+* Ω}
    (he : Semilinear (τ : k →+* k) (e : Ω →+* Ω)) (π : Equiv.Perm (Fin s)) (hπ : ∀ i, (p i).map τ = p (π i)) :
    ∃ α : Aut (ProSurface 0 s), (∀ i, MapsCusp α i (π i)) ∧
      ∀ γ γ' : Ω ≃ₐ[RatFunc k] Ω, (∀ x, e (γ x) = γ' (e x)) → α (μ γ) = μ γ' := by
  obtain ⟨α, hα⟩ := hμ.exists_comparison hμ he fun i => ⟨_, (hπ i).symm⟩
  have restrict : ∀ γ x, e (he.restrict γ x) = γ (e x) := he.apply_restrict
  refine ⟨α⁻¹, fun i => .inv ?_, fun γ γ' h => ?_⟩
  · obtain ⟨V, hV⟩ := exists_liesOver (Ω := Ω) ((p i).map τ)
    obtain ⟨d, hd⟩ := hμ.cusp (π i) V (hπ i ▸ hV)
    obtain ⟨d', hd'⟩ := hμ.cusp i _ (he.liesOver_comap hV)
    have : inertiaAt k V = he.restrict ⁻¹' inertiaAt k (V.comap (e : Ω →+* Ω)) := Set.ext fun γ =>
      e.surjective.forall.trans (by simp [inertiaAt, valuation_comap_lt_one_iff, restrict])
    have : MapsCusp (α * inn d) (π i) i := ⟨d', (Set.image_comp α (inn d) _).trans <| by
      rw [← hd, ← hd', Set.image_image, funext hα, ← Set.image_image μ, this,
        he.restrict_surjective.image_preimage]⟩
    simpa using this.mul (mapsCusp_innerAut d⁻¹ _)
  · obtain rfl : γ = he.restrict γ' := AlgEquiv.ext fun x => e.injective (by rw [h, restrict])
    simp [← hα]

theorem IsMarking.exists_keepsCusps (hs : 3 ≤ s) {μ μ'} (hμ : IsMarking p μ)
    (hμ' : IsMarking (Option.map σ ∘ p) μ') (h : Semilinear σ J) :
    ∃ α : Aut (ProSurface 0 s), KeepsCusps α ∧ ∀ γ, α (μ' γ) = μ (h.restrict γ) := by
  obtain ⟨α, hα⟩ := hμ.exists_comparison hμ' h fun i => ⟨i, rfl⟩
  refine ⟨α, keepsCusps_iff.2 fun i => ?_, hα⟩
  obtain ⟨V, hV⟩ := exists_liesOver (Ω := Ω') ((p i).map σ)
  obtain ⟨d, hd⟩ := hμ'.cusp i V hV
  obtain ⟨d', hd'⟩ := hμ.cusp i _ (h.liesOver_comap hV)
  obtain ⟨γ, hγ, e⟩ := hd.ge ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩
  obtain ⟨x, hx, e'⟩ := hd'.le ⟨_, h.restrict_mem_inertiaAt hγ, rfl⟩
  obtain ⟨m, rfl⟩ := mem_inertia.1 hx
  have : MapsCusp (α * inn d) i i :=
    (mapsCusp_iff (by omega)).2 ⟨d', m, by rw [Aut.mul_apply, ← e, hα, ← e', innerAut_apply]⟩
  simpa using this.mul (mapsCusp_innerAut d⁻¹ _)

variable [RiemannLine]

variable (Ω) in
theorem exists_isMarking (hp : Injective p) : ∃ μ, IsMarking (Ω := Ω) p μ := by
  let H := inertiaOff Ω (Set.range p)
  have := totallyDisconnected_quotient H (Subgroup.isClosed_topologicalClosure _)
  let q : _ →ₜ* _ ⧸ H := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  obtain ⟨w, hw, hI⟩ := RiemannLine.presentation k Ω _ s p q hp (QuotientGroup.mk'_surjective H)
    (QuotientGroup.ker_mk' H)
  obtain ⟨e, -, -, he⟩ := exists_equiv_of_presentation hw
  let f : _ →ₜ* ProSurface 0 s := ⟨e.symm.toMonoidHom, e.symm.continuous⟩
  refine ⟨f.comp q, e.symm.surjective.comp (QuotientGroup.mk'_surjective H), Subgroup.ext fun γ =>
    e.symm.map_eq_one_iff.trans (QuotientGroup.eq_one_iff γ), fun i V hV => ?_⟩
  obtain ⟨d, hd⟩ := hI i V hV
  have hd : q '' inertiaAt k V = Set.range (power (d * w i * d⁻¹)) :=
    hd.trans (Set.ext fun _ => mem_closure_zpowers)
  have hf : f (w i) = η (SurfaceGroup.c i) := he i ▸ e.symm_apply_apply _
  refine ⟨f d, (Set.image_comp f q _).trans ?_⟩
  simp only [hd, coe_inertia, ← Set.range_comp, comp_def, map_power]
  simp [hf]

theorem IsMarking.comp_restrict [IsAlgClosed k'] (hs : 3 ≤ s) (hp : Injective p) {μ} (hμ : IsMarking p μ)
    (h : Semilinear σ J) : IsMarking (Option.map σ ∘ p) (μ.comp h.restrict) := by
  obtain ⟨μ', hμ'⟩ := exists_isMarking Ω' ((Option.map_injective σ.injective).comp hp)
  obtain ⟨α, hα, e⟩ := hμ.exists_keepsCusps hs hμ' h
  exact DFunLike.ext (α.hom.comp μ') (μ.comp h.restrict) e ▸ hμ'.aut_comp 1 hα

theorem IsMarking.descend (hs : 3 ≤ s) (hp : Injective p) {μ'} (hμ : IsMarking (Option.map σ ∘ p) μ')
    (h : Semilinear σ J) : ∃ μ, IsMarking p μ ∧ μ.comp h.restrict = μ' := by
  obtain ⟨ν, hν⟩ := exists_isMarking Ω hp
  obtain ⟨α, hα, e⟩ := hν.exists_keepsCusps hs hμ h
  exact ⟨_, hν.aut_comp 1 fun i => MapsCusp.inv (hα i), DFunLike.ext _ _ fun γ => by simp [← e]⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
