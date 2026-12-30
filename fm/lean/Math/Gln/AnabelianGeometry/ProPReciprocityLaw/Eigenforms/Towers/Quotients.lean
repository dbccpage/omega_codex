import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Schemes
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Statement
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Towers
open CategoryTheory AlgebraicGeometry Function AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join Descent

variable {p : ℕ} {K : Type} [Field K] {X X' : Extension K} {C C' : Over (Spec (.of K))} {D : FieldCurve K}
  {θ : AlgebraicClosure K →ₐ[K] D.Ω}

variable (p X θ) in
structure IsProQuotient (f : Gal(D.Ω/D.F) →ₜ* X.E) : Prop where
  surjective : Surjective f
  proj_apply : ∀ s, X.proj (f s) = Join.restrict θ s
  eq_one_iff : ∀ s : D.geometric, f s = 1 ↔ ∀ N : OpenNormalSubgroup D.geometric,
    D.kernel.subgroupOf D.geometric ≤ N.toSubgroup → IsPGroup p (D.geometric ⧸ N.toSubgroup) → s ∈ N

namespace IsProQuotient
variable {f : Gal(D.Ω/D.F) →ₜ* X.E} (h : IsProQuotient p X θ f) {s : Gal(D.Ω/D.F)}
include h

theorem mem_geometric (hs : f s = 1) : s ∈ D.geometric := by
  rw [← restrict_eq_one_iff θ, ← h.proj_apply, hs, map_one]

theorem kernel_le_ker : D.kernel ≤ f.toMonoidHom.ker := fun s hs =>
  (h.eq_one_iff ⟨s, D.kernel_le_geometric hs⟩).2 fun _ le _ => le hs

theorem ker_le_ker {f' : Gal(D.Ω/D.F) →ₜ* X'.E} (h' : IsProQuotient p X' θ f') :
    f.toMonoidHom.ker ≤ f'.toMonoidHom.ker := fun s hs =>
  (h'.eq_one_iff ⟨s, h.mem_geometric hs⟩).2 ((h.eq_one_iff _).1 hs)

theorem apply_eq_one (hΔ : ∀ N : OpenNormalSubgroup X'.Δ, IsPGroup p (X'.Δ ⧸ N.toSubgroup))
    (u : Gal(D.Ω/D.F) →ₜ* X'.E) (hu : ∀ t, X'.proj (u t) = Join.restrict θ t)
    (unramified : D.kernel ≤ u.toMonoidHom.ker) (hs : f s = 1) : u s = 1 := by
  have : CompactSpace X'.Δ := Tower.Profinite.compactSpace_of_isClosed (isClosed_singleton.preimage X'.continuous)
  let d : D.geometric →ₜ* X'.Δ := Tower.Profinite.restrict u fun t ht => (hu t).trans ((restrict_eq_one_iff θ).2 ht)
  refine congrArg Subtype.val (Tower.Profinite.eq_one_of_forall_mem (x := d ⟨s, h.mem_geometric hs⟩) fun N => ?_)
  exact (h.eq_one_iff ⟨s, h.mem_geometric hs⟩).1 hs
    ⟨N.toOpenSubgroup.comap d.toMonoidHom d.continuous, N.isNormal'.comap d.toMonoidHom⟩
    (fun t ht => N.toSubgroup.ker_le_comap d.toMonoidHom (Subtype.ext (unramified ht)))
    (isPGroup_quotient_comap d.toMonoidHom (hΔ N))

end IsProQuotient

theorem isGroupOf_of_bijective (h : IsGroupOf p X C) (u : X.E →ₜ* X'.E) (hu : Bijective u)
    (proj : ∀ x, X'.proj (u x) = X.proj x) : IsGroupOf p X' C := by
  obtain ⟨h₁, h₂, h₃, ξ, f, Γ, above, hΓ, image, ker⟩ := h
  refine ⟨h₁, h₂, h₃, ξ, u.comp f, Γ, fun γ σ hσ y => (AlgEquiv.congr_fun (proj _) y).trans (above γ σ hσ y), hΓ,
    (Set.image_comp u f _).trans ?_, fun γ => (map_eq_one_iff u hu.1).trans (ker γ)⟩
  rw [image, ← hu.2.image_preimage X'.Δ]
  exact congrArg _ (Set.ext fun x => (proj x).symm.congr_left)

variable [CharZero K]

theorem exists_isProQuotient_of_proModel (M : ProModel p X K) (θ : AlgebraicClosure K →ₐ[K] M.C.Ω) :
    ∃ f, IsProQuotient p X θ f := by
  obtain ⟨e, he⟩ := M.exists_conj θ.toRingHom θ.commutes
  let f : Gal(M.C.Ω/M.C.F) →ₜ* X.E := ⟨(M.conj e).f, (M.conj e).continuous⟩
  have proj (s) : X.proj (f s) = Join.restrict θ s := .symm <| (restrict_eq_iff θ).2 fun y =>
    ((he _).symm.trans (((M.conj e).proj_apply s y).trans (congrArg s (he y)))).symm
  refine ⟨f, fun x => ?_, proj, (M.conj e).eq_one_iff⟩
  obtain ⟨s, hs⟩ := restrict_surjective θ (X.proj x)
  obtain ⟨t, -, ht⟩ : ∃ t ∈ M.C.geometric, f t = (f s)⁻¹ * x :=
    (M.conj e).map.ge (show (f s)⁻¹ * x ∈ X.Δ by simp [proj, hs])
  exact ⟨s * t, by rw [map_mul, ht, mul_inv_cancel_left]⟩

variable (θ) in
theorem exists_isProQuotient (h : IsGroupOf p X C) (hD : D.cusps = ∅) (G : GenericPoint C D) :
    ∃ f, IsProQuotient p X θ f := by
  obtain ⟨h₁, h₂, h₃, ξ, f, Γ, above, hΓ, image, ker⟩ := h
  obtain ⟨P⟩ := (comparisonExists K C D G ⟨h₁, inferInstance, inferInstance, h₃⟩).2 ξ
  obtain rfl : Γ = D.geometric.map P.φ := SetLike.coe_injective ((Set.ext hΓ).trans (setOf_above_one P))
  exact exists_isProQuotient_of_proModel
    { C := D
      cusps := hD
      θ := P.ι.toRingHom
      θ_algebraMap := P.ι.commutes
      f := f.toMonoidHom.comp P.φ
      continuous := f.continuous.comp P.continuous
      proj_apply s y := (congrArg P.ι (above _ _ ((above_iff_restrict P).2 rfl) y)).trans (restrict_apply P.ι s _)
      map := SetLike.coe_injective ((Set.image_comp f P.φ _).trans image)
      eq_one_iff := (forall_eq_one_iff P f.toMonoidHom).1 ker } θ

theorem exists_bijective_of_iso (h : IsGroupOf p X C) (h' : IsGroupOf p X' C') (e : C ≅ C') :
    ∃ u : X.E →ₜ* X'.E, Bijective u ∧ ∀ x, X'.proj (u x) = X.proj x := by
  have proper := h.2.1
  obtain ⟨D, hD, ⟨G⟩⟩ : ∃ D : FieldCurve K, D.cusps = ∅ ∧ Nonempty (GenericPoint C D) := by
    obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C ⟨h.1, inferInstance, inferInstance, h.2.2.1⟩
    exact ⟨{ D with cusps := ∅, finite := Set.finite_empty }, rfl,
      nonempty_genericPoint proper rfl G.η G.comp_hom G.isPreimmersion G.isDominant⟩
  obtain ⟨G'⟩ : Nonempty (GenericPoint C' D) := by
    have := G.isPreimmersion
    have := G.isDominant
    have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
    exact nonempty_genericPoint h'.2.1 hD (G.η ≫ e.hom.left) (by rw [Category.assoc, Over.w, G.comp_hom])
      inferInstance inferInstance
  have θ : AlgebraicClosure K →ₐ[K] D.Ω := IsAlgClosed.lift
  obtain ⟨f, hf⟩ := exists_isProQuotient θ h hD G
  obtain ⟨f', hf'⟩ := exists_isProQuotient θ h' hD G'
  obtain ⟨u, hu⟩ : ∃ u : X.E →ₜ* X'.E, ∀ s, u (f s) = f' s :=
    ⟨_, Tower.Profinite.descend_apply f hf.surjective f' (hf.ker_le_ker hf')⟩
  exact ⟨u, ⟨(injective_iff_map_eq_one u).2 <| hf.surjective.forall.2 fun s hs =>
    hf'.ker_le_ker hf ((hu s).symm.trans hs), hf'.surjective.forall.2 fun s => ⟨_, hu s⟩⟩,
    hf.surjective.forall.2 fun s => by rw [hu, hf.proj_apply, hf'.proj_apply]⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Towers
