import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Specialization
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.TransportOfStructure
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.MarkedCurves
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SliceExistence
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Points
open Transfer Rigidity Function

variable {g n : ℕ} {G G' : Type} [Group G] [Group G']

theorem exists_ringHom_of_range {A B C : Type} [CommRing A] [Field B] [Field C] (f : A →+* C) (ι : B →+* C)
    (h : ∀ a, ∃ b, ι b = f a) : ∃ r : A →+* B, ∀ a, ι (r a) = f a :=
  ⟨ι.rangeRestrictFieldEquiv.symm.toRingHom.comp (f.codRestrict ι.fieldRange h),
    fun _ => congrArg Subtype.val (ι.rangeRestrictFieldEquiv.apply_symm_apply _)⟩

section valuation
variable {E E₀ Γ : Type} [Field E] [Field E₀] {V : ValuationSubring E} {ρ : V →+* E₀} (hρ : Surjective ρ)
include hρ

theorem reduce_eq_zero_iff {f : V} : ρ f = 0 ↔ f.1 = 0 ∨ f.1⁻¹ ∉ V := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal ρ hρ, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or]

variable [Group Γ] [MulSemiringAction Γ E] [MulSemiringAction Γ E₀]
  (hΓ : ∀ (γ : Γ) (f : V), ∃ h : γ • f.1 ∈ V, ρ ⟨_, h⟩ = γ • ρ f) (hE : ∀ f : E, (MulAction.orbit Γ f).Finite)
include hΓ hE

theorem exists_fixed_lift [CharZero E₀] (H : Subgroup Γ) {y : E₀} (hy : ∀ γ ∈ H, γ • y = y) :
    ∃ f : V, ρ f = y ∧ ∀ γ ∈ H, γ • f.1 = f := by
  obtain ⟨f, rfl⟩ := hρ y
  have := ((hE f).subset (MulAction.orbit_subgroup_subset H f.1)).fintype
  have := (MulAction.nonempty_orbit (M := H) f.1).to_subtype
  have h : ∀ x : MulAction.orbit H f.1, ∃ h, ρ ⟨x.1, h⟩ = ρ f := by
    rintro ⟨_, γ, rfl⟩
    exact (hΓ γ f).imp fun _ h => h.trans (hy γ γ.2)
  choose h₁ h₂ using h
  have hn : ρ (Fintype.card (MulAction.orbit H f.1)) ≠ 0 := by
    rw [map_natCast]; exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨h₀, hi⟩ := not_or.1 ((reduce_eq_zero_iff hρ).not.1 hn)
  have hu : (⟨_, not_not.1 hi⟩ : V) * Fintype.card (MulAction.orbit H f.1) = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  refine ⟨⟨_, not_not.1 hi⟩ * ∑ x, ⟨_, h₁ x⟩, ?_, fun γ hγ => ?_⟩
  · rw [map_mul, map_sum, Fintype.sum_congr _ _ h₂, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
      ← map_natCast ρ, ← map_mul, hu, map_one, one_mul]
  · push_cast
    rw [smul_mul', smul_inv'', Finset.smul_sum]
    exact congrArg₂ (·⁻¹ * ·) (map_natCast (MulSemiringAction.toRingHom Γ E γ) _)
      (Fintype.sum_equiv (MulAction.toPerm (⟨γ, hγ⟩ : H)) _ _ fun _ => rfl)

theorem exists_reduction_of_fixed {T : Trait Qbar} [Algebra T.K E] [Algebra Qbar E₀]
    (hc : ∀ a : T.O, ∃ h, ρ ⟨algebraMap T.K E (algebraMap T.O T.K a), h⟩ = algebraMap Qbar _ (T.special a))
    {C : GaloisCurve T.K g G} {C₀ : GaloisCurve Qbar g G} {π : Γ →* G} (hπ : Surjective π)
    (ι : C.F →ₐ[T.K] E) (h₁ : ∀ γ f, ι (π γ • f) = γ • ι f) (h₂ : ∀ y, (∀ γ ∈ π.ker, γ • y = y) → ∃ f, ι f = y)
    (ι₀ : C₀.F →ₐ[Qbar] E₀) (h₃ : ∀ γ f, ι₀ (π γ • f) = γ • ι₀ f)
    (h₄ : ∀ y, (∀ γ ∈ π.ker, γ • y = y) → ∃ f, ι₀ f = y) :
    ∃ r : C.Reduction T C₀, (∀ f, f ∈ r.ring ↔ ι f ∈ V) ∧ ∀ f : r.ring, ∃ h, ρ ⟨ι f, h⟩ = ι₀ (r.reduce f) := by
  have := Algebra.charZero_of_charZero Qbar E₀
  have hi : Injective ι₀ := RingHom.injective _
  obtain ⟨U, hU⟩ : ∃ U : ValuationSubring C.F, ∀ f, f ∈ U ↔ ι f ∈ V := ⟨V.comap ι.toRingHom, fun _ => .rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : U →+* V, ∀ f, (φ f).1 = ι f :=
    ⟨ι.toRingHom.restrict U V fun f => (hU f).1, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : U →+* C₀.F, ∀ f, ι₀ (r f) = ρ (φ f) :=
    exists_ringHom_of_range (ρ.comp φ) ι₀.toRingHom fun f => h₄ (ρ (φ f)) fun γ hγ =>
      (hΓ γ _).2.symm.trans <| congrArg ρ <| Subtype.ext <| show γ • (φ f).1 = _ by rw [hφ, ← h₁, hγ, one_smul]
  have H (f : V) {x y} (hx : ι x = f) (hy : ρ f = ι₀ y) : ∃ h, r ⟨x, h⟩ = y :=
    ⟨(hU x).2 (hx ▸ f.2), hi <| (hr _).trans <| (congrArg ρ (Subtype.ext ((hφ _).trans hx))).trans hy⟩
  refine ⟨⟨U, r, fun y => ?_, fun a => H ⟨_, (hc a).1⟩ (ι.commutes _) ((hc a).2.trans (ι₀.commutes _).symm),
    hπ.forall.2 fun γ f => H ⟨_, (hΓ γ (φ f)).1⟩ (by simp only [h₁, hφ]) ((hΓ γ _).2.trans (by rw [h₃, hr]))⟩,
    hU, fun f => ⟨(hU f).1 f.2, (congrArg ρ (Subtype.ext (hφ f).symm)).trans (hr f).symm⟩⟩
  obtain ⟨f, hf, hf'⟩ := exists_fixed_lift hρ hΓ hE π.ker (y := ι₀ y) fun γ hγ => by rw [← h₃, hγ, one_smul]
  obtain ⟨x, hx⟩ := h₂ f hf'
  exact ⟨_, (H f hx hf).2⟩

end valuation

variable [Fintype G] [Fintype G']

section quotient
variable {T : Trait Qbar} {C : GaloisCurve T.K g G} {C' : GaloisCurve T.K g G'} {π : G' →* G}
  {ι : C.F →ₐ[T.K] C'.F} (h : C.IsQuotient π C' ι)
include h

theorem exists_reduction_quotient {C₀'} (r' : C'.Reduction T C₀') :
    ∃ (C₀ : _) (r : C.Reduction T C₀), ∀ f, f ∈ r.ring ↔ ι f ∈ r'.ring := by
  obtain ⟨C₀, ι₀, h₀⟩ := C₀'.exists_isQuotient h.surjective
  exact ⟨C₀, (exists_reduction_of_fixed r'.surjective r'.reduce_smul (fun _ => Set.finite_range _) r'.reduce_const
    h.surjective ι h.map_smul h.exists_eq ι₀ h₀.map_smul h₀.exists_eq).imp fun _ h => h.1⟩

theorem exists_reduction_cover (hg : 2 ≤ g) {C₀} (r : C.Reduction T C₀) : ∃ C₀', Nonempty (C'.Reduction T C₀') := by
  let _ := Algebra.compHom T.O (Rat.castHom Qbar)
  obtain ⟨n, W, Δ, hW, hΔ, ⟨j⟩⟩ := C.exists_stable_model hg
  obtain ⟨W', j', hW', -⟩ := h.exists_stable_model hW hΔ j
  have hs : W'.IsSmooth g := ⟨Δ, hW', (r.isSmooth hg hW j).1⟩
  obtain ⟨C₀', ⟨j₀⟩⟩ := (hs.map (T.special : T.O →+* Qbar)).exists_galoisCurve
  exact ⟨C₀', (GaloisCurve.exists_reduction hs j' j₀).nonempty⟩

end quotient

variable {A K : Type} [CommRing A] [Algebra Qbar A] [Field K] [IsAlgClosed K] [CharZero K] [Algebra Qbar K]
  {w : Point K} {C : GaloisCurve K g G} {C₀ : GaloisCurve Qbar g G}

open Polynomial in
theorem isSmooth_of_isLocalHom {W : Cover G n A} (t : A →+* Qbar) [IsLocalHom t] (h : (W.map t).IsSmooth g) :
    W.IsSmooth g := by
  let _ := Algebra.compHom A (Rat.castHom Qbar)
  obtain ⟨Δ₀, h₀, hs⟩ := h
  obtain ⟨Δ, hΔ⟩ := Cover.exists_isStable_of_isLocalHom t h₀
  obtain rfl := (hΔ.map t).toIsAdmissible.unique h₀.toIsAdmissible
  refine ⟨Δ, hΔ, (isUnit_resultant_iff_isCoprime hΔ.monic).1 (.of_map t _ ?_)⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := t) (p := Δ.derivative))
  rw [← resultant_map_map, hd, resultant_add_right_deg _ _ _ _ _ le_rfl, ← hΔ.monic.natDegree_map t,
    h₀.monic.coeff_natDegree, one_pow, one_mul, ← derivative_map]
  exact (isUnit_resultant_iff_isCoprime h₀.monic).2 hs

theorem nonempty_reduction {W : Cover G n A} {η : A →ₐ[Qbar] K} {t : A →ₐ[Qbar] Qbar}
    (hw : ∀ a, η a ∈ w.ring ∧ w (η a) = t a) (h : (W.map (t : A →+* Qbar)).IsSmooth g)
    (j : C.Presentation (W.map (η : A →+* K))) (j₀ : C₀.Presentation (W.map (t : A →+* Qbar))) :
    Nonempty (C.Reduction w.trait C₀) := by
  obtain ⟨ψ, rfl, rfl⟩ := (w.exists_lift_trait_iff η t).2 hw
  rw [AlgHom.comp_toRingHom, ← Cover.map_map] at h j j₀
  exact (GaloisCurve.exists_reduction (T := w.trait) (isSmooth_of_isLocalHom _ h) j j₀).nonempty

variable {S : Slice Qbar g G} {η : S.A →ₐ[Qbar] K} {t : S.A →ₐ[Qbar] Qbar}

variable (S) in
theorem exists_isStable : ∃ Δ, S.cover.IsStable g Δ :=
  let _ := Algebra.compHom S.chart.A (Rat.castHom Qbar)
  ⟨_, S.chart.isStable.map _⟩

omit [IsAlgClosed K] [CharZero K] in
theorem isSmooth_fibre (h : η S.boundary ≠ 0) : (S.fibre η).IsSmooth g := (S.isSmooth_fibre η).2 h.isUnit

theorem exists_presentation_special (hg : 2 ≤ g) (hw : ∀ a, η a ∈ w.ring ∧ w (η a) = t a)
    (j : C.Presentation (S.fibre η)) (r : C.Reduction w.trait C₀) :
    t S.boundary ≠ 0 ∧ ∃ j₀ : C₀.Presentation (S.fibre t), ∀ s ∈ S.cover.fractions, ∃ f : r.ring,
      j.expand f = Series.map (η : S.A →+* K) s ∧ j₀.expand (r.reduce f) = Series.map (t : S.A →+* Qbar) s := by
  let _ := Algebra.compHom S.A (Rat.castHom Qbar)
  obtain ⟨ψ, rfl, rfl⟩ := (w.exists_lift_trait_iff η t).2 hw
  obtain ⟨Δ, hΔ⟩ := exists_isStable S
  have hW := hΔ.map (ψ : S.A →+* w.rationalPlace.integers)
  obtain ⟨hs, j₀, h⟩ := r.isSmooth hg hW ⟨j.expand, j.expand_smul, by rw [Cover.map_map]; exact j.range_eq⟩
  exact ⟨(((S.isSmooth_fibre ψ).1 ⟨_, hW, hs⟩).map w.rationalPlace.special).ne_zero,
    ⟨j₀.expand, j₀.expand_smul, j₀.range_eq.trans (congrArg _ (Cover.map_map _ _ _))⟩,
    fun s hs => h _ (S.cover.mapsTo_fractions _ hs)⟩

theorem exists_presentation_generic (hg : 2 ≤ g) (r : C.Reduction w.trait C₀) (ht : t S.boundary ≠ 0)
    (j₀ : C₀.Presentation (S.fibre t)) : ∃ η : S.A →ₐ[Qbar] K, (∀ a, η a ∈ w.ring ∧ w (η a) = t a) ∧
      η S.boundary ≠ 0 ∧ Nonempty (C.Presentation (S.fibre η)) := by
  obtain ⟨ψ, hψ, h⟩ := S.exists_trait_point hg r ht j₀
  rw [Cover.map_map] at h
  have hw := (w.exists_lift_trait_iff _ t).1 ⟨ψ, rfl, hψ⟩
  exact ⟨_, hw, w.ne_zero_of_value_ne_zero ((hw _).2.trans_ne ht), h⟩

omit [Algebra Qbar A] in
theorem quadratic_le_fractions (W : Cover G n A) : W.quadratic ≤ W.fractions.toSubmodule := fun _ h =>
  (sq W.dualizing).trans_le (Submodule.mul_le.2 fun _ ha _ hb =>
    W.fractions.mul_mem (W.dualizing_le_fractions ha) (W.dualizing_le_fractions hb)) h.1.1

omit [Algebra Qbar A] [Fintype G] in
theorem coord_mem_fractions (W : Cover G n A) : Series.coord ∈ W.fractions :=
  ⟨1, Polynomial.monic_one, by simpa using W.coord_mem⟩

theorem exists_hasFrame (hg : 2 ≤ g) (ht : t S.boundary ≠ 0) (j : C₀.Presentation (S.fibre t)) {C : Curve g}
    (φ : C.F →ₐ[Qbar] C₀.F) (hφ : ∀ y, (∃ f, φ f = y) ↔ ∀ γ : G, γ • y = y) :
    ∃ q : C.Frame, S.HasFrame t q ∧ j.expand (φ q.x) = Series.coord ∧
      ∀ i, j.expand (φ (q.u i)) = Series.map (t : S.A →+* Qbar) (S.frame i) := by
  let _ := Algebra.compHom S.A (Rat.castHom Qbar)
  obtain ⟨Δ, hΔ⟩ := exists_isStable S
  have := (Series.sheet (G := G) (A := Qbar) (1, ⟨0, hΔ.pos⟩)).domain_nontrivial
  have hj : Injective j.expand := RingHom.injective _
  let J := j.expand.comp φ
  have hJ : J.range.toSubmodule = (S.fibre t).fractions.toSubmodule ⊓ Series.invariants G S.n Qbar := by
    rw [← j.range_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact ⟨⟨φ f, rfl⟩, fun γ => (j.expand_smul γ _).symm.trans (congrArg _ ((hφ _).1 ⟨f, rfl⟩ γ))⟩
    · rintro _ ⟨⟨y, rfl⟩, h⟩
      exact ((hφ y).2 fun γ => hj ((j.expand_smul γ y).trans (h γ))).imp fun _ => congrArg j.expand
  have hq : (S.fibre t).quadratic = .span Qbar (Set.range fun i => Series.map (t : S.A →+* Qbar) (S.frame i)) := by
    rw [(hΔ.quadratic_map _).2.2.eq_span, ← S.span_frame, Set.range_comp' _ S.frame]
    exact le_antisymm (Submodule.span_le.2 (Submodule.image_span_subset_span (Series.mapₛₗ _) _))
      (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  obtain ⟨x, (hx : J x = _)⟩ := hJ.ge ⟨coord_mem_fractions _, Series.smul_coord⟩
  choose u hu using fun i => show ∃ u, J u = Series.map (t : S.A →+* Qbar) (S.frame i) from
    have h := hq.ge (Submodule.subset_span ⟨i, rfl⟩)
    hJ.ge ⟨quadratic_le_fractions _ h, h.2⟩
  have hx' : Transcendental Qbar x := transcendental_iff_notMem_range.2 <| by
    rintro ⟨c, rfl⟩
    simpa [Series.coeff_apply] using congrArg (Series.coeff (1, ⟨0, hΔ.pos⟩) (-1)) hx
  have hle : Rigidity.sections (2 • canonicalDivisor Qbar x) ≤ .span Qbar (Set.range u) := fun f hf => by
    refine (Submodule.apply_mem_span_image_iff_mem_span (f := J.toLinearMap) J.toRingHom.injective).1 ?_
    rw [← Set.range_comp', show (fun i => J.toLinearMap (u i)) = _ from funext hu, ← hq]
    refine ⟨((isSmooth_fibre ht).differentials_eq j hx one_le_two).ge ⟨φ f, ?_, rfl⟩, (hJ.le ⟨f, rfl⟩).2⟩
    refine Rigidity.mem_sections.2 ((Rigidity.mem_sections.1 hf).imp (map_eq_zero φ).2 fun h v => ?_)
    have h₁ := h (v.comap φ)
    have h₂ := canonicalDivisor_map φ hx' v
    have h₃ := v.ramificationIndex_pos φ
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Rigidity.Place.ord_map, Nat.cast_ofNat] at h₁ ⊢
    change 0 ≤ _ + 2 * canonicalDivisor Qbar (φ x) v
    nlinarith
  have := FiniteDimensional.span_of_finite Qbar (Set.finite_range u)
  have hd := (Fintype.card_fin _).trans (Curve.finrank_sections_two_smul hg hx').symm
  have he := Submodule.eq_of_le_of_finrank_le hle ((finrank_range_le_card u).trans hd.le)
  obtain ⟨q, rfl, rfl⟩ := Curve.exists_frame_eq hg hx' (u := u)
    (linearIndependent_iff_card_eq_finrank_span.2 (by rw [hd, he]; rfl)) fun i => he.ge (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨q, ⟨ht, J, hJ, hx, hu⟩, hx, hu⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Points
