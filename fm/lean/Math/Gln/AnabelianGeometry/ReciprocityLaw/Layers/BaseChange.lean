import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.ClosedConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.BaseChange
open IntermediateField Cardinal
open scoped Pointwise

variable {K k : Type} [Field K] [Field k]

theorem exists_transcendental {Ω : Type} [Field Ω] [Algebra k Ω] {S : Set Ω}
    (h : Algebra.trdeg k (adjoin k S) = 1) : ∃ x ∈ S, Transcendental k x := by
  by_contra! hn
  have := isAlgebraic_adjoin fun x hx => (not_not.1 (hn x hx)).isIntegral
  exact zero_ne_one (trdeg_eq_zero.symm.trans h)

theorem nonempty_ringHom_padicAlgCl [CharZero k] (hk : #k ≤ 𝔠) (κ : Type) [Field κ] [Algebra k κ]
    [Algebra.IsAlgebraic k κ] (p : ℕ) [Fact p.Prime] : Nonempty (κ →+* PadicAlgCl p) := by
  have h : 𝔠 ≤ #(PadicAlgCl p) := continuum_le_cardinal_of_module ℚ_[p] _
  obtain ⟨φ, -⟩ := ProPGrothendieck.emb_card ℚ k (PadicAlgCl p) mk_le_aleph0 (aleph0_lt_continuum.trans_le h)
    (hk.trans h)
  let _ := φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : κ →ₐ[k] PadicAlgCl p).toRingHom⟩

theorem isAlgebraic_adjoin_of_transcendental (C : FieldCurve k) {x : C.Ω} (hx : Transcendental k x) :
    Algebra.IsAlgebraic (algebraicClosure k C.Ω)⟮x⟯ C.Ω := by
  have h := (ProPGrothendieck.HyperbolicCurves.trdeg_eq_of_isAlgebraic_intermediateField C.F).trans C.trdeg
  rw [← trdeg_add_eq k (algebraicClosure k C.Ω), trdeg_eq_zero, zero_add] at h
  exact ProPGrothendieck.AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one h x hx.algebraicClosure

theorem mem_inertia_of_geometric (C : FieldCurve k) {V : ValuationSubring C.Ω} (hV : V ∈ C.places)
    {s : C.Ω ≃ₐ[C.F] C.Ω} (hs : s ∈ C.geometric) (h : ∀ x, x ∈ V ↔ s x ∈ V) : s ∈ C.inertia V := by
  intro x hx
  have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  obtain ⟨t, -, -, ht⟩ := ProPGrothendieck.exists_transcendental_over_algebraicClosure C.F C.trdeg
  obtain ⟨c, hc⟩ := ProPGrothendieck.rational_residue_of_isAlgebraic _ C.Ω t ht
    ⟨V, fun c => hV.2 _ (mem_algebraicClosure_iff.1 c.2), hV.1⟩ x hx
  have hc' : V.valuation (s (x - c)) < 1 := (ProPGrothendieck.CuspidalExtension.valuation_map_lt_one_iff₆ (s : C.Ω →+* C.Ω) h _).2 hc
  rw [map_sub, (C.mem_geometric s).1 hs _ (mem_algebraicClosure_iff.1 c.2)] at hc'
  rw [← sub_sub_sub_cancel_right _ _ c.1]
  exact V.valuation.map_sub_lt hc' hc

variable [Algebra K k]

structure IsConstantExtension (C : FieldCurve K) (C' : FieldCurve k) (J : C.Ω →+* C'.Ω) : Prop where
  commutes : ∀ c, J (algebraMap K _ c) = algebraMap k _ (algebraMap K k c)
  functionField : C'.F = adjoin k (J '' C.F)
  cusps : ∀ V ∈ C'.places, V.comap (algebraMap C'.F C'.Ω) ∈ C'.cusps ↔
    V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap C.F C.Ω) ∈ C.cusps

theorem exists_functionField [CharZero K] [CharZero k] (C : FieldCurve K) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (J : C.Ω →+* Ω),
      (∀ c, J (algebraMap K _ c) = algebraMap k _ (algebraMap K k c)) ∧ Algebra.trdeg k Ω = 1 ∧
      (∃ x ∈ J '' C.F, Transcendental k x) ∧
      ∀ x ∈ adjoin k (J '' C.F), IsAlgebraic k x → x ∈ Set.range (algebraMap k Ω) := by
  let κ := algebraicClosure K C.Ω
  let κ' := AlgebraicClosure k
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have ι : κ →ₐ[K] κ' := IsAlgClosed.lift
  obtain ⟨Ω, _, _, _, J, hJ, hC, hext⟩ := ProPGrothendieck.AbsoluteGenusZero.exists_constant_extension_trdeg_one (K := C.Ω) ι.toRingHom
  let _ : Algebra k Ω := ((algebraMap κ' Ω).comp (algebraMap k κ')).toAlgebra
  have : IsScalarTower k κ' Ω := .of_algebraMap_eq' rfl
  obtain ⟨_, -, ⟨h₁, h₂, h₃, h₄, -⟩, -⟩ := ProPGrothendieck.Birational₂.geometric_group_over_closed_constants Set.univ C.fg C.trdeg C.finite
  replace hC := hC _ ⟨h₁, h₂, h₃, h₄, Set.finite_empty⟩
  rw [ProPGrothendieck.CurvesBelowTowersStatements.GeometricFunctionField, ProPGrothendieck.AbsoluteGenusZero.adjoin_image_adjoin _ J hJ] at hC
  obtain ⟨-, hd, -, _, -⟩ := hC
  obtain ⟨t, ht, htr⟩ := exists_transcendental hd
  refine ⟨Ω, _, ‹_›, ‹_›, J, fun c => (hJ (algebraMap K κ c)).trans (congrArg _ (ι.commutes c)), ?_,
    ⟨t, ht, fun h => htr (h.tower_top κ')⟩, fun x hx ha => ?_⟩
  · rw [← trdeg_add_eq k κ', trdeg_eq_zero, zero_add, ← hd]
    exact ProPGrothendieck.HyperbolicCurves.trdeg_eq_of_isAlgebraic_intermediateField _
  obtain ⟨c, rfl⟩ := ProPGrothendieck.AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgClosed (ha.tower_top κ')
  suffices h : ∀ σ : κ' ≃ₐ[k] κ', σ c = c by
    obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 h
    exact ⟨c, rfl⟩
  intro σ
  obtain ⟨r, -, hr⟩ := ProPGrothendieck.CuspidalExtension.exists_continuous_galois_restriction₂ (L := K) (L' := k) ι.toRingHom
    fun c => ⟨algebraMap K k c, (ι.commutes c).symm⟩
  obtain ⟨s, hs⟩ := C.exists_lift κ.val (r σ)
  obtain ⟨A, hAJ, hA⟩ := hext s.toRingEquiv (r σ) σ.toRingEquiv (r σ).surjective
    (fun c => (hs c).symm) (hr σ)
  refine (algebraMap κ' Ω).injective ((hA c).symm.trans
    (RingHom.eqOn_field_closure (f := A.toRingHom) (g := .id Ω) ?_ hx))
  rintro _ (⟨c, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact (hA _).trans (congrArg _ (σ.commutes c))
  · exact (hAJ y).trans (congrArg J (s.commutes ⟨y, hy⟩))

variable (k) in
theorem exists_isConstantExtension [CharZero K] [CharZero k] (C : FieldCurve K) :
    ∃ (C' : FieldCurve k) (J : C.Ω →+* C'.Ω), IsConstantExtension C C' J := by
  obtain ⟨Ω, _, _, _, J, hJ, hΩ, ⟨t, ht, htr⟩, hconst⟩ := exists_functionField (k := k) C
  let F := adjoin k (J '' C.F)
  let j : C.F →+* F := (J.comp (algebraMap _ _)).codRestrict F
    fun x => subset_adjoin _ _ ⟨x, x.2, rfl⟩
  obtain ⟨hd, ha⟩ := ProPGrothendieck.trdeg_eq_one_and_isAlgebraic_of_transcendental_mem hΩ F (subset_adjoin _ _ ht) htr
  have hfg : F.FG := by
    obtain ⟨S, hS⟩ := C.fg
    simp only [F, ← hS, ProPGrothendieck.AbsoluteGenusZero.adjoin_image_adjoin _ J hJ]
    exact fg_adjoin_of_finite (S.finite_toSet.image _)
  have hk (x : F) (h : IsAlgebraic k x.1) : ∃ c, algebraMap k F c = x :=
    (hconst x x.2 h).imp fun _ h => Subtype.ext h
  let D := {W : ValuationSubring F | (∀ c, algebraMap k F c ∈ W) ∧ (∃ x, j x ∉ W) ∧
    W.comap j ∈ C.cusps}
  have hD : D.Finite := by
    refine .of_finite_fibers (ValuationSubring.comap · j)
      (C.finite.subset (Set.image_subset_iff.2 fun _ h => h.2.2)) ?_
    rintro _ ⟨W, ⟨hW, ⟨x, hx⟩, -⟩, rfl⟩
    exact (ProPGrothendieck.NodalFibres.finite_poles_of_nonconstant hΩ hfg (j x) fun h => (hk _ h).elim fun c e => hx (e ▸ hW c)).subset
      fun W' h => ⟨h.1.1, fun h' => hx ((show W'.comap j = W.comap j from h.2).le h')⟩
  refine ⟨⟨Ω, F, hfg, hd, eq_bot_iff.2 fun x hx =>
    hk x (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)), ha, D, hD⟩, J, hJ, rfl, fun V hV => ?_⟩
  exact ⟨fun ⟨_, ⟨x, hx⟩, h⟩ => ⟨fun e => hx (e.ge trivial : x.1 ∈ V.comap J), h⟩, fun h =>
    ⟨fun c => hV.2 _ (isAlgebraic_algebraMap c),
      not_forall.1 fun e => h.1 (ProPGrothendieck.valuationSubring_eq_top_of_isAlgebraic (A := C.F) _ e), h.2⟩⟩

namespace IsConstantExtension
variable {C : FieldCurve K} {C' : FieldCurve k} {J : C.Ω →+* C'.Ω} (H : IsConstantExtension C C' J)
include H

theorem isAlgebraic {x : C.Ω} (hx : IsAlgebraic K x) : IsAlgebraic k (J x) :=
  hx.ringHom_of_comp_eq _ J (algebraMap K k).injective (RingHom.ext fun c => (H.commutes c).symm)

def constants : algebraicClosure K C.Ω →+* algebraicClosure k C'.Ω :=
  (J.comp (algebraMap _ C.Ω)).codRestrict _ fun c =>
    mem_algebraicClosure_iff.2 (H.isAlgebraic (mem_algebraicClosure_iff.1 c.2))

theorem comap_mem_places {V : ValuationSubring C'.Ω} (hV : V ∈ C'.places) (h : V.comap J ≠ ⊤) :
    V.comap J ∈ C.places := ⟨h, fun _ hx => hV.2 _ (H.isAlgebraic hx)⟩

variable [CharZero k]

theorem exists_place {O : ValuationSubring C.Ω} (hO : O ∈ C.places) :
    (∃ V ∈ C'.places, V.comap J = O) ∧ ∀ V ∈ C'.places, ∀ W ∈ C'.places, V.comap J = O →
      W.comap J = O → ∃ t ∈ C'.geometric, (∀ x, t (J x) = J x) ∧ ∀ x, x ∈ V ↔ t x ∈ W := by
  have : IsAlgClosed (algebraicClosure K C.Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := exists_transcendental (H.functionField ▸ C'.trdeg)
  have ha := isAlgebraic_adjoin_of_transcendental C (mt H.isAlgebraic hx)
  obtain ⟨U, hU⟩ : ∃ U, U = adjoin (algebraicClosure k C'.Ω) (Set.range J) := ⟨_, rfl⟩
  obtain ⟨j, hj, e⟩ := ProPGrothendieck.AbsoluteGenusZero.exists_cx_lift_of_transcendental H.constants J (fun _ => rfl) U hU x ha hx.algebraicClosure
  have hP := ProPGrothendieck.constantExtension_existsUnique_place _ _ _ _ _ j hj (ProPGrothendieck.rational_residue_of_isAlgebraic _ _ x ha)
    ⟨O, fun c => hO.2 _ (mem_algebraicClosure_iff.1 c.2), hO.1⟩
  obtain ⟨⟨P, hP, hP'⟩, hPO, huniq⟩ := hP
  have hcomap (V : ValuationSubring C'.Ω) : (V.comap (algebraMap U _)).comap j = V.comap J :=
    congrArg V.comap (RingHom.ext e : (algebraMap U _).comp j = J)
  constructor
  · obtain ⟨V, rfl⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := C'.Ω) P
    exact ⟨V, ⟨fun h => hP' (h ▸ rfl), fun x h => hP ⟨x, mem_algebraicClosure_iff.2 h⟩⟩,
      (hcomap V).symm.trans hPO⟩
  have key (V) (hV : V ∈ C'.places) (h : V.comap J = O) : V.comap (algebraMap U _) = P :=
    congrArg Subtype.val (huniq ⟨V.comap _, fun c => hV.2 _ (mem_algebraicClosure_iff.1 c.2),
      fun h' => hO.1 (by rw [← h, ← hcomap, h']; rfl)⟩ ((hcomap V).trans h))
  intro V hV W hW hVO hWO
  have hJU (y) : J y ∈ U := e y ▸ (j y).2
  have hFU : C'.F ≤ U.restrictScalars k :=
    H.functionField ▸ adjoin_le_iff.2 (Set.image_subset_iff.2 fun y _ => hJU y)
  have := ProPGrothendieck.hs_alg hFU
  have : IsGalois U C'.Ω := ProPGrothendieck.hs_gal (U.restrictScalars k)
  obtain ⟨t, rfl⟩ := Places.exists_smul_eq_of_comap_eq (key V hV hVO) (key W hW hWO)
  exact ⟨.ofRingEquiv (f := t.toRingEquiv) fun y => t.commutes ⟨y, hFU y.2⟩,
    (C'.mem_geometric _).2 fun y h =>
      t.commutes ⟨y, U.algebraMap_mem ⟨y, mem_algebraicClosure_iff.2 h⟩⟩,
    fun y => t.commutes ⟨_, hJU y⟩,
    fun y => (ValuationSubring.smul_mem_pointwise_smul_iff (g := t)).symm⟩

variable [CharZero K] (hk : #k ≤ 𝔠) {r : (C'.Ω ≃ₐ[C'.F] C'.Ω) →* C.Ω ≃ₐ[C.F] C.Ω}
  (hr : ∀ s x, J (r s x) = s (J x))
include hk hr

theorem map_geometric : C'.geometric.map r = C.geometric ∧
    ∀ s ∈ C'.geometric, r s ∈ C.kernel ↔ s ∈ C'.kernel := by
  have : IsAlgClosed (algebraicClosure K C.Ω) := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed (algebraicClosure k C'.Ω) := IsAlgClosure.isAlgClosed k
  obtain ⟨i⟩ := nonempty_ringHom_padicAlgCl hk (algebraicClosure k C'.Ω) 3
  obtain ⟨D, e, hC, he, hN, hD⟩ := ProPGrothendieck.Birational₂.geometric_group_over_closed_constants Set.univ C.fg C.trdeg C.finite
  obtain ⟨D', e', hC', he', hN', hD'⟩ := ProPGrothendieck.Birational₂.geometric_group_over_closed_constants Set.univ C'.fg C'.trdeg C'.finite
  obtain ⟨ρ, hsurj, hρ, hker⟩ := ProPGrothendieck.Birational₂.exists_surjective_geometric_closed_constants Set.univ hC H.constants J i (fun _ => rfl)
    (by rw [ProPGrothendieck.CurvesBelowTowersStatements.GeometricFunctionField, ProPGrothendieck.CurvesBelowTowersStatements.GeometricFunctionField, ProPGrothendieck.AbsoluteGenusZero.adjoin_image_adjoin H.constants J fun _ => rfl, H.functionField,
      ProPGrothendieck.Birational₂.adjoin_coe_adjoin_eq]) hC' fun V h => by
      have hV : V ∈ C'.places := ⟨h.1, fun x hx => h.2 x (hx.tower_top _)⟩
      rw [hD' V hV, H.cusps V hV]
      exact and_congr_right fun h => (hD _ (H.comap_mem_places hV h)).symm
  have hre (u) : r (e' u) = e (ρ u) := AlgEquiv.ext fun x => J.injective (by rw [hr, he, he', hρ])
  have hgeo (s) (hs : s ∈ C'.geometric) : ∃ u, (e' u).1 = s :=
    (e'.surjective ⟨s, hs⟩).imp fun _ => congrArg Subtype.val
  refine ⟨le_antisymm (Subgroup.map_le_iff_le_comap.2 fun s hs => ?_) fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨u, rfl⟩ := hgeo s hs
    rw [Subgroup.mem_comap, hre]
    exact (e _).2
  · obtain ⟨u, hu⟩ := e.surjective.comp hsurj ⟨s, hs⟩
    exact ⟨e' u, (e' u).2, (hre u).trans (congrArg Subtype.val hu)⟩
  · obtain ⟨u, rfl⟩ := hgeo s hs
    rw [hre, Library.mem_kernel_iff, Library.mem_kernel_iff, hN, hN', ← hker, Subgroup.mem_comap]

theorem image_inertia {V : ValuationSubring C'.Ω} (hV : V ∈ C'.places) (h : V.comap J ≠ ⊤) :
    r '' C'.inertia V = C.inertia (V.comap J) := by
  refine subset_antisymm (Set.image_subset_iff.2 fun s hs x hx => ?_) fun s hs => ?_
  · rw [← ProPGrothendieck.CuspidalExtension.valuation_map_lt_one_iff₆ J (W := V) fun _ => Iff.rfl, map_sub, hr]
    exact hs _ hx
  have hO := H.comap_mem_places hV h
  obtain ⟨u, hu, rfl⟩ := (H.map_geometric hk hr).1.ge (C.inertia_subset_geometric hO hs)
  obtain ⟨t, ht, htJ, htV⟩ := (H.exists_place hO).2 V hV _ (C'.smul_mem_places hV u⁻¹) rfl (by
    ext x
    rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := r u) (S := V.comap J),
      C.smul_eq_of_mem_inertia hs]
    simp [ValuationSubring.mem_inv_pointwise_smul_iff, hr])
  exact ⟨u * t, mem_inertia_of_geometric C' hV (mul_mem hu ht) fun x =>
      (htV x).trans ValuationSubring.mem_inv_pointwise_smul_iff,
    AlgEquiv.ext fun x => J.injective (by rw [hr, hr, AlgEquiv.mul_apply, htJ])⟩

end IsConstantExtension

theorem mk_adicCompletion_le [NumberField K] (v : Place K) : #(v.adicCompletion K) ≤ 𝔠 := by
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have h : Function.Surjective fun u : ℕ → K =>
      Filter.limUnder .atTop fun n => algebraMap K (v.adicCompletion K) (u n) := fun x => by
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.1 (v.denseRange_algebraMap K x)
    choose a ha using hu
    exact ⟨a, by simpa only [ha] using hx.limUnder_eq⟩
  simpa using mk_le_of_surjective h

end Layers.BaseChange

namespace Extension.Model
open Layers.BaseChange Cardinal

variable {K : Type} [Field K] {X : Extension K}

theorem nonempty_baseChange [CharZero K] (M : X.Model K) (k : Type) [Field k] [Algebra K k]
    (hk : #k ≤ 𝔠) : Nonempty (X.Model k) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨C, J, H⟩ := exists_isConstantExtension k M.C
  obtain ⟨r, hc, hr⟩ := ProPGrothendieck.CuspidalExtension.exists_continuous_galois_restriction₂ (L := M.C.F) (L' := C.F) J fun x =>
    ⟨⟨_, H.functionField.ge (IntermediateField.subset_adjoin _ _ ⟨x, x.2, rfl⟩)⟩, rfl⟩
  obtain ⟨hmap, hker⟩ := H.map_geometric hk hr
  have himage {V} (hV : V ∈ C.places) (h : V.comap J ≠ ⊤) :
      M.f.comp r '' C.inertia V = M.f '' M.C.inertia (V.comap J) := by
    rw [MonoidHom.coe_comp, Set.image_comp, H.image_inertia hk hr hV h]
  refine ⟨C, J.comp M.θ, fun x => (congrArg J (M.θ_algebraMap x)).trans (H.commutes x), M.f.comp r,
    M.continuous.comp hc, fun s y => (congrArg J (M.proj_apply _ y)).trans (hr s _), ?_,
    by rw [← Subgroup.map_map, hmap, M.map], M.cuspGroups.trans (Set.ext fun I => ⟨?_, ?_⟩)⟩
  · exact le_antisymm (fun s hs => (hker s hs.2).1 (M.ker.le ⟨hs.1, hmap.le ⟨s, hs.2, rfl⟩⟩))
      fun s hs => have h := C.kernel_le_geometric hs; ⟨(M.ker.ge ((hker s h).2 hs)).1, h⟩
  · rintro ⟨O, hO, hcusp, hI⟩
    obtain ⟨V, hV, rfl⟩ := (H.exists_place hO).1
    exact ⟨V, hV, (H.cusps V hV).2 ⟨hO.1, hcusp⟩, hI.trans (himage hV hO.1).symm⟩
  · rintro ⟨V, hV, hcusp, hI⟩
    obtain ⟨h, hcusp⟩ := (H.cusps V hV).1 hcusp
    exact ⟨_, H.comap_mem_places hV h, hcusp, hI.trans (himage hV h)⟩

theorem curvePlaces_eq_univ [NumberField K] (M : X.Model K) : X.curvePlaces = Set.univ :=
  Set.eq_univ_of_forall fun v => M.nonempty_baseChange _ (mk_adicCompletion_le v)

end Extension.Model

theorem baseChange : Step.BaseChange :=
  fun _ _ _ _ _ M => Set.eq_univ_iff_forall.1 M.curvePlaces_eq_univ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
