import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CommutingLinearMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.PlaceBelow
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension

noncomputable section
namespace ProPGrothendieck.Birational₂
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
theorem adjoin_coe_adjoin_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (k : IntermediateField K Ω) (S : Set Ω) : adjoin k (adjoin K S : Set Ω) = adjoin k S :=
  restrictScalars_injective K (by rw [restrictScalars_adjoin_eq_sup, restrictScalars_adjoin_eq_sup, adjoin_self])
theorem exists_surjective_geometric_closed_constants {p : ℕ} [Fact p.Prime] (P : Set ℕ) {K Ω K' Ω' : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {M : IntermediateField K Ω} {C} (c : ProPGrothendieck.Cv M C)
    [Field K'] [IsAlgClosed K'] [Field Ω'] [Algebra K' Ω'] [IsAlgClosed Ω'] (ι : K →+* K') (J : Ω →+* Ω') {M' : IntermediateField K' Ω'} {C'} (i0 : K' →+* PadicAlgCl p)
    (hJ : ∀ a, J (algebraMap _ _ a) = algebraMap _ _ (ι a)) (e : M' = adjoin K' (J '' M)) (c' : ProPGrothendieck.Cv M' C')
    (hC : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K' V → (V.comap (algebraMap M' _) ∈ C' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C)) :
    ∃ r : ProPGrothendieck.Ge M' →* ProPGrothendieck.Ge M, Function.Surjective r ∧ (∀ u x, u.1 (J x) = J ((r u).1 x)) ∧ (NuS M C P).comap r = NuS M' C' P := by
  classical
  have : CharZero K' := i0.charZero
  have : CharZero K := ι.charZero
  let k := algebraicClosure K Ω
  let k' := algebraicClosure K' Ω'
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap K' _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed K'
  have i : k' →+* PadicAlgCl p := i0.comp (IsAlgClosed.lift (R := K') (M := K') (S := k')).toRingHom
  have al : ∀ {z}, IsAlgebraic K z → IsAlgebraic K' (J z) := fun o => o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm)
  let ι' : k →+* k' := (J.comp (algebraMap k Ω)).codRestrict k' fun z => mem_algebraicClosure_iff.2 (al (mem_algebraicClosure_iff.1 z.2))
  obtain ⟨r, rc, rs, hr⟩ := AbsoluteGenusZero.exists_continuous_surjective_restriction₂ hJ c c' e
  have nu := @restrict_mem_unramifiedKernel_of_comap _ _ _ _ _ _ _ _ _ _ _ _ _ hJ _ _ _ _ P _ rc rs hr fun V o => (hC V o).2
  refine ⟨r, rs, fun u z => (hr u z).symm, le_antisymm (fun u hu => Subgroup.mem_sInf.2 fun N hN => ?_) fun u hu => nu hu⟩
  have := c.2.2.2.1
  have := c'.2.2.2.1
  obtain ⟨⟨n, hn⟩, hb, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison p K Ω M C c
  obtain ⟨-, -, -, -, -, S', -, -, -, hS', -⟩ := geometricGroup_comparison p K' Ω' M' C' c'
  obtain ⟨x, ht⟩ : ∃ x : M, Transcendental K' (J x) := by
    by_contra hn
    have : Algebra.IsAlgebraic K' M' := e ▸ isAlgebraic_adjoin (by
      rintro _ ⟨w, hw, rfl⟩
      exact (not_not.1 fun h => hn ⟨⟨w, hw⟩, h⟩ : IsAlgebraic _ _).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans c'.2.1)
  have h1 := (trdeg_eq_of_isAlgebraic_intermediateField M).trans c.2.1
  rw [← trdeg_add_eq K k, trdeg_eq_zero, zero_add, trdeg_eq_of_isAlgebraic_intermediateField (GeometricFunctionField M)] at h1
  have ha := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one h1 (geometricFunctionFieldInclusion M x) fun o => Transcendental.extendScalars k (mt al ht) (IntermediateField.isAlgebraic_iff.1 o)
  obtain ⟨j, cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι' (J.comp (algebraMap (GeometricFunctionField M) Ω)) (fun _ => rfl) (GeometricFunctionField M') (by
    rw [show Set.range (J.comp (algebraMap (GeometricFunctionField M) Ω)) = J '' GeometricFunctionField M from Set.range_comp J Subtype.val |>.trans (by rw [Subtype.range_coe]), GeometricFunctionField, GeometricFunctionField, AbsoluteGenusZero.adjoin_image_adjoin ι' J fun _ => rfl, e]
    exact adjoin_coe_adjoin_eq _ _) (geometricFunctionFieldInclusion M x) ha (ht.extendScalars k')
  choose g _ hg using constantExtension_existsUnique_place k k' ι' _ _ j cx (rational_residue_of_isAlgebraic k _ _ ha)
  have le : S' ⊆ S.image g := fun O o => by
    obtain ⟨V, hV, v⟩ := rep_up (GeometricFunctionField M').val O
    have w : ∀ z, j z ∈ O.1 ↔ J z.1 ∈ V := fun z => (v _).symm.trans (iff_of_eq (congrArg (· ∈ V) (ej z)))
    obtain ⟨a, b⟩ := (hC V hV).1 (by
      convert (hS' O).1 o using 1
      ext a
      exact v (geometricFunctionFieldInclusion M' a))
    refine Finset.mem_image.2 ⟨⟨O.1.comap j, fun a => ?_, fun t => a (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField M) _ fun z => (w z).1 (t.ge trivial))⟩, (hS _).2 ?_, (hg _ O rfl).symm⟩
    · rw [ValuationSubring.mem_comap, cx.cst]; exact O.2.1 _
    · convert b using 1
      ext a
      exact w (geometricFunctionFieldInclusion M a)
  have := compactSpace_Ge M'
  have := hN.1
  have : Finite (ProPGrothendieck.Ge M' ⧸ N) := N.quotient_finite_of_isOpen hN.2.1
  have : DiscreteTopology (ProPGrothendieck.Ge M' ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  obtain ⟨-, a⟩ := card_unramified_continuous_homs_eq_homCount (G := ProPGrothendieck.Ge M' ⧸ N) c ⟨i.comp ι'⟩ hn hS hN.2.2.1
  obtain ⟨_, b⟩ := card_unramified_continuous_homs_eq_homCount (G := ProPGrothendieck.Ge M' ⧸ N) c' ⟨i⟩ (constantExtension_genus k k' ι' _ _ j cx n hn) hS' hN.2.2.1
  obtain ⟨t, ht⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun t => ⟨t.1.comp r, t.2.1.comp rc, fun u o => t.2.2 (nu o)⟩)
    (fun t t' o => Subtype.ext ((MonoidHom.cancel_right rs).1 (congrArg Subtype.val o)))
    (b.trans_le ((homCount_mono _ n ((Finset.card_le_card le).trans Finset.card_image_le)).trans_eq a.symm))).2
    ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk, fun δ o => (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 o N hN)⟩
  exact (QuotientGroup.eq_one_iff u).1 ((DFunLike.congr_fun (congrArg Subtype.val ht) u).symm.trans (t.2.2 hu))
theorem geometric_group_over_closed_constants (P : Set ℕ) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
    (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) : ∃ (D : _) (ρ : ProPGrothendieck.Ge (GeometricFunctionField L) ≃* ProPGrothendieck.Ge L), ProPGrothendieck.Cv (GeometricFunctionField L) D ∧ (∀ t x, (ρ t).1 x = t.1 x) ∧ (∀ t, ρ t ∈ NuS L C P ↔ t ∈ NuS (GeometricFunctionField L) D P) ∧
      ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap (GeometricFunctionField L) Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C) := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have hb := isAlgebraic_constant_extension (L := L)
  obtain ⟨n, -, hS⟩ := exists_genus_and_finite_places_above L d f
  obtain ⟨t, ht⟩ := f
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := C) (M := GeometricFunctionField L) isAlgebraic_algebraicClosure_iff_base (geometricFunctionFieldInclusion L) fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (geometricGroup_apply_eq_of_mem_constantExtension _ s)
  have h : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap (GeometricFunctionField L) Ω) ∈ Subtype.val '' {V : Place (algebraicClosure K Ω) (GeometricFunctionField L) | V.1.comap (geometricFunctionFieldInclusion L) ∈ C} ↔ V.comap (algebraMap L Ω) ∈ C) :=
    fun V v => ⟨fun ⟨W, m, e⟩ => by change (V.comap (algebraMap (GeometricFunctionField L) Ω)).comap (geometricFunctionFieldInclusion L) ∈ C; rw [← e]; exact m, fun m => ⟨placeBelowValuationSubring L v, m, rfl⟩⟩
  replace r3 := r3.trans (Set.ext fun s => exists_congr fun V => and_congr_right fun v => and_congr_left' (not_congr (h V ⟨v.1, fun x a => v.2 x ((isAlgebraic_algebraicClosure_iff_base x).2 a)⟩).symm) : _ = klJ _ _)
  have := compactSpace_Ge L
  have := compactSpace_Ge (GeometricFunctionField L)
  refine ⟨_, .ofBijective ρ ⟨r2, r5⟩, ⟨⟨t, ht ▸ (adjoin_coe_adjoin_eq _ _).symm⟩, by rw [← d, klT, klT, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add],
    eq_bot_of_isAlgClosed_of_isAlgebraic _, hb, (hS C c).image Subtype.val⟩, r0, fun t => ?_, h⟩
  rw [klE, klE]
  exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
theorem openCurveGroupBaseChange_holds : OpenCurveGroupBaseChange := by
  rintro p _ X Y C D J - - dX dY c d ⟨i⟩ hJ e h
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  have : IsAlgClosed Y.kb := IsAlgClosure.isAlgClosed Y.L
  obtain ⟨C', ρ, a1, a2, a3, a4⟩ := geometric_group_over_closed_constants Set.univ X.fg dX c
  obtain ⟨D', σ, b1, b2, b3, b4⟩ := geometric_group_over_closed_constants Set.univ Y.fg dY d
  let ι : X.kb →+* Y.kb := (J.comp (algebraMap _ X.Ω)).codRestrict Y.kb fun z => (hJ _).2 z.2
  obtain ⟨r, r1, r2, r3⟩ := exists_surjective_geometric_closed_constants Set.univ a1 ι J i (fun _ => rfl) (by
    rw [GeometricFunctionField, GeometricFunctionField, AbsoluteGenusZero.adjoin_image_adjoin ι J fun _ => rfl]
    exact restrictScalars_injective Y.L (by rw [restrictScalars_adjoin_eq_sup, restrictScalars_adjoin_eq_sup, adjoin_self, sup_comm, e, sup_comm])) b1 fun V v => by
      have w : ProPGrothendieck.IsPlaceTrivialOnConstants Y.L V := ⟨v.1, fun x a => v.2 x ((isAlgebraic_algebraicClosure_iff_base x).2 a)⟩
      rw [b4 V w, h V w]
      exact and_congr_right fun n => (a4 _ ⟨n, fun x a => w.2 _ (mem_algebraicClosure_iff.1 ((hJ x).2 (mem_algebraicClosure_iff.2 a)))⟩).symm
  refine ⟨ρ.toMonoidHom.comp (r.comp σ.symm.toMonoidHom), ρ.surjective.comp (r1.comp σ.symm.surjective), σ.surjective.forall.2 fun u x => ?_, SetLike.ext (σ.surjective.forall.2 fun u => ?_)⟩
  · simp [a2, b2, r2]
  · rw [b3, ← r3]; simp [a3]
end ProPGrothendieck.Birational₂
