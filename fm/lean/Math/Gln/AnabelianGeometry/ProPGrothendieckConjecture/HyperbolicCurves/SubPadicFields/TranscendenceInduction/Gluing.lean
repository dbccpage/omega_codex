import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ReductionPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ReductionPart03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
theorem restrict_mem_unramifiedKernel {k k' K F : Type} [Field k] [Field k'] [Field K] [Algebra k K] [Field F] [Algebra k' F] {J : K →+* F}
    (al : ∀ {z}, IsAlgebraic k z → IsAlgebraic k' (J z)) {M : IntermediateField k K} {M' : IntermediateField k' F} {C C'} (P : Set ℕ) {r : ProPGrothendieck.Ge M' →* ProPGrothendieck.Ge M}
    (hc : Continuous r) (hs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z))
    (hC : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k' V → V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C → V.comap (algebraMap M' _) ∈ C') {u} (hu : u ∈ NuS M' C' P) : r u ∈ NuS M C P := by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hu (U.comap r) ⟨h1.comap r, h2.preimage hc, by rwa [Subgroup.index_comap_of_surjective _ hs], fun V hV n s hs => ?_⟩
  have key : ∀ z, J z ∈ V → (r s).1 z - z = 0 ∨ J ((r s).1 z - z)⁻¹ ∉ V := fun z hz => by
    have := hs _ hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← hr, ← map_sub, map_eq_zero, ← map_inv₀] at this
    exact this
  by_cases h : V.comap J = ⊤
  · have ht : ∀ z, J z ∈ V := fun z => (h ▸ ValuationSubring.mem_top z : z ∈ V.comap J)
    have : r s = 1 := Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 ((key z (ht z)).resolve_right fun h => h (ht _)))
    simp [this]
  · refine h4 (V.comap J) ⟨h, fun x hx => ?_⟩ (fun o => n (hC V hV ⟨h, o⟩)) _ fun z hz => ?_
    · exact hV.2 _ (al hx)
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
      exact key z hz
theorem n1_nu {p : ℕ} [hp : Fact p.Prime] {K K' Ω Ω' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K' Ω'] [IsAlgClosed Ω']
    {J : Ω →+* Ω'} (al : ∀ {z}, IsAlgebraic K z → IsAlgebraic K' (J z)) {M : IntermediateField K Ω} {M' : IntermediateField K' Ω'} {C C'} (c : ProPGrothendieck.Cv M C) (c' : ProPGrothendieck.Cv M' C')
    (e : M' = adjoin K' (J '' M)) (i : algebraicClosure K' Ω' →+* PadicAlgCl p)
    (hC : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K' V → (V.comap (algebraMap M' _) ∈ C' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C)) {r : ProPGrothendieck.Ge M' →* ProPGrothendieck.Ge M}
    (rc : Continuous r) (rs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z)) (u : ProPGrothendieck.Ge M') : r u ∈ MaxProPUnramifiedKernel M C p ↔ u ∈ MaxProPUnramifiedKernel M' C' p := by
  classical
  let k := algebraicClosure K Ω
  let k' := algebraicClosure K' Ω'
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap K' _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed K'
  let ι' : k →+* k' := (J.comp (algebraMap k Ω)).codRestrict k' fun z => mem_algebraicClosure_iff.2 (al (mem_algebraicClosure_iff.1 z.2))
  have nu : ∀ {u}, u ∈ NuS M' C' {p} → r u ∈ NuS M C {p} := restrict_mem_unramifiedKernel al {p} rc rs hr fun V o => (hC V o).2
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out]
  refine ⟨fun hu => Subgroup.mem_sInf.2 fun N hN => ?_, nu⟩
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
  obtain ⟨j, cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι' (J.comp (algebraMap (GeometricFunctionField M) Ω)) (fun _ => rfl) (GeometricFunctionField M') (le_antisymm (by
      have v : M' ≤ (adjoin k' (Set.range (J.comp (algebraMap (GeometricFunctionField M) Ω)))).restrictScalars K' := e ▸ adjoin_le_iff.2 (by
        rintro _ ⟨y, hy, rfl⟩
        exact subset_adjoin k' _ ⟨geometricFunctionFieldInclusion M ⟨y, hy⟩, rfl⟩)
      exact adjoin_le_iff.2 v) (adjoin_le_iff.2 (by
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      change J y ∈ GeometricFunctionField M'
      induction hy using adjoin_induction with
      | mem y hy => exact subset_adjoin _ _ (e.ge (subset_adjoin _ _ ⟨y, hy, rfl⟩))
      | algebraMap a => exact (GeometricFunctionField M').algebraMap_mem (ι' a)
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy))) (geometricFunctionFieldInclusion M x) ha (ht.extendScalars k')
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
theorem n1_val {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {x : Ω} (h : x ≠ 0) : V.valuation x = 1 ↔ x ∈ V ∧ x⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h)), le_antisymm_iff]
section
variable {K K1 Ω Ω' : Type} [Field K] [Field K1] [Field Ω] [Field Ω'] [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra K Ω']
  {L : IntermediateField K1 Ω} {L' : IntermediateField K Ω'} {C : Set (ValuationSubring L)} {C' : Set (ValuationSubring L')}
theorem n1_tr (cv' : ProPGrothendieck.Cv L' C') (η : Ω' →ₐ[K] Ω) {u : Ω'} (hu : Transcendental K u) (h : IsAlgebraic K1 (η u)) (x : Ω') : IsAlgebraic K1 (η x) := by
  let S : Subfield Ω' := (algebraicClosure K1 Ω).toSubfield.comap η.toRingHom
  have := isAlgebraic_subfield_of_transcendental_mem cv' u hu S (fun c => mem_algebraicClosure_iff.2 (((isAlgebraic_algebraMap c).algHom η).tower_top K1)) (mem_algebraicClosure_iff.2 h)
  exact ((Algebra.IsIntegral.isIntegral (R := S) x).map_of_comp_eq
    ((η.toRingHom.comp S.subtype).codRestrict (algebraicClosure K1 Ω) fun y => y.2) η.toRingHom rfl).isAlgebraic.restrictScalars K1
theorem n1_fix {S : Set Ω} (θ : Ω ≃ₐ[K1] Ω) (h : ∀ x ∈ S, θ x = x) : ∀ x ∈ adjoin K1 S, θ x = x := fun x hx => by
  induction hx using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact θ.commutes c
  | add x y _ _ a b => rw [map_add, a, b]
  | mul x y _ _ a b => rw [map_mul, a, b]
  | inv x _ a => rw [map_inv₀, a]
variable [CharZero K] [IsAlgClosed Ω] [IsAlgClosed Ω']
theorem n1_emb (cv : ProPGrothendieck.Cv L C) (cv' : ProPGrothendieck.Cv L' C') (e : algebraicClosure K Ω' →ₐ[K] Ω) :
    ∃ (J : Ω' →ₐ[K] Ω) (z : L'), (∀ x : algebraicClosure K Ω', J x = e x) ∧ Transcendental K1 (J z) := by
  have := cv.2.2.2.1
  have := cv'.2.2.2.1
  obtain ⟨y, -, hy, -⟩ := exists_transcendental_over_algebraicClosure L cv.2.1
  obtain ⟨z, zm, hz, ha⟩ := exists_transcendental_over_algebraicClosure L' cv'.2.1
  let : Algebra (algebraicClosure K Ω') Ω := e.toRingHom.toAlgebra
  have : IsScalarTower K (algebraicClosure K Ω') Ω := .of_algebraMap_eq fun x => (e.commutes x).symm
  have hy1 : Transcendental K1 y := fun h => hy (h.tower_top _)
  have hy2 : Transcendental (algebraicClosure K Ω') y := fun h => hy1 ((h.restrictScalars K).tower_top K1)
  let w : (algebraicClosure K Ω')⟮z⟯ →ₐ[algebraicClosure K Ω'] Ω :=
    (val _).comp ((RatFunc.algEquivOfTranscendental z hz).symm.trans (RatFunc.algEquivOfTranscendental y hy2)).toAlgHom
  have wz : w ⟨z, mem_adjoin_simple_self _ z⟩ = y := by
    have : (RatFunc.algEquivOfTranscendental z hz).symm ⟨z, mem_adjoin_simple_self _ z⟩ = RatFunc.X :=
      (AlgEquiv.symm_apply_eq _).2 (Subtype.ext (by simp))
    simp [w, this]
  let : Algebra (algebraicClosure K Ω')⟮z⟯ Ω := w.toRingHom.toAlgebra
  let J0 : Ω' →ₐ[(algebraicClosure K Ω')⟮z⟯] Ω := IsAlgClosed.lift
  have j1 : ∀ x : algebraicClosure K Ω', J0 x = e x := fun x => (J0.commutes (algebraMap _ _ x)).trans (w.commutes x)
  refine ⟨⟨J0.toRingHom, fun c => (j1 (algebraMap K _ c)).trans (e.commutes c)⟩, ⟨z, zm⟩, j1, ?_⟩
  have : J0 z = y := (J0.commutes ⟨z, mem_adjoin_simple_self _ z⟩).trans wz
  change Transcendental K1 (J0 z)
  rwa [this]
omit [IsAlgClosed Ω] in
theorem n1_res [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic L' Ω'] (J : Ω' →ₐ[K] Ω) (h : ∀ z : L', J z ∈ L) :
    ∃ r : (Ω ≃ₐ[L] Ω) →* (Ω' ≃ₐ[L'] Ω'), Continuous r ∧ ∀ s x, J (r s x) = s (J x) := by
  classical
  have := isGalois_curveField_algClosure L'
  let : Algebra Ω' Ω := J.toRingHom.toAlgebra
  let ψ : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[L'] Ω) := .mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) fun z => s.commutes ⟨_, h z⟩) fun _ _ => rfl
  have hr : ∀ s x, J ((AlgEquiv.restrictNormalHom Ω').comp ψ s x) = s (J x) := fun s x => AlgEquiv.restrictNormal_commutes (ψ s) Ω' x
  refine ⟨_, continuous_of_continuousAt_one _ fun U hU => ?_, hr⟩
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact ⟨S.image J, fun s hs => hS _ fun x hx => J.toRingHom.injective ((hr s x).trans (hs _ (Finset.mem_image_of_mem _ hx)))⟩
theorem n1_glue (cv : ProPGrothendieck.Cv L C) (cv' : ProPGrothendieck.Cv L' C') (J η : Ω' →ₐ[K] Ω) (h : ∀ x : algebraicClosure K Ω', η x = J x) (z : L') (hJ : Transcendental K1 (J z)) (hη : Transcendental K1 (η z))
    (t : Ω' ≃ₐ[L'] Ω') (s : Ω ≃ₐ[L] Ω) (cp : ∀ x : algebraicClosure K Ω', J (t x) = s (J x)) :
    ∃ θ : Ω ≃ₐ[K1] Ω, (∀ x, θ (J x) = η (t x)) ∧ ∀ c : algebraicClosure K1 Ω, θ c = s c := by
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : CharZero (algebraicClosure K Ω') := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K1 Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K1 Ω) := IsAlgClosure.isAlgClosed K1
  have hz' : Transcendental K (z : Ω') := fun h => hJ ((h.algHom J).tower_top K1)
  let ι : algebraicClosure K Ω' →+* algebraicClosure K1 Ω := (J.toRingHom.comp (algebraMap _ Ω')).codRestrict _ fun x =>
    mem_algebraicClosure_iff.2 (((mem_algebraicClosure_iff.1 x.2).algHom J).tower_top K1)
  let U := fun θ : Ω' →ₐ[K] Ω => adjoin (algebraicClosure K1 Ω) (Set.range θ)
  let I : ∀ θ : Ω' →ₐ[K] Ω, Ω' →+* U θ := fun θ => θ.toRingHom.codRestrict _ fun x => subset_adjoin _ _ ⟨x, rfl⟩
  have cx : ∀ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = J x) → Transcendental K1 (θ z) → ProPGrothendieck.Cx ι (I θ) := fun θ a1 hy => by
    refine constantExtensionLinearDisjoint_holds₂ _ _ ι Ω' _ _ z (fun c => Subtype.ext (a1 c)) ?_ ?_ fun h => hy ?_
    · apply map_injective (U θ).val
      rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]; rfl
    · exact isAlgebraic_subfield_of_transcendental_mem cv' z hz' (algebraicClosure K Ω')⟮(z : Ω')⟯.toSubfield
        (fun c => (algebraicClosure K Ω')⟮(z : Ω')⟯.algebraMap_mem (algebraMap K _ c)) (mem_adjoin_simple_self _ _)
    · exact (h.algHom (U θ).val).restrictScalars K1
  obtain ⟨τ, ⟨b1, b2⟩, -⟩ := constantExtension_map _ _ ι Ω' _ _ (cx η h hη) ι Ω' _ _ (cx J (fun _ => rfl) hJ) rfl (t : Ω' →+* Ω') (restrictToConstants L' t).toRingEquiv (restrictToConstants L s).toRingEquiv
    (fun _ => rfl) fun c => Subtype.ext (cp c)
  have b3 : ∀ c : K1, (τ (algebraMap (algebraicClosure K1 Ω) _ (algebraMap K1 _ c))).1 = algebraMap K1 Ω c := fun c =>
    (congrArg Subtype.val (b2 _)).trans ((s.restrictScalars K1).commutes c)
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq_of_isAlgebraic_fieldRange (U J).val.toRingHom ((U η).val.toRingHom.comp τ)
    (isAlgebraic_subfield_of_transcendental_mem cv _ hJ _ (fun c => ⟨algebraMap (algebraicClosure K1 Ω) _ (algebraMap K1 _ c), rfl⟩) ⟨I J z, rfl⟩)
    (isAlgebraic_subfield_of_transcendental_mem cv _ hη _ (fun c => ⟨_, b3 c⟩) ⟨I J z, (congrArg Subtype.val (b1 z)).trans (congrArg η (t.commutes z))⟩)
  exact ⟨.ofRingEquiv (f := σ) fun c => (hσ (algebraMap (algebraicClosure K1 Ω) _ (algebraMap K1 _ c))).trans (b3 c),
    fun x => (hσ (I J x)).trans (congrArg Subtype.val (b1 x)), fun c => (hσ (algebraMap _ _ c)).trans (congrArg Subtype.val (b2 c))⟩
end
end ProPGrothendieck.HyperbolicCurves
