import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.AlgebraicPointsStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.PlacesAndProPQuotient

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
section
variable {K K' Ω Ω' : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K' Ω'] {ι : K →+* K'} {J : Ω →+* Ω'}
  (hJ : ∀ c, J (algebraMap K Ω c) = algebraMap K' Ω' (ι c)) {M : IntermediateField K Ω} {M' : IntermediateField K' Ω'}
include hJ
theorem isAlgebraic_map_constants {z} (o : IsAlgebraic K z) : IsAlgebraic K' (J z) := o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm)
def bcI : algebraicClosure K Ω →+* algebraicClosure K' Ω' :=
  (J.comp (algebraMap _ Ω)).codRestrict _ fun z => mem_algebraicClosure_iff.2 (isAlgebraic_map_constants hJ (mem_algebraicClosure_iff.1 z.2))
theorem constant_extension_eq_adjoin_image (e : M' = adjoin K' (J '' M)) : GeometricFunctionField M' = adjoin (algebraicClosure K' Ω') (J '' GeometricFunctionField M) := by
  refine le_antisymm ?_ (adjoin_le_iff.2 ?_)
  · have v : M' ≤ (adjoin (algebraicClosure K' Ω') (J '' GeometricFunctionField M)).restrictScalars K' := e ▸ adjoin_le_iff.2 (by
      rintro _ ⟨y, hy, rfl⟩
      exact subset_adjoin (algebraicClosure K' Ω') _ ⟨y, (geometricFunctionFieldInclusion M ⟨y, hy⟩).2, rfl⟩)
    exact adjoin_le_iff.2 v
  · rintro _ ⟨y, hy, rfl⟩
    change J y ∈ GeometricFunctionField M'
    induction hy using adjoin_induction with
    | mem y hy => exact subset_adjoin _ _ (e.ge (subset_adjoin _ _ ⟨y, hy, rfl⟩))
    | algebraMap a => exact (GeometricFunctionField M').algebraMap_mem (bcI hJ a)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
theorem restriction_mem_of_mem_baseChange {C C'} (P : Set ℕ) {r : Ge M' →* Ge M}
    (hc : Continuous r) (hs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z))
    (hC : ∀ V, IsPlaceTrivialOnConstants K' V → V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C → V.comap (algebraMap M' _) ∈ C') {u} (hu : u ∈ NuS M' C' P) : r u ∈ NuS M C P := by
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
  · refine h4 (V.comap J) ⟨h, fun x hx => hV.2 _ (isAlgebraic_map_constants hJ hx)⟩ (fun o => n (hC V hV ⟨h, o⟩)) _ fun z hz => ?_
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    exact key z hz
variable [IsAlgClosed Ω] [IsAlgClosed Ω'] [CharZero K] [CharZero K']
theorem restriction_constants_surjective [Algebra.IsAlgebraic M' Ω'] (e : M' = adjoin K' (J '' M)) {x : Ω} (ha : Algebra.IsAlgebraic K⟮x⟯ Ω) (ht : Transcendental K' (J x)) (s : Ge M) :
    ∃ u : Ge M', ∀ z, J (s.1 z) = u.1 (J z) := by
  let k := algebraicClosure K Ω
  let k' := algebraicClosure K' Ω'
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap K' _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed K'
  have : Algebra.IsAlgebraic (GeometricFunctionField M') Ω' := isAlgebraic_intermediateField_of_algebraMap_mem (A := M') _ fun a => (geometricFunctionFieldInclusion M' a).2
  obtain ⟨u, hu⟩ := AbsoluteGenusZero.exists_algEquiv_extending (bcI hJ) J (fun _ => rfl) (GeometricFunctionField M) (GeometricFunctionField M') (constant_extension_eq_adjoin_image hJ e) x (isAlgebraic_intermediateField_of_algebraMap_mem (A := K⟮x⟯) _ fun a =>
    (adjoin_simple_le_iff.2 (mem_adjoin_simple_self k x) : K⟮x⟯ ≤ k⟮x⟯.restrictScalars K) a.2) (ht.extendScalars k') ((geometricGroupEquiv M).symm s)
  exact ⟨geometricGroupEquiv M' u, hu⟩
theorem mem_nu_iff_restrict_mem_nu {p : ℕ} [Fact p.Prime] (i0 : K' →+* PadicAlgCl p) {C C'} (c : Cv M C) (c' : Cv M' C') (e : M' = adjoin K' (J '' M)) (x : M) (ht : Transcendental K' (J x))
    {r : Ge M' →* Ge M} (rc : Continuous r) (rs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z))
    (hC : ∀ V, IsPlaceTrivialOnConstants K' V → (V.comap (algebraMap M' _) ∈ C' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C)) (u) : u ∈ MaxProPUnramifiedKernel M' C' p ↔ r u ∈ MaxProPUnramifiedKernel M C p := by
  classical
  let k := algebraicClosure K Ω
  let k' := algebraicClosure K' Ω'
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap K' _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed K'
  have i : k' →+* PadicAlgCl p :=
    let _ := i0.toAlgebra
    (IsAlgClosed.lift (R := K') (M := PadicAlgCl p) (S := k')).toRingHom
  let ι' : k →+* k' := bcI hJ
  have nu := fun u => restriction_mem_of_mem_baseChange hJ {p} rc rs hr (fun V o => (hC V o).2) (u := u)
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out]
  refine ⟨nu u, fun hu => Subgroup.mem_sInf.2 fun N hN => ?_⟩
  have := c.2.2.2.1
  have := c'.2.2.2.1
  obtain ⟨⟨n, hn⟩, hb, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison p K Ω M C c
  obtain ⟨-, -, -, -, -, S', -, -, -, hS', -⟩ := geometricGroup_comparison p K' Ω' M' C' c'
  have h1 := (HyperbolicCurves.trdeg_eq_of_isAlgebraic_intermediateField M).trans c.2.1
  rw [← trdeg_add_eq K k, trdeg_eq_zero, zero_add, HyperbolicCurves.trdeg_eq_of_isAlgebraic_intermediateField (GeometricFunctionField M)] at h1
  have ha := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one h1 (geometricFunctionFieldInclusion M x) fun o => Transcendental.extendScalars k (mt (isAlgebraic_map_constants hJ) ht) (IntermediateField.isAlgebraic_iff.1 o)
  obtain ⟨j, cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι' (J.comp (algebraMap (GeometricFunctionField M) Ω)) (fun _ => rfl) (GeometricFunctionField M') (by rw [constant_extension_eq_adjoin_image hJ e, Set.image_eq_range]; rfl) (geometricFunctionFieldInclusion M x) ha (ht.extendScalars k')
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
  have : Finite (Ge M' ⧸ N) := N.quotient_finite_of_isOpen hN.2.1
  have : DiscreteTopology (Ge M' ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  obtain ⟨-, a⟩ := HyperbolicCurves.card_unramified_continuous_homs_eq_homCount (G := Ge M' ⧸ N) c ⟨i.comp ι'⟩ hn hS hN.2.2.1
  obtain ⟨_, b⟩ := HyperbolicCurves.card_unramified_continuous_homs_eq_homCount (G := Ge M' ⧸ N) c' ⟨i⟩ (constantExtension_genus k k' ι' _ _ j cx n hn) hS' hN.2.2.1
  obtain ⟨t, ht⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun t => ⟨t.1.comp r, t.2.1.comp rc, fun u o => t.2.2 (nu u o)⟩)
    (fun t t' o => Subtype.ext ((MonoidHom.cancel_right rs).1 (congrArg Subtype.val o)))
    (b.trans_le ((HyperbolicCurves.homCount_mono _ n ((Finset.card_le_card le).trans Finset.card_image_le)).trans_eq a.symm))).2
    ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk, fun δ o => (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 o N hN)⟩
  exact (QuotientGroup.eq_one_iff u).1 ((DFunLike.congr_fun (congrArg Subtype.val ht) u).symm.trans (t.2.2 hu))
end
theorem valuation_ne_one_iff_notMem_or_inv_notMem {L : Type} [Field L] (W : ValuationSubring L) {f : L} (f0 : f ≠ 0) : W.valuation f ≠ 1 ↔ f ∉ W ∨ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 f0)), not_le, not_le, ne_iff_lt_or_gt, or_comm]
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω}
theorem maxProPUnramifiedKernel_valuation_ne_one_eq (p : ℕ) [Fact p.Prime] {f : M} (f0 : f ≠ 0) : MaxProPUnramifiedKernel M {W | W.valuation f ≠ 1} p = MaxProPUnramifiedKernel M {W | (∀ c, algebraMap K M c ∈ W) ∧ (f ∉ W ∨ f⁻¹ ∉ W)} p :=
  congrArg sInf (Set.ext fun _ => and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun V hV => imp_congr_left (not_congr
    ((valuation_ne_one_iff_notMem_or_inv_notMem _ f0).trans (and_iff_right fun c => hV.2 _ (isAlgebraic_algebraMap c)).symm))))))
theorem cv_zeros_poles_of_cv_empty [CharZero K] [IsAlgClosed Ω] (c : Cv M ∅) (f : M) : Cv M {W | (∀ c, algebraMap K M c ∈ W) ∧ (f ∉ W ∨ f⁻¹ ∉ W)} := by
  have := c.2.2.2.1
  have b : ∀ f : M, {W : ValuationSubring M | (∀ c, algebraMap K M c ∈ W) ∧ f ∉ W}.Finite := fun f => by
    by_cases o : IsAlgebraic K f.1
    · obtain ⟨d, rfl⟩ := mem_bot.1 (c.2.2.1.le (mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 o)))
      exact Set.finite_empty.subset fun W ⟨a, b⟩ => b (a d)
    · exact NodalFibres.finite_poles_of_nonconstant ((HyperbolicCurves.trdeg_eq_of_isAlgebraic_intermediateField M).trans c.2.1) c.1 f o
  exact ⟨c.1, c.2.1, c.2.2.1, this, ((b f).union (b f⁻¹)).subset fun W ⟨a, b⟩ => b.imp (⟨a, ·⟩) (⟨a, ·⟩)⟩
end
theorem mem_maxProPUnramifiedKernel_iff_restrict (p : ℕ) [Fact p.Prime] {K k Ω F : Type} [Field K] [CharZero K] [Field k] [CharZero k] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field F] [Algebra k F] [IsAlgClosed F]
    {ι : K →+* k} (t : Ω) (θ : Ω →+* F) (hJ : ∀ c, θ (algebraMap K Ω c) = algebraMap k F (ι c)) (i0 : k →+* PadicAlgCl p) (n : Transcendental k (θ t))
    [a : Algebra.IsAlgebraic K⟮t⟯ Ω] [Algebra.IsAlgebraic k⟮θ t⟯ F] : ∃ r : (F ≃ₐ[k⟮θ t⟯] F) →* (Ω ≃ₐ[K⟮t⟯] Ω), Continuous r ∧ (∀ γ z, θ (r γ z) = γ (θ z)) ∧ (Ge k⟮θ t⟯).map r = Ge K⟮t⟯ ∧
    ∀ (f : K⟮t⟯) (f' : k⟮θ t⟯) (s : Ge k⟮θ t⟯) (s' : Ge K⟮t⟯), θ f = f' → f ≠ 0 → r s = s' → (s ∈ MaxProPUnramifiedKernel _ {W | W.valuation f' ≠ 1} p ↔ s' ∈ MaxProPUnramifiedKernel _ {W | W.valuation f ≠ 1} p) := by
  have e := G.adjoin_map_eq_adjoin_image hJ t
  obtain ⟨r, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom ((θ.comp (algebraMap K⟮t⟯ Ω)).codRestrict k⟮θ t⟯ fun z => e.ge (subset_adjoin _ _ ⟨z, z.2, rfl⟩)) θ fun _ => rfl
  have g : ∀ s : Ge k⟮θ t⟯, r s.1 ∈ Ge K⟮t⟯ := fun s => (_root_.mem_fixingSubgroup_iff _).2 fun z o =>
    θ.injective ((hr _ z).trans ((_root_.mem_fixingSubgroup_iff _).1 s.2 _ (isAlgebraic_map_constants hJ o)))
  let ρ : Ge k⟮θ t⟯ →* Ge K⟮t⟯ := (r.comp (Ge _).subtype).codRestrict _ g
  have rs : Function.Surjective ρ := fun s => let ⟨u, hu⟩ := restriction_constants_surjective hJ e a n s
    ⟨u, Subtype.ext (AlgEquiv.ext fun z => θ.injective ((hr u z).trans (hu z).symm))⟩
  refine ⟨r, hc, hr, le_antisymm (by rintro _ ⟨s, m, rfl⟩; exact g ⟨s, m⟩) fun s m => let ⟨u, hu⟩ := rs ⟨s, m⟩; ⟨u.1, u.2, congrArg Subtype.val hu⟩,
    fun f f' s s' ef f0 es => ?_⟩
  have f1 : f' ≠ 0 := fun o => f0 (Subtype.ext (θ.injective (by rw [ef, o]; simp)))
  rw [maxProPUnramifiedKernel_valuation_ne_one_eq p f0, maxProPUnramifiedKernel_valuation_ne_one_eq p f1, ← show ρ s = s' from Subtype.ext es]
  refine mem_nu_iff_restrict_mem_nu hJ i0 (cv_zeros_poles_of_cv_empty (FinitelyGeneratedFields.Cv_adjoin_of_transcendental t (mt (isAlgebraic_map_constants hJ) n)) f) (cv_zeros_poles_of_cv_empty (FinitelyGeneratedFields.Cv_adjoin_of_transcendental _ n) f') e (AdjoinSimple.gen K t) n
    ((hc.comp continuous_subtype_val).subtype_mk _) rs (fun u z => hr u.1 z) (fun V hV => ?_) s
  have w : (f'.1 ∉ V ∨ f'.1⁻¹ ∉ V) ↔ (θ f.1 ∉ V ∨ θ f.1⁻¹ ∉ V) := by rw [map_inv₀, ef]
  refine ⟨fun o => ⟨fun b => ?_, fun c => hV.2 _ (isAlgebraic_map_constants hJ (isAlgebraic_algebraMap c)), w.1 o.2⟩, fun o => ⟨fun c => hV.2 _ (isAlgebraic_algebraMap c), w.2 o.2.2⟩⟩
  have ht : ∀ z, θ z ∈ V := fun z => (b ▸ ValuationSubring.mem_top z : z ∈ V.comap θ)
  exact (w.1 o.2).elim (· (ht _)) (· (ht _))
theorem baseChangeOfConstants_holds (p : ℕ) [Fact p.Prime] : BaseChangeOfConstants₂ p := by
  rintro k Ω F _ _ _ _ _ _ _ t _ θ ⟨i0⟩ rfl n _ _
  have : CharZero k := i0.charZero
  exact mem_maxProPUnramifiedKernel_iff_restrict p t θ (ι := Rat.castHom k) (RingHom.congr_fun (RingHom.ext_rat (θ.comp (algebraMap ℚ Ω)) ((algebraMap k F).comp (Rat.castHom k)))) i0 n
end ProPGrothendieck.FourPuncturedLine.Z
