import Gln.AnabelianGeometry.SectionConjecture.Statement.FunctionFields
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.ConjugateValuationRings

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

def Carries (g : E ≃ₐ[F] E) (w w' : ValuationSubring E) : Prop := ∀ x, g x ∈ w' ↔ x ∈ w

def push (g : E ≃ₐ[F] E) (w : ValuationSubring E) : ValuationSubring E := w.comap (g.symm : E →+* E)

theorem carries_push (g : E ≃ₐ[F] E) (w : ValuationSubring E) : Carries g w (push g w) := fun x => by simp [push]

theorem Carries.eq {g : E ≃ₐ[F] E} {w w' w'' : ValuationSubring E} (h : Carries g w w') (h' : Carries g w w'') : w' = w'' := by
  ext x
  obtain ⟨x, rfl⟩ := g.surjective x
  rw [h, h']

theorem Carries.isPlace {g : E ≃ₐ[F] E} {w w' : ValuationSubring E} (h : Carries g w w') (hw : IsPlace k w) : IsPlace k w' :=
  ⟨fun e => hw.ne (eq_top_iff.2 fun x _ => (h x).1 (e ▸ ValuationSubring.mem_top _)), fun a => by
    have := (h _).2 (hw.mem a)
    rwa [IsScalarTower.algebraMap_apply k F E, g.commutes, ← IsScalarTower.algebraMap_apply] at this⟩

def Carries.hom {g : E ≃ₐ[F] E} {w w' : ValuationSubring E} (h : Carries g w w') : w →+* w' :=
  ((g : E →+* E).comp w.subtype).codRestrict w' fun x => (h x).2 x.2

@[simp] theorem Carries.coe_hom {g : E ≃ₐ[F] E} {w w' : ValuationSubring E} (h : Carries g w w') (x : w) :
    (h.hom x : E) = g x := rfl

theorem IsPlace.mem_of_isAlgebraic {w : ValuationSubring E} (hw : IsPlace k w) {a : E} (ha : IsAlgebraic k a) : a ∈ w := by
  let : Algebra k w := ((algebraMap k E).codRestrict w hw.mem).toAlgebra
  have : IsScalarTower k w E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (ha.isIntegral.tower_top (A := w))
  exact y.2

theorem IsPlace.ι_mem {w : ValuationSubring E} (hw : IsPlace k w) (ι : AlgebraicClosure k →ₐ[k] E) (a : AlgebraicClosure k) :
    ι a ∈ w := hw.mem_of_isAlgebraic ((Algebra.IsAlgebraic.isAlgebraic a).algHom ι)

theorem isPlace_comap_iff [Algebra.IsAlgebraic F E] (w : ValuationSubring E) :
    IsPlace k (w.comap (algebraMap F E)) ↔ IsPlace k w := by
  refine ⟨fun h => ⟨fun e => h.ne (eq_top_iff.2 fun x _ => by rw [e]; exact ValuationSubring.mem_top _), fun a => ?_⟩,
    fun h => ⟨fun e => h.ne (eq_top_iff.2 fun x _ => ?_), fun a => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply k F E]
    exact h.mem a
  · exact IsPlace.mem_of_isAlgebraic (k := F) ⟨h.ne, fun a => show a ∈ w.comap (algebraMap F E) from
      e ▸ ValuationSubring.mem_top _⟩ (Algebra.IsAlgebraic.isAlgebraic x)
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact h.mem a

theorem exists_comap_eq (v : ValuationSubring F) : ∃ w : ValuationSubring E, w.comap (algebraMap F E) = v := by
  obtain ⟨w, h, hl⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap F E).comp v.subtype)
  refine ⟨w, SetLike.ext fun x => ⟨fun hx => by_contra fun hx' => ?_, fun hx => h ⟨x, hx⟩⟩⟩
  have hi := (v.mem_or_inv_mem x).resolve_left hx'
  have h0 : x ≠ 0 := fun h0 => hx' (h0 ▸ v.zero_mem)
  refine inv_not_isUnit hx' hi (hl.1 _ (IsUnit.of_mul_eq_one ⟨algebraMap F E x, hx⟩ (Subtype.ext ?_)))
  change algebraMap F E x⁻¹ * algebraMap F E x = 1
  rw [← map_mul, inv_mul_cancel₀ h0, map_one]

theorem exists_carries [Normal F E] {w w' : ValuationSubring E}
    (h : w.comap (algebraMap F E) = w'.comap (algebraMap F E)) : ∃ g : E ≃ₐ[F] E, Carries g w w' :=
  exists_conj fun a => SetLike.ext_iff.1 h a

theorem exists_constantProjection (ι : AlgebraicClosure k →ₐ[k] E) :
    ∃ p : (E ≃ₐ[F] E) →ₜ* (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k), ∀ g a, ι (p g a) = g (ι a) := by
  let := (ι : AlgebraicClosure k →+* E).toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) E := .of_algebraMap_eq fun a => (ι.commutes a).symm
  let p := IntermediateField.restrictRestrictAlgEquivMapHom k (AlgebraicClosure k) F E
  have hp (g a) : ι (p g a) = g (ι a) := AlgEquiv.restrictNormal_commutes (g.restrictScalars k) (AlgebraicClosure k) a
  refine ⟨⟨p, continuous_of_continuousAt_one p (continuousAt_def.2 fun N hN => ?_)⟩, hp⟩
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨l, _, hl⟩ := hN
  let b := Module.finBasis k l
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨IntermediateField.adjoin F (Set.range fun i => ι (b i)), IntermediateField.finiteDimensional_adjoin ?_,
    fun g hg => hl ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (b i : AlgebraicClosure k)).algHom ι).isIntegral.tower_top
  · have : ((p g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k).comp l.val).toLinearMap = l.val.toLinearMap :=
      b.ext fun i => ι.injective ((hp g _).trans (hg ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩))
    exact fun x => congr($this x)

variable (F) in
def pr (ι : AlgebraicClosure k →ₐ[k] E) : (E ≃ₐ[F] E) →ₜ* (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) := (exists_constantProjection ι).choose

theorem ι_pr (ι : AlgebraicClosure k →ₐ[k] E) (g : E ≃ₐ[F] E) (a : AlgebraicClosure k) : ι (pr F ι g a) = g (ι a) :=
  (exists_constantProjection ι).choose_spec g a

theorem constantProjection_eq_iff (ι : AlgebraicClosure k →ₐ[k] E) (g : E ≃ₐ[F] E) (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    pr F ι g = σ ↔ ∀ a, g (ι a) = ι (σ a) :=
  ⟨fun h a => by rw [← h, ι_pr], fun h => AlgEquiv.ext fun a => ι.injective ((ι_pr ι g a).trans (h a))⟩

theorem constantProjection_surjective [CharZero k] [Normal F E] (hF : IsCurve k F) (ι : AlgebraicClosure k →ₐ[k] E) :
    Function.Surjective (pr F ι) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsGalois F E := {}
  have : IsGalois k (AlgebraicClosure k) := {}
  let H : ClosedSubgroup (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :=
    ⟨(pr F ι).toMonoidHom.range, (isCompact_range (pr F ι).continuous).isClosed⟩
  have h1 : IntermediateField.fixedField H.1 = ⊥ := eq_bot_iff.2 fun a ha => by
    obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (ι a)).2 fun g =>
      (ι_pr ι g a).symm.trans (congrArg ι (ha ⟨_, g, rfl⟩))
    obtain ⟨c, rfl⟩ := hF.const b ((isAlgebraic_algebraMap_iff (algebraMap F E).injective).1
      (hb ▸ (Algebra.IsAlgebraic.isAlgebraic a).algHom ι))
    exact ⟨c, ι.injective ((ι.commutes c).trans ((IsScalarTower.algebraMap_apply k F E c).trans hb))⟩
  have h2 := InfiniteGalois.fixingSubgroup_fixedField H
  rw [h1, IntermediateField.fixingSubgroup_bot] at h2
  exact MonoidHom.range_eq_top.1 h2.symm

theorem exists_carries_constantProjection_eq_one [Normal F E] (ι : AlgebraicClosure k →ₐ[k] E) {w w' : ValuationSubring E}
    (h : ∀ x ∈ IntermediateField.adjoin F (Set.range ι), x ∈ w ↔ x ∈ w') :
    ∃ g : E ≃ₐ[F] E, pr F ι g = 1 ∧ Carries g w w' := by
  have : Normal (IntermediateField.adjoin F (Set.range ι)) E := Normal.tower_top_of_normal F _ E
  obtain ⟨g, hg⟩ := exists_conj (F := IntermediateField.adjoin F (Set.range ι)) fun a => h a a.2
  exact ⟨g.restrictScalars F, (constantProjection_eq_iff ι _ _).2 fun a => g.commutes ⟨ι a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩, hg⟩

theorem IsCurve.isAlgebraic_adjoin [Algebra.IsAlgebraic F E] (hF : IsCurve k F) {x : E} (hx : Transcendental k x) :
    Algebra.IsAlgebraic k⟮x⟯ E := by
  obtain ⟨t, ht, hfin⟩ := hF.finite
  have h1 : IsTranscendenceBasis k ![t] := by
    rw [(algebraicIndependent_iff_transcendental.2 ht).isTranscendenceBasis_iff_isAlgebraic,
      ← IntermediateField.isAlgebraic_adjoin_iff_top]
    have : Set.range ![t] = {t} := by simp
    rw [this]
    infer_instance
  have h2 := h1.algebraMap_comp (A := E)
  have h3 : IsTranscendenceBasis k ![x] :=
    (algebraicIndependent_iff_transcendental.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite h2.cardinalMk_eq_trdeg.ge
  have h4 := h3.isAlgebraic_field
  have : Set.range ![x] = {x} := by simp
  rwa [this] at h4

theorem IsPlace.aeval_mem {w : ValuationSubring E} (hw : IsPlace k w) {x : E} (hx : x ∈ w) (p : Polynomial k) :
    Polynomial.aeval x p ∈ w := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hw.mem _) (pow_mem hx _)

theorem exists_poly_mem_nonunits [Algebra.IsAlgebraic F E] (hF : IsCurve k F) {w : ValuationSubring E} (hw : IsPlace k w)
    {x : E} (hx : x ∈ w) : ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval x p ∈ w.nonunits := by
  by_contra! h
  have ht : Transcendental k x := fun ⟨p, hp, e⟩ => h p hp (e ▸ zero_mem _)
  have := hF.isAlgebraic_adjoin ht
  have hw' : IsPlace k⟮x⟯ w := by
    refine ⟨hw.ne, fun a => ?_⟩
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff k a.1).1 a.2
    change a.1 ∈ w
    rw [e, div_eq_mul_inv]
    refine mul_mem (hw.aeval_mem hx r) ?_
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · by_contra hn
      exact h s hs (w.mem_nonunits_iff_or.2 (Or.inr hn))
  exact hw.ne (top_unique fun y _ => hw'.mem_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic y))

theorem exists_red [Algebra.IsAlgebraic F E] (hF : IsCurve k F) (ι : AlgebraicClosure k →ₐ[k] E) {w : ValuationSubring E}
    (hw : IsPlace k w) : ∃ φ : w →+* AlgebraicClosure k, ∀ (x : w) a, φ x = a ↔ (x : E) - ι a ∈ w.nonunits := by
  let i : AlgebraicClosure k →+* w := (ι : AlgebraicClosure k →+* E).codRestrict w (hw.ι_mem ι)
  let j : AlgebraicClosure k →+* IsLocalRing.ResidueField w := (IsLocalRing.residue w).comp i
  have hj : Function.Bijective j := by
    let := j.toAlgebra
    have : Algebra.IsAlgebraic (AlgebraicClosure k) (IsLocalRing.ResidueField w) := by
      refine ⟨fun y => ?_⟩
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨p, hp, e⟩ := exists_poly_mem_nonunits hF hw x.2
      refine ⟨p.map (algebraMap k _), Polynomial.map_ne_zero hp, ?_⟩
      rw [Polynomial.aeval_def]
      change Polynomial.eval₂ ((IsLocalRing.residue w).comp i) _ _ = 0
      rw [← Polynomial.hom_eval₂, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
      convert e
      change w.subtype _ = _
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, Polynomial.aeval_def]
      congr 1
      exact RingHom.ext ι.commutes
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicClosure k) (K := IsLocalRing.ResidueField w)
  let e := RingEquiv.ofBijective j hj
  refine ⟨(e.symm : _ →+* _).comp (IsLocalRing.residue w), fun x a => ?_⟩
  change e.symm _ = a ↔ ((x - i a : w) : E) ∈ _
  rw [RingEquiv.symm_apply_eq, ValuationSubring.coe_mem_nonunits_iff, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  rfl

theorem Carries.nonunits {g : E ≃ₐ[F] E} {w w' : ValuationSubring E} (h : Carries g w w') (x : E) :
    g x ∈ w'.nonunits ↔ x ∈ w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

def red [Algebra.IsAlgebraic F E] (hF : IsCurve k F) (ι : AlgebraicClosure k →ₐ[k] E) {w : ValuationSubring E}
    (hw : IsPlace k w) : w →+* AlgebraicClosure k := (exists_red hF ι hw).choose

section red
variable [Algebra.IsAlgebraic F E] (hF : IsCurve k F) (ι : AlgebraicClosure k →ₐ[k] E) {w w' : ValuationSubring E}

theorem red_eq_iff (hw : IsPlace k w) (x : w) (a : AlgebraicClosure k) : red hF ι hw x = a ↔ (x : E) - ι a ∈ w.nonunits :=
  (exists_red hF ι hw).choose_spec x a

theorem red_ι (hw : IsPlace k w) (a : AlgebraicClosure k) : red hF ι hw ⟨ι a, hw.ι_mem ι a⟩ = a :=
  (red_eq_iff hF ι hw _ _).2 (by simp)

theorem red_eq_zero_iff (hw : IsPlace k w) (x : w) : red hF ι hw x = 0 ↔ (x : E) ∈ w.nonunits := by
  rw [red_eq_iff, map_zero, sub_zero]

theorem red_algebraMap (hw : IsPlace k w) (a : k) : red hF ι hw ⟨algebraMap k E a, hw.mem a⟩ = algebraMap k _ a :=
  (red_eq_iff hF ι hw _ _).2 (by simp)

instance isLocalHom_red (hw : IsPlace k w) : IsLocalHom (red hF ι hw) :=
  ⟨fun x hx => by
    by_contra h
    exact hx.ne_zero ((red_eq_zero_iff hF ι hw x).2 (ValuationSubring.coe_mem_nonunits_iff.2 h))⟩

theorem red_carries (hw : IsPlace k w) (hw' : IsPlace k w') {g : E ≃ₐ[F] E} (h : Carries g w w') (x : w) :
    red hF ι hw' (h.hom x) = pr F ι g (red hF ι hw x) := by
  rw [red_eq_iff, ι_pr, Carries.coe_hom, ← map_sub, h.nonunits, ← red_eq_iff hF ι hw]

theorem exists_algEquiv_of_ker {A : Type} [CommRing A] [Algebra k A] (ψ ψ' : A →ₐ[k] AlgebraicClosure k)
    (h : ∀ a, ψ a = 0 → ψ' a = 0) : ∃ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, ∀ a, σ (ψ a) = ψ' a := by
  let M : IntermediateField k (AlgebraicClosure k) := ψ.range.toIntermediateField' (Subalgebra.isField_of_algebraic _)
  have hs : Function.Surjective (ψ.rangeRestrict) := ψ.rangeRestrict_surjective
  let χ : ψ.range →ₐ[k] AlgebraicClosure k :=
    AlgHom.liftOfSurjective ψ.rangeRestrict hs ψ' fun a ha => h a (congrArg Subtype.val (show ψ.rangeRestrict a = 0 from ha))
  let χ' : M →ₐ[k] AlgebraicClosure k := χ
  let τ := χ'.liftNormal (AlgebraicClosure k)
  refine ⟨AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ), fun a => ?_⟩
  have := χ'.liftNormal_commutes (AlgebraicClosure k) (ψ.rangeRestrict a)
  have h2 : χ (ψ.rangeRestrict a) = ψ' a := AlgHom.liftOfSurjective_apply ..
  exact this.trans h2

theorem exists_place_red [CharZero k] [Normal F E] {A : Type} [CommRing A] [Algebra k A] [Algebra A F] [IsScalarTower k A F]
    [IsFractionRing A F] (ψ : A →ₐ[k] AlgebraicClosure k) :
    ∃ (w : ValuationSubring E) (hw : IsPlace k w) (hA : ∀ a : A, algebraMap F E (algebraMap A F a) ∈ w),
      ∀ a, red hF ι hw ⟨_, hA a⟩ = ψ a := by
  let f : A →+* E := (algebraMap F E).comp (algebraMap A F)
  have hf : Function.Injective f := (algebraMap F E).injective.comp (IsFractionRing.injective A F)
  let e : A ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf congr(($h).1), f.rangeRestrict_surjective⟩
  obtain ⟨v, hv, hv'⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker ((ψ : A →+* AlgebraicClosure k).comp e.symm.toRingHom)) (RingHom.ker_ne_top _)
  have hA (a : A) : f a ∈ v := hv ⟨a, rfl⟩
  have hker (a : A) (ha : ψ a = 0) : f a ∈ v.nonunits := hv' ⟨e a, by simpa using ha, rfl⟩
  have hk (a : k) : f (algebraMap k A a) = algebraMap k E a := by
    simp only [f, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have hp : IsPlace k v := by
    refine ⟨?_, fun a => hk a ▸ hA _⟩
    rintro rfl
    have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a ha => by
      have := (ValuationSubring.mem_nonunits_iff_or _).1 (hker a ha)
      exact hf (by simpa using this)
    obtain ⟨t, ht, -⟩ := hF.finite
    let χ : F →ₐ[k] AlgebraicClosure k := IsFractionRing.liftAlgHom hψ
    exact ht ((isAlgebraic_algHom_iff χ χ.injective).1 (Algebra.IsAlgebraic.isAlgebraic _))
  let ψ' : A →ₐ[k] AlgebraicClosure k :=
    { (red hF ι hp).comp (f.codRestrict v hA) with
      commutes' := fun a => by
        rw [← red_algebraMap hF ι hp a]
        exact congrArg (red hF ι hp) (Subtype.ext (hk a)) }
  obtain ⟨σ, hσ⟩ := exists_algEquiv_of_ker ψ ψ' fun a ha => (red_eq_zero_iff hF ι hp _).2 (hker a ha)
  obtain ⟨g, hg⟩ := constantProjection_surjective hF ι σ.symm
  have hc := carries_push g v
  have hA' (a : A) : algebraMap F E (algebraMap A F a) ∈ push g v := by
    rw [← g.commutes, hc]; exact hA a
  refine ⟨push g v, hc.isPlace hp, hA', fun a => ?_⟩
  have := red_carries hF ι hp (hc.isPlace hp) hc ⟨_, hA a⟩
  rw [hg] at this
  rw [← σ.symm_apply_apply (ψ a), hσ]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) this
  exact (g.commutes _).symm

theorem red_mem_range [CharZero k] (hw : IsPlace k w) (h : ∀ σ, ∃ g : E ≃ₐ[F] E, pr F ι g = σ ∧ Carries g w w)
    (x : F) (hx : algebraMap F E x ∈ w) : red hF ι hw ⟨_, hx⟩ ∈ (algebraMap k (AlgebraicClosure k)).range := by
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_
  obtain ⟨g, rfl, hg⟩ := h σ
  rw [← red_carries hF ι hw hw hg]
  exact congrArg _ (Subtype.ext (g.commutes _))
end red

variable (k F) in
theorem mem_unr_iff (S : Set (ValuationSubring F)) (x : AlgebraicClosure F) : x ∈ unr k F S ↔
    ∀ (w : ValuationSubring (AlgebraicClosure F)) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      IsPlace k w → w.comap (algebraMap F _) ∉ S → Inertial w σ → σ x = x := by
  rw [unr, IntermediateField.mem_fixedField_iff]
  refine ⟨fun h w σ h1 h2 h3 => h σ (Subgroup.subset_closure ⟨w, h1, h2, h3⟩), fun h σ hσ => ?_⟩
  refine (Subgroup.closure_le (MulAction.stabilizer _ x)).2 ?_ hσ
  rintro τ ⟨w, h1, h2, h3⟩
  exact h w τ h1 h2 h3

instance normal_unr (S : Set (ValuationSubring F)) : Normal F (unr k F S) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 ?_
  rintro τ _ ⟨x, hx, rfl⟩
  refine (mem_unr_iff k F S _).2 fun w σ h1 h2 h3 => ?_
  have hc : ∀ y, y ∈ push τ.symm w ↔ τ y ∈ w := fun _ => Iff.rfl
  have := (mem_unr_iff k F S _).1 hx (push τ.symm w) (τ⁻¹ * σ * τ) ((carries_push _ _).isPlace h1) (by
    convert h2 using 2
    ext a
    rw [ValuationSubring.mem_comap, hc, τ.commutes, ValuationSubring.mem_comap]) ⟨fun y => by
      rw [hc, hc, ← h3.1 (τ y)]
      simp, fun y hy => by
      have := h3.2 (τ y) hy
      rw [ValuationSubring.mem_nonunits_iff_or] at this ⊢
      rw [hc, ← map_eq_zero_iff τ τ.injective]
      simpa using this⟩
  simpa [AlgEquiv.symm_apply_eq] using this

instance isGalois_unr [CharZero k] (S : Set (ValuationSubring F)) : IsGalois F (unr k F S) :=
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  {}

theorem mem_unr_of_isAlgebraic (S : Set (ValuationSubring F)) {x : AlgebraicClosure F} (hx : IsAlgebraic k x) :
    x ∈ unr k F S := by
  refine (mem_unr_iff k F S _).2 fun w σ h1 _ h3 => sub_eq_zero.1 ?_
  have := h3.2 x (h1.mem_of_isAlgebraic hx)
  rw [ValuationSubring.mem_nonunits_iff_or] at this
  exact this.resolve_right fun h => h (h1.mem_of_isAlgebraic
    (((hx.algHom (σ.restrictScalars k : AlgebraicClosure F →ₐ[k] AlgebraicClosure F)).sub hx).inv))

instance nonempty_ι (S : Set (ValuationSubring F)) : Nonempty (AlgebraicClosure k →ₐ[k] unr k F S) := by
  let j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F := IsAlgClosed.lift
  exact ⟨{ (j : AlgebraicClosure k →+* AlgebraicClosure F).codRestrict (unr k F S) fun a =>
    mem_unr_of_isAlgebraic S ((Algebra.IsAlgebraic.isAlgebraic a).algHom j) with
    commutes' := fun a => Subtype.ext (j.commutes a) }⟩

end SectionsAndComplements.FunctionField₂
