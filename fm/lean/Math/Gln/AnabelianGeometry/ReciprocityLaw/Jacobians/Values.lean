import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory AlgebraicGeometry MonObj AbelianCuspForms ProPGrothendieck.FW IsLocalRing

theorem isAlgebraic_quotient_of_trdeg_le_one {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (hR : Algebra.trdeg k R ≤ 1) {I : Ideal R} (hI : I ≠ ⊥) :
    Algebra.IsAlgebraic k (R ⧸ I) := by
  refine ⟨(Ideal.Quotient.mkₐ_surjective k I).forall.2 fun z => ?_⟩
  by_cases hz : IsAlgebraic k z
  · exact hz.algHom _
  have hi : AlgebraicIndependent k fun _ : Unit => z := algebraicIndependent_unique_type_iff.2 hz
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hR)
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨⟨u, hu⟩, hu0, htu⟩ :=
    (hb.isAlgebraic.isAlgebraic t).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ht0)
  obtain ⟨p, rfl⟩ : ∃ p : Polynomial k, Polynomial.aeval z p = u := by
    rwa [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval] at hu
  refine ⟨p, fun hp => hu0 (Subtype.ext (by simp [hp])), ?_⟩
  rw [Polynomial.aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mem_of_dvd htu ht)

theorem nonempty_algHom_of_trdeg_le_one {k R : Type} [Field k] [IsAlgClosed k] [CommRing R]
    [IsDomain R] [Algebra k R] (hR : Algebra.trdeg k R ≤ 1) {I : Ideal R} [I.IsPrime]
    (hI : I ≠ ⊥) : Nonempty (R →ₐ[k] k) :=
  have := isAlgebraic_quotient_of_trdeg_le_one hR hI
  ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k I)⟩

section residue
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_residueMap [IsAlgClosed k] (hF : Fn k F) (V : Pl k F) :
    ∃ r : V.1 →+* k, ∀ c, r ⟨_, V.2.1 c⟩ = c := by
  let _ : Algebra k V.1 := ((algebraMap k F).codRestrict V.1 V.2.1).toAlgebra
  have hV : maximalIdeal V.1 ≠ ⊥ := fun h => V.2.2 <| eq_top_iff.2 fun x _ => by
    obtain ⟨y, rfl⟩ := (IsFractionRing.surjective_iff_isField (R := V.1) (K := F)).2
      (isField_iff_maximalIdeal_eq.2 h) x
    exact y.2
  obtain ⟨r⟩ := nonempty_algHom_of_trdeg_le_one
    ((trdeg_le_of_injective (⟨V.1.subtype, fun _ => rfl⟩ : V.1 →ₐ[k] F)
      Subtype.val_injective).trans hF.2.le) hV
  exact ⟨r, r.commutes⟩

theorem residueMap_eq_iff {V : Pl k F} {r : V.1 →+* k} (hr : ∀ c, r ⟨_, V.2.1 c⟩ = c) (z : V.1)
    (c : k) : r z = c ↔ V.1.valuation (z - algebraMap k F c) < 1 := by
  refine .trans ?_ (V.1.valuation_lt_one_iff (z - ⟨_, V.2.1 c⟩))
  rw [← ker_eq_maximalIdeal r fun c => ⟨_, hr c⟩, RingHom.mem_ker, map_sub, hr, sub_eq_zero]

theorem residueMap_unique {V : Pl k F} {r r' : V.1 →+* k} (hr : ∀ c, r ⟨_, V.2.1 c⟩ = c)
    (hr' : ∀ c, r' ⟨_, V.2.1 c⟩ = c) : r = r' :=
  RingHom.ext fun z => (residueMap_eq_iff hr z _).2 ((residueMap_eq_iff hr' z _).1 rfl)

end residue

variable {K : Type} [Field K] (A : AbelianVariety K)

theorem mapPoint_bijective (R F : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Field F]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F] [IsFractionRing R F] :
    Function.Bijective (mapPoint A (IsScalarTower.toAlgHom K R F)) := by
  have hA := A.isProper
  rw [IsProper.eq_valuativeCriterion] at hA
  refine (Function.bijective_iff_existsUnique _).2 fun x => ?_
  obtain ⟨⟨l⟩, hl⟩ := hA.1.1.1 ⟨R, F, x.left, Spec.map (CommRingCat.ofHom (algebraMap K R)),
    ⟨(Over.w x).trans (Over.w (specHom (IsScalarTower.toAlgHom K R F))).symm⟩⟩
  exact ⟨Over.homMk l.l l.fac_right, Over.OverMorphism.ext l.fac_left, fun z hz =>
    Over.OverMorphism.ext (congrArg (·.l) (hl ⟨z.left, congrArg (·.left) hz, Over.w z⟩))⟩

theorem eq_of_specMap_subtype_comp_eq {F : Type} [Field F] (V : ValuationSubring F)
    {R : CommRingCat} {f g : Spec (.of V) ⟶ Spec R}
    (h : Spec.map (CommRingCat.ofHom V.subtype) ≫ f = Spec.map (CommRingCat.ofHom V.subtype) ≫ g) :
    f = g := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective f
  obtain ⟨g, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  congr 1
  ext x
  exact congrArg (·.hom x) (Spec.map_injective h)

variable {k F : Type} [Field k] [Field F] [Algebra K k] [Algebra k F] [Algebra K F]

theorem exists_valueHom [IsAlgClosed k] [IsScalarTower K k F] (hF : Fn k F) (V : Pl k F) :
    ∃ v : Point A F →* Point A k, ∀ x y, HasValue A V x y ↔ v x = y := by
  obtain ⟨r, hr⟩ := exists_residueMap hF V
  let _ : Algebra K V.1 :=
    (((algebraMap k F).codRestrict V.1 V.2.1).comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K V.1 F := .of_algebraMap_eq (IsScalarTower.algebraMap_apply K k F)
  let e := MulEquiv.ofBijective _ (mapPoint_bijective A V.1 F)
  let ρ : V.1 →ₐ[K] k := ⟨r, fun _ => hr _⟩
  refine ⟨(mapPoint A ρ).comp e.symm.toMonoidHom, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨z, r', hr', hx, hy⟩
    obtain rfl := residueMap_unique hr hr'
    have hz : z ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap K V.1)) := by
      refine eq_of_specMap_subtype_comp_eq V.1 ?_
      rw [← Category.assoc, hx]
      exact (Over.w x).trans (Over.w (specHom (IsScalarTower.toAlgHom K V.1 F))).symm
    have he : e.symm x = Over.homMk z hz := e.symm_apply_eq.2 (Over.OverMorphism.ext hx.symm)
    exact (congrArg (mapPoint A ρ) he).trans (Over.OverMorphism.ext hy)
  · rintro rfl
    exact ⟨(e.symm x).left, r, hr, congrArg (·.left) (e.apply_symm_apply x), rfl⟩

theorem specMap_comp_specMap {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme}
    (g : S →+* T) (f : R →+* S) (z : Spec (.of R) ⟶ X) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) ≫ z =
      Spec.map (CommRingCat.ofHom (g.comp f)) ≫ z := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

theorem hasValue_const [IsAlgClosed k] [IsScalarTower K k F] (hF : Fn k F) (V : Pl k F)
    (y : Point A k) : HasValue A V (mapPoint A (IsScalarTower.toAlgHom K k F) y) y := by
  obtain ⟨r, hr⟩ := exists_residueMap hF V
  let i : k →+* V.1 := (algebraMap k F).codRestrict V.1 V.2.1
  refine ⟨Spec.map (CommRingCat.ofHom i) ≫ y.left, r, hr, specMap_comp_specMap ..,
    (specMap_comp_specMap ..).trans ?_⟩
  rw [show r.comp i = .id k from RingHom.ext hr, CommRingCat.ofHom_id, Spec.map_id]
  exact Category.id_comp _

variable {A} {V : Pl k F} {x : Point A F} {y : Point A k}

theorem HasValue.comp (h : HasValue A V x y) {B : AbelianVariety K} (f : A.X ⟶ B.X) :
    HasValue B V (x ≫ f) (y ≫ f) := by
  obtain ⟨z, r, hr, hx, hy⟩ := h
  exact ⟨z ≫ f.left, r, hr, (Category.assoc ..).symm.trans (hx =≫ f.left),
    (Category.assoc ..).symm.trans (hy =≫ f.left)⟩

theorem HasValue.map [IsAlgClosed k] (h : HasValue A V x y) {L : Type} [Field L] [Algebra k L]
    [Algebra K L] (hL : Fn k L) {e : F →ₐ[K] L} {g : k ≃ₐ[K] k} {W : Pl k L}
    (he : ∀ c, e (algebraMap k F c) = algebraMap k L (g c)) (hV : V.1 = W.1.comap e.toRingHom) :
    HasValue A W (mapPoint A e x) (mapPoint A g.toAlgHom y) := by
  obtain ⟨z, r, hr, hx, hy⟩ := h
  obtain ⟨r', hr'⟩ := exists_residueMap hL W
  let i : V.1 →+* W.1 := e.toRingHom.restrict V.1 W.1 fun _ ht => hV.le ht
  have hg : (g.symm : k →+* k).comp (r'.comp i) = r := residueMap_unique
    (fun c => g.symm_apply_eq.2 ((congrArg r' (Subtype.ext (he c))).trans (hr' (g c)))) hr
  have hi : r'.comp i = (g : k →+* k).comp r :=
    RingHom.ext fun t => g.symm_apply_eq.1 (RingHom.congr_fun hg t)
  refine ⟨Spec.map (CommRingCat.ofHom i) ≫ z, r', hr', ?_, ?_⟩
  · rw [specMap_comp_specMap, show W.1.subtype.comp i = (e : F →+* L).comp V.1.subtype from rfl,
      ← specMap_comp_specMap, hx]
    rfl
  · rw [specMap_comp_specMap, hi, ← specMap_comp_specMap, hy]
    rfl

theorem HasValue.unique [IsAlgClosed k] [IsScalarTower K k F] (hF : Fn k F) {y' : Point A k}
    (h : HasValue A V x y) (h' : HasValue A V x y') : y = y' := by
  obtain ⟨v, hv⟩ := exists_valueHom A hF V
  exact ((hv x y).1 h).symm.trans ((hv x y').1 h')

theorem values : Values := by
  intro K k F _ _ _ _ _ _ _ _ A hF
  exact ⟨exists_valueHom A hF, hasValue_const A hF, fun _ f _ _ _ h => h.comp f,
    fun _ _ _ _ _ hL _ _ _ _ _ _ he hV h => h.map hL he hV⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
