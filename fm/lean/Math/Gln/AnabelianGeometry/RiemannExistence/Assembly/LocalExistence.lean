import Gln.AnabelianGeometry.RiemannExistence.IntermediateStatements

noncomputable section

namespace NonPolarizableAndCovers

namespace B1

theorem discr_unit {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {P : Polynomial R} (h : P.Monic) (u : IsUnit (f P.discr)) :
    IsUnit (P.map f).discr := by
  nontriviality S
  have := f.domain_nontrivial
  rcases Nat.eq_zero_or_pos P.natDegree with e | e
  · rw [h.natDegree_eq_zero.1 e, Polynomial.map_one, ← Polynomial.C_1, Polynomial.discr_C]
    exact isUnit_one
  have d := h.natDegree_map f
  have a := Polynomial.resultant_deriv (f := P.map f) (Polynomial.natDegree_pos_iff_degree_pos.1 (d ▸ e))
  rw [Polynomial.derivative_map, Polynomial.resultant_map_map, d, Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.1 e),
    h.leadingCoeff, (h.map f).leadingCoeff, mul_one, mul_one, map_mul, map_pow, map_neg, map_one] at a
  exact (isUnit_one.neg.pow _).mul_left_cancel a ▸ u

theorem restr (H : RiemannExistenceDef3) {A : Type} (A' : Type) [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] [Algebra A A'] [IsScalarTower ℂ A A']
    (g : A) [IsLocalization.Away g A'] {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)) (hp : IsCoveringMap p) (hf : ∀ x, Finite (p ⁻¹' {x})) :
    ∃ p' : C({y : Y // (p y).hom g ≠ 0}, Pts A'), IsCoveringMap p' ∧ (∀ x, Finite (p' ⁻¹' {x})) ∧ ∀ y, p y.1 = Pts.res (p' y) := by
  obtain ⟨e, he⟩ := H (A' := A') g
  have c := (hp.restrictPreimage {φ | φ.hom g ≠ 0}).homeomorph_comp e.symm
  have k : ∀ y : {y : Y // (p y).hom g ≠ 0}, p y.1 = Pts.res (e.symm ⟨p y.1, y.2⟩) := fun y => by rw [← he, e.apply_symm_apply]
  refine ⟨⟨_, c.continuous⟩, c, fun x => ?_, k⟩
  have := hf (Pts.res x)
  exact Finite.of_injective (fun y => (⟨y.1.1, (k y.1).trans (congrArg Pts.res y.2)⟩ : p ⁻¹' {Pts.res x}))
    fun y y' a => Subtype.ext (Subtype.ext (Subtype.mk.inj a))

theorem core (loc : LOC) (comp : FiniteEtaleDef2) (tow : TOW) (prim : PrimitiveElementAway) (br : BR) (bri : FiniteEtaleDef1) (a7 : A7P) (f1 : F1r) (f34 : CoprimePairSeparatesFibres) (fel : RiemannExistenceDef1)
    (ptl : RiemannExistenceDef3) (sml : RiemannExistenceDef4) {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra (Localization.Away h) B] [IsScalarTower ℂ (Localization.Away h) B] (et : Algebra.Etale (Localization.Away h) B)
    (fi : Module.Finite (Localization.Away h) B) {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts B)) (hp : IsCoveringMap p)
    (hf : ∀ x, Finite (p ⁻¹' {x})) (x : Pts B) : ∃ β : B, x.hom β ≠ 0 ∧ LocalRiemannExistence p β := by
  have := sml h
  have : Algebra.FiniteType ℂ B := .trans (S := Localization.Away h) inferInstance inferInstance
  obtain ⟨c1, c2⟩ := comp et fi p hp hf
  let q : C(Y, Pts (Localization.Away h)) := ⟨fun y => Pts.res (p y), Pts.continuous_res.comp p.continuous⟩
  obtain ⟨E, hE⟩ := br h hh
  have ev : ∀ (φ : Pts (Localization.Away h)) (g : MvPolynomial (Fin n) ℂ),
      MvPolynomial.eval (E φ : Fin n → ℂ) g = φ.hom (algebraMap _ (Localization.Away h) g) := fun φ g =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext (f := MvPolynomial.eval (E φ : Fin n → ℂ))
      (g := φ.hom.toRingHom.comp (algebraMap _ (Localization.Away h)))
      (fun r => (MvPolynomial.eval_C r).trans (φ.hom.commutes r).symm) fun i => (MvPolynomial.eval_X i).trans (hE φ i)) g
  have d1 : IsCoveringMap fun y => E (q y) := c1.homeomorph_comp E
  have d2 : ∀ w, ((fun y => E (q y)) ⁻¹' {w}).Finite := fun w => (Set.toFinite ((fun y => (Pts.res (p y) : Pts (Localization.Away h))) ⁻¹' {E.symm w})).subset
    fun y hy => E.toEquiv.eq_symm_apply.2 hy
  obtain ⟨b, b1, b2⟩ := separates_of_cut f1 f34 h hh _ d1 d2 (E (Pts.res x))
  obtain ⟨g, g1, -, g2, -⟩ := a7 h _ d1 d2 hh _ b b1 b2
  have b3 := (bri h hh E hE q ⟨b, b1.1⟩).2 b1
  let γ := algebraMap _ (Localization.Away h) g
  refine ⟨algebraMap _ B γ, (ev _ g).symm.trans_ne g1, ?_⟩
  obtain ⟨p', p1, p2, p3⟩ := restr ptl (Localization.Away (algebraMap _ B γ)) (algebraMap _ B γ) p hp hf
  refine (loc _ (Localization.Away (algebraMap _ B γ)) p p' Subtype.val .subtypeVal Subtype.range_coe_subtype p3).1 ?_
  have := IsLocalization.Away.mul' (Localization.Away h) (Localization.Away γ) h g
  let ε := IsLocalization.algEquiv (.powers (h * g)) (Localization.Away (h * g)) (Localization.Away γ)
  obtain ⟨w1, w2⟩ := fel (algebraMap _ B) (RingHom.etale_algebraMap.2 et) (RingHom.finite_algebraMap.2 fi) γ
  let f := (Localization.awayMap (algebraMap _ B) γ).comp ε.toRingEquiv.toRingHom
  let ρ : Localization.Away h →+* Localization.Away (h * g) := ε.symm.toRingEquiv.toRingHom.comp (algebraMap _ _)
  have fρ : ∀ r, f (ρ r) = algebraMap B _ (algebraMap _ B r) := fun r =>
    (congrArg (Localization.awayMap (algebraMap _ B) γ) (ε.apply_symm_apply _)).trans (IsLocalization.map_eq _ r)
  letI := f.toAlgebra
  have : IsScalarTower ℂ (Localization.Away (h * g)) (Localization.Away (algebraMap _ B γ)) := .of_algebraMap_eq fun r => by
    have e : ρ (algebraMap ℂ _ r) = algebraMap ℂ _ r := (ε.symm.restrictScalars ℂ).commutes r
    rw [← e, IsScalarTower.algebraMap_apply ℂ B, IsScalarTower.algebraMap_apply ℂ (Localization.Away h) B]
    exact (fρ _).symm
  have et' : Algebra.Etale (Localization.Away (h * g)) (Localization.Away (algebraMap _ B γ)) :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ε.bijective) w1
  have fi' : Module.Finite (Localization.Away (h * g)) (Localization.Away (algebraMap _ B γ)) :=
    w2.comp (RingHom.Finite.of_surjective _ ε.surjective)
  have := sml (h * g)
  obtain ⟨c3, c4⟩ := comp et' fi' p' p1 p2
  have key : ∀ y r, (Pts.res (p' y) : Pts (Localization.Away (h * g))).hom (ρ r) = (q y.1).hom r := fun y r => by
    change (p' y).hom (f (ρ r)) = (p y.1).hom (algebraMap _ B r)
    rw [fρ, p3]; rfl
  refine tow et' fi' p' p1 p2 (prim (h * g) (mul_ne_zero hh fun e => g1 (by rw [e, map_zero])) _ c3 c4
    ⟨fun y => b y.1, b1.1.comp continuous_subtype_val⟩ ?_ fun y y' e1 e2 => Subtype.ext (g2 _ _ ((ev _ g).trans_ne y.2) ?_ e2))
  · obtain ⟨F, F1, F2⟩ := b3
    refine ⟨F.map ρ, F1.map ρ, ContinuousMap.ext fun y => ?_⟩
    have a := congrArg (ContinuousMap.evalAlgHom ℂ ℂ y.1).toRingHom F2
    rw [Polynomial.hom_eval₂, map_zero] at a
    refine Eq.trans (Polynomial.hom_eval₂ _ _ (ContinuousMap.evalAlgHom ℂ ℂ y).toRingHom _) (Eq.trans ?_ a)
    rw [Polynomial.eval₂_map]
    exact congrArg (Polynomial.eval₂ · _ F) (RingHom.ext (key y))
  · exact congrArg E (AlgHom.ext fun r => (key y r).symm.trans ((congrArg (fun φ : Pts _ => φ.hom (ρ r)) e1).trans (key y' r)))

end B1

theorem localExistence_holds₂ : B1Of := by
  intro ch loc _ comp tow prim br bri _ a7 f1 f34 fel ptl fer sml A _ _ _ Y _ p hp hf x
  obtain ⟨g, g0, n, h, P, hh, P1, P2, ⟨e⟩⟩ := ch A x
  obtain ⟨r1, r2⟩ := fer _ (P1.map (algebraMap _ (Localization.Away h))) (B1.discr_unit _ P1 P2)
  letI := (e.symm.toRingEquiv.toRingHom.comp (algebraMap (Localization.Away h) _)).toAlgebra
  have : IsScalarTower ℂ (Localization.Away h) (Localization.Away g) := .of_algebraMap_eq fun r => (e.symm.commutes r).symm
  have et : Algebra.Etale (Localization.Away h) (Localization.Away g) :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 r1) (RingHom.Etale.of_bijective e.symm.bijective)
  have fi : Module.Finite (Localization.Away h) (Localization.Away g) :=
    (RingHom.Finite.of_surjective _ e.symm.surjective).comp (RingHom.finite_algebraMap.2 r2)
  obtain ⟨p₀, p1, p2, p3⟩ := B1.restr ptl (Localization.Away g) g p hp hf
  obtain ⟨E, hE⟩ := ptl (A' := Localization.Away g) g
  obtain ⟨β, b1, b2⟩ := B1.core loc comp tow prim br bri a7 f1 f34 fel ptl sml hh et fi p₀ p1 p2 (E.symm ⟨x, g0⟩)
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj g β
  have nz : ∀ φ : Pts (Localization.Away g), φ.hom β ≠ 0 ↔ (Pts.res φ : Pts A).hom a ≠ 0 := fun φ => by
    have := congrArg φ.hom ha
    rw [map_mul] at this
    exact (((IsLocalization.Away.algebraMap_isUnit g).pow k).map φ.hom).mul_left_eq_zero.not.symm.trans (this ▸ Iff.rfl)
  have as : Associated (algebraMap A (Localization.Away g) a) β := ha ▸ associated_mul_unit_left _ _ ((IsLocalization.Away.algebraMap_isUnit g).pow k)
  have := IsLocalization.Away.of_associated (S := Localization.Away (algebraMap A (Localization.Away g) a)) as
  have := IsLocalization.Away.mul' (Localization.Away g) (Localization.Away (algebraMap A (Localization.Away g) a)) g a
  have : Algebra.FiniteType ℂ (Localization.Away g) := .trans (S := A) inferInstance (IsLocalization.finiteType_of_monoid_fg (.powers g) _)
  obtain ⟨p', -, -, q3⟩ := B1.restr ptl (Localization.Away (algebraMap A (Localization.Away g) a)) β p₀ p1 p2
  have R := (loc β _ p₀ p' Subtype.val .subtypeVal Subtype.range_coe_subtype q3).2 b2
  refine ⟨g * a, ?_, (loc (g * a) _ p p' (Subtype.val ∘ Subtype.val) (Topology.IsEmbedding.subtypeVal.comp .subtypeVal) (Set.ext fun y => ?_)
    fun y => ?_).1 R⟩
  · have := (nz _).1 b1
    rw [← hE, E.apply_symm_apply] at this
    exact (map_mul x.hom g a).trans_ne (mul_ne_zero g0 this)
  · rw [Set.mem_setOf_eq, map_mul, mul_ne_zero_iff]
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨y.1.2, p3 y.1 ▸ (nz _).1 y.2⟩, fun c => ⟨⟨⟨y, c.1⟩, (nz _).2 (p3 ⟨y, c.1⟩ ▸ c.2)⟩, rfl⟩⟩
  · exact (p3 y.1).trans ((congrArg Pts.res (q3 y)).trans (AlgHom.ext fun r => congrArg (p' y).hom (IsScalarTower.algebraMap_apply A _ _ r).symm))

end NonPolarizableAndCovers

end
