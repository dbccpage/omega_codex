import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.BurnsideSymmetricFunctions
set_option autoImplicit false
open scoped Classical Pointwise
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.f7_71
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem galK_one : GalK D 1 := ⟨one_mem _, fun x hx => hx⟩

theorem galK_mul {g g' : AbsGaloisRat} (h : GalK D g) (h' : GalK D g') : GalK D (g * g') :=
  ⟨mul_mem h.1 h'.1, fun x hx => h.2 _ (h'.2 x hx)⟩

theorem galK_inv {g : AbsGaloisRat} (h : GalK D g) : GalK D g⁻¹ := by
  refine ⟨inv_mem h.1, fun x hx => ?_⟩
  have := D.nK
  have hle : D.K.map (g : AbsGaloisRat).toAlgHom ≤ D.K := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.2 y hy
  have e : D.K.map (g : AbsGaloisRat).toAlgHom = D.K := IntermediateField.eq_of_le_of_finrank_eq hle
    ((D.K.intermediateFieldMap g).toLinearEquiv.finrank_eq.symm)
  rw [← e] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  show g.symm (g y) ∈ D.K
  rw [AlgEquiv.symm_apply_apply]
  exact hy

theorem coe_galois_smul_integer (g : AbsGaloisRat) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

theorem alg_coe (x : 𝓞 D.K) : ((algebraMap (𝓞 D.K) Zb x : Zb) : Qb) = ((x : D.K) : Qb) := rfl

def gO {g : AbsGaloisRat} (h : GalK D g) : 𝓞 D.K ≃+* 𝓞 D.K :=
  RingOfIntegers.mapRingEquiv
    ({ toFun := fun x => (⟨g x.1, h.2 x.1 x.2⟩ : D.K)
       invFun := fun x => ⟨g⁻¹ x.1, (galK_inv h).2 x.1 x.2⟩
       left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
       right_inv := fun x => Subtype.ext (g.apply_symm_apply x.1)
       map_mul' := fun x y => Subtype.ext (map_mul g x.1 y.1)
       map_add' := fun x y => Subtype.ext (map_add g x.1 y.1) } : D.K ≃+* D.K)

theorem algebraMap_gO {g : AbsGaloisRat} (h : GalK D g) (x : 𝓞 D.K) : algebraMap (𝓞 D.K) Zb (gO h x) = g • algebraMap (𝓞 D.K) Zb x :=
  RingOfIntegers.ext rfl

theorem mv_iff {g : AbsGaloisRat} (h : GalK D g) {w w' : RamanujanSelberg.Pl D.K} (hw : MapsPlaceTo₅ D g w w') (x : 𝓞 D.K) :
    x ∈ w'.asIdeal ↔ (gO h).symm x ∈ w.asIdeal := by
  obtain ⟨P, -, hP, hP'⟩ := hw
  rw [← hP', ← hP, Ideal.mem_comap, Ideal.mem_comap]
  conv_lhs => rw [← (gO h).apply_symm_apply x, algebraMap_gO]
  exact Ideal.smul_mem_pointwise_smul_iff

theorem mv_unique {g : AbsGaloisRat} (h : GalK D g) {w w₁ w₂ : RamanujanSelberg.Pl D.K} (h1 : MapsPlaceTo₅ D g w w₁) (h2 : MapsPlaceTo₅ D g w w₂) : w₁ = w₂ :=
  HeightOneSpectrum.ext (Ideal.ext fun x => (mv_iff h h1 x).trans (mv_iff h h2 x).symm)

theorem mv_of {g : AbsGaloisRat} (h : GalK D g) {w : RamanujanSelberg.Pl D.K} {P : Ideal Zb} (hP : P.IsMaximal)
    (hw : P.under (𝓞 D.K) = w.asIdeal) : ∃ w', MapsPlaceTo₅ D g w w' := by
  have e : (g • P).under (𝓞 D.K) = w.asIdeal.comap ((gO h).symm : 𝓞 D.K →+* 𝓞 D.K) := by
    refine Ideal.ext fun x => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hw, Ideal.mem_comap]
    conv_lhs => rw [← (gO h).apply_symm_apply x, algebraMap_gO]
    exact Ideal.smul_mem_pointwise_smul_iff
  refine ⟨⟨w.asIdeal.comap ((gO h).symm : 𝓞 D.K →+* 𝓞 D.K), Ideal.comap_isPrime _ _, fun hb => w.ne_bot ?_⟩, P, hP, hw, e⟩
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have : gO h x ∈ w.asIdeal.comap ((gO h).symm : 𝓞 D.K →+* 𝓞 D.K) := by simpa [Ideal.mem_comap] using hx
  rw [hb, Ideal.mem_bot] at this
  simpa using this

theorem mvF_spec {g : AbsGaloisRat} (h : GalK D g) (w : RamanujanSelberg.Pl D.K) : MapsPlaceTo₅ D g w (mvF g w) := by
  have : Algebra.IsIntegral (𝓞 D.K) Zb := Algebra.IsIntegral.tower_top (R := ℤ)
  obtain ⟨P, hP, hw⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
    (by
      have := (RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 D.K) Zb)).1 fun a b e =>
        RingOfIntegers.ext (Subtype.ext (congrArg (fun z : Zb => (z : Qb)) e))
      rw [this]; exact bot_le)
  exact Classical.epsilon_spec (mv_of h hP hw)

theorem mv_eq {g : AbsGaloisRat} (h : GalK D g) {w w' : RamanujanSelberg.Pl D.K} (hw : MapsPlaceTo₅ D g w w') : w' = mvF g w :=
  mv_unique h hw (mvF_spec h w)

theorem mvF_inv_mvF₂ {g : AbsGaloisRat} (h : GalK D g) (w : RamanujanSelberg.Pl D.K) : mvF g⁻¹ (mvF g w) = w := by
  obtain ⟨P, hP, h1, h2⟩ := mvF_spec h w
  have hm : (g • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g⁻¹)
  exact (mv_eq (galK_inv h) ⟨g • P, hm, h2, by rw [inv_smul_smul]; exact h1⟩).symm

theorem q_mvF {g : AbsGaloisRat} (h : GalK D g) (w : RamanujanSelberg.Pl D.K) : RamanujanSelberg.q (mvF g w) = RamanujanSelberg.q w := by
  have e : (mvF g w).asIdeal = w.asIdeal.map (gO h : 𝓞 D.K →+* 𝓞 D.K) := by
    refine Ideal.ext fun x => ?_
    rw [mv_iff h (mvF_spec h w) x]
    refine ⟨fun hx => (Ideal.mem_map_of_equiv (gO h) x).2 ⟨_, hx, (gO h).apply_symm_apply x⟩, fun hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_of_equiv (gO h) x).1 hx
    rw [← hyx]
    simpa using hy
  unfold RamanujanSelberg.q
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact_mod_cast (Nat.card_congr (Ideal.quotientEquiv w.asIdeal (mvF g w).asIdeal (gO h) e).toEquiv).symm

theorem in_mvF_of_in {g : AbsGaloisRat} (h : GalK D g) {Z : Set (RamanujanSelberg.Pl D.F)} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ Z w) : D.LiesAbovePlaceSet₂ Z (mvF g w) := by
  obtain ⟨v, hv, P, hP, h1, h2⟩ := hw
  obtain ⟨w', P', hP', h1', h2'⟩ := mv_of h hP h1
  refine ⟨v, hv, g • P, ?_, ?_, ?_⟩
  · rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g⁻¹)
  · have e : w' = mvF g w := mv_eq h ⟨P', hP', h1', h2'⟩
    rw [← e]
    refine Ideal.ext fun x => ?_
    rw [mv_iff h ⟨P', hP', h1', h2'⟩ x, ← h1, Ideal.mem_comap, Ideal.mem_comap]
    conv_lhs => rw [← (gO h).apply_symm_apply x, algebraMap_gO]
    exact Ideal.smul_mem_pointwise_smul_iff
  · refine Ideal.ext fun x => ?_
    rw [← h2, Ideal.mem_comap, Ideal.mem_comap]
    have hx : g • algebraMap (𝓞 D.F) Zb x = algebraMap (𝓞 D.F) Zb x :=
      RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h.1 _ (x : D.F).2)
    conv_lhs => rw [← hx]
    exact Ideal.smul_mem_pointwise_smul_iff

theorem not_in_badPlaces_mvF {g : AbsGaloisRat} (h : GalK D g) {n : ℕ} (w : PlaceOutsideLevel D n) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF g w.1) := fun hw =>
  w.2 (by simpa [mvF_inv_mvF₂ h] using in_mvF_of_in (galK_inv h) hw)

theorem eventually_not_in_badPlaces (n : ℕ) : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  have hZ : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F)).Finite := by
    refine D.S0.finite_toSet.union ?_
    unfold Datum.AuxiliaryPlaceSet₂
    split_ifs
    · exact Set.finite_empty
    · exact Set.finite_range _
  rw [Filter.eventually_cofinite]
  refine (hZ.biUnion (t := fun v => {w : RamanujanSelberg.Pl D.K | PlaceLiesAbove w v}) fun v _ => ?_).subset fun w hw => ?_
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 v.ne_bot
    let y : 𝓞 D.K := RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom x
    have hy : y ≠ 0 := fun e => hx0 (RingOfIntegers.ext
      ((IntermediateField.inclusion_injective D.hFK) ((congrArg (fun z : 𝓞 D.K => (z : D.K)) e).trans (map_zero _).symm)))
    refine (Ideal.finite_factors (I := Ideal.span {y}) (by simpa using hy)).subset ?_
    rintro w ⟨P, hP, h1, h2⟩
    refine Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    rw [← h1, Ideal.mem_comap, show algebraMap (𝓞 D.K) Zb y = algebraMap (𝓞 D.F) Zb x from RingOfIntegers.ext rfl]
    rw [← h2, Ideal.mem_comap] at hx
    exact hx
  · obtain ⟨v, hv, hO⟩ := not_not.1 hw
    exact Set.mem_biUnion hv hO

theorem mk_XT_eq {n : ℕ} (w : PlaceOutsideLevel D n) {i : ℕ} : AbstractLevelHeckeAlgebra.mk D c (HeckeGenerator (c := c) n w.1 i) = T D c n w i := by
  unfold HeckeGenerator T
  rw [dif_pos w.2]
  split_ifs <;> rfl

theorem hN0 : 0 < D.N := (Fact.out : B.p.Prime).pos

theorem XT_top_degree {n : ℕ} (w : PlaceOutsideLevel D n) : HeckeGenerator (c := c) n w.1 D.N = MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) := by
  have h : 0 < D.N ∧ D.N ≤ D.N := ⟨hN0, le_rfl⟩
  unfold HeckeGenerator
  rw [dif_pos w.2, dif_pos h]
  rfl

theorem XT_zero_degree {n : ℕ} (w : PlaceOutsideLevel D n) : HeckeGenerator (c := c) n w.1 0 = 1 := by
  unfold HeckeGenerator
  rw [dif_pos w.2, dif_neg (by omega), if_pos rfl]

theorem XI_eq {n : ℕ} (w : PlaceOutsideLevel D n) : InverseCentralHeckeGenerator (c := c) n w.1 = MvPolynomial.X (Sum.inr w) := by
  unfold InverseCentralHeckeGenerator
  rw [dif_pos w.2]

def heckeGaloisAction (n : ℕ) {g : AbsGaloisRat} (h : GalK D g) : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c n :=
  Ideal.Quotient.lift (heckeRelationIdeal D c n) ((Ideal.Quotient.mk (heckeRelationIdeal D c n)).comp (galoisActionFreeHeckeAlgebra n g).toRingHom) (by
    suffices hs : heckeRelationIdeal D c n ≤ RingHom.ker ((Ideal.Quotient.mk (heckeRelationIdeal D c n)).comp (galoisActionFreeHeckeAlgebra n g).toRingHom) from
      fun a ha => hs ha
    refine Ideal.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    show Ideal.Quotient.mk (heckeRelationIdeal D c n) (galoisActionFreeHeckeAlgebra n g _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.subset_span ⟨⟨_, not_in_badPlaces_mvF h w⟩, ?_⟩
    simp only [galoisActionFreeHeckeAlgebra, map_sub, map_mul, map_one, MvPolynomial.aeval_X]
    have e : (lastIndex₂ D).val + 1 = D.N := by
      have := hN0 (D := D)
      simp only [lastIndex₂]; omega
    split_ifs
    · rw [e, XT_top_degree ⟨_, not_in_badPlaces_mvF h w⟩, XI_eq ⟨_, not_in_badPlaces_mvF h w⟩]
    · rw [e, Nat.sub_self, XT_top_degree ⟨_, not_in_badPlaces_mvF h w⟩, XI_eq ⟨_, not_in_badPlaces_mvF h w⟩, XT_zero_degree ⟨_, not_in_badPlaces_mvF h w⟩, one_mul, mul_comm])

theorem heckeGaloisAction_mk {n : ℕ} {g : AbsGaloisRat} (h : GalK D g) (P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) :
    heckeGaloisAction n h (AbstractLevelHeckeAlgebra.mk D c P) = AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g P) := Ideal.Quotient.lift_mk _ _ _

theorem heckeGaloisAction_algebraMap {n : ℕ} {g : AbsGaloisRat} (h : GalK D g) (s : LevelWeightDiamondAlgebra D c n) :
    heckeGaloisAction n h (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s := by
  show heckeGaloisAction n h (AbstractLevelHeckeAlgebra.mk D c (algebraMap (LevelWeightDiamondAlgebra D c n) (MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) s)) = _
  rw [heckeGaloisAction_mk, AlgHom.commutes]
  rfl

theorem heckeGaloisAction_heckeOperator {n : ℕ} {g : AbsGaloisRat} (h : GalK D g) (w : PlaceOutsideLevel D n) {i : ℕ} (hi : 0 < i) (hN : i ≤ D.N) :
    (g ∈ DworkFamily.St.Gal B.E → heckeGaloisAction n h (T D c n w i) = T D c n ⟨_, not_in_badPlaces_mvF h w⟩ i) ∧
    (g ∉ DworkFamily.St.Gal B.E → heckeGaloisAction n h (T D c n w i) * T D c n ⟨_, not_in_badPlaces_mvF h w⟩ D.N = T D c n ⟨_, not_in_badPlaces_mvF h w⟩ (D.N - i)) := by
  have e : T D c n w i = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, ⟨i - 1, by omega⟩))) := by
    unfold T; rw [dif_pos ⟨hi, hN⟩]
  have ei : i - 1 + 1 = i := by omega
  constructor <;> intro hg
  · rw [e, heckeGaloisAction_mk, galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X]
    simp only [if_pos hg, ei]
    exact mk_XT_eq ⟨_, not_in_badPlaces_mvF h w⟩
  · rw [e, heckeGaloisAction_mk, galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X]
    simp only [if_neg hg, ei]
    show Ideal.Quotient.mk (heckeRelationIdeal D c n) _ * _ = _
    rw [← mk_XT_eq, ← mk_XT_eq]
    show Ideal.Quotient.mk (heckeRelationIdeal D c n) _ * Ideal.Quotient.mk (heckeRelationIdeal D c n) _ = Ideal.Quotient.mk (heckeRelationIdeal D c n) _
    rw [← map_mul, Ideal.Quotient.eq]
    have hu : InverseCentralHeckeGenerator (c := c) n (mvF g w.1) * HeckeGenerator n (mvF g w.1) D.N - 1 ∈ heckeRelationIdeal D c n := Ideal.subset_span ⟨⟨_, not_in_badPlaces_mvF h w⟩, by
      rw [XT_top_degree ⟨_, not_in_badPlaces_mvF h w⟩, XI_eq ⟨_, not_in_badPlaces_mvF h w⟩, mul_comm]⟩
    have := Ideal.mul_mem_left _ (HeckeGenerator (c := c) n (mvF g w.1) (D.N - i)) hu
    convert this using 1
    ring

theorem eq_heckeGaloisAction_of_actRel {g : AbsGaloisRat} (h : GalK D g) {t t' : bT D c} (ht : ActRel g t t') (n : ℕ) : t'.at n = heckeGaloisAction n h (t.at n) := by
  obtain ⟨P, h1, h2⟩ := ht n
  rw [← h1, ← h2, heckeGaloisAction_mk]

theorem actRel_heckeGaloisAction {g : AbsGaloisRat} (h : GalK D g) (t : bT D c) :
    ActRel g t (show bT D c from fun n => heckeGaloisAction n h (t.at n)) := fun n => by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (I := heckeRelationIdeal D c n) (t.at n)
  exact ⟨P, hP, by rw [← heckeGaloisAction_mk h, show AbstractLevelHeckeAlgebra.mk D c P = t.at n from hP]; rfl⟩

end ArtinGaloisProofs.f7_71
