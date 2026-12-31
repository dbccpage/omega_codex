import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianDescentToFinitelyGeneratedSubalgebra
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianVarietySpreadingOut

section Square
variable {S₀ S K : Type} [CommRing S₀] [CommRing S] [CommRing K] [Algebra S₀ S] [Algebra S K]
  [Algebra S₀ K] [IsScalarTower S₀ S K] {X X₀ : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
  {f₀ : X₀ ⟶ Spec (CommRingCat.of S₀)} {gA : X ⟶ X₀}

variable (S₀ S K) in
theorem hsp : AV.sp S K ≫ AV.sp S₀ S = AV.sp S₀ K := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

def ptF (hg : IsPullback gA f f₀ (AV.sp S₀ S)) (x : SchemeHomOver (AV.sp S K) f) :
    SchemeHomOver (AV.sp S₀ K) f₀ :=
  ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2, hsp]⟩

def ptB (hg : IsPullback gA f f₀ (AV.sp S₀ S)) (y : SchemeHomOver (AV.sp S₀ K) f₀) :
    SchemeHomOver (AV.sp S K) f :=
  ⟨hg.lift y.1 (AV.sp S K) (by rw [y.2, hsp]), hg.lift_snd _ _ _⟩

theorem pt_ext (hg : IsPullback gA f f₀ (AV.sp S₀ S)) {T : Scheme.{0}} {a b : T ⟶ X}
    (h1 : a ≫ gA = b ≫ gA) (h2 : a ≫ f = b ≫ f) : a = b := hg.hom_ext h1 h2

def cI (hg : IsPullback gA f f₀ (AV.sp S₀ S)) :
    pullback f (AV.sp S K) ≅ pullback f₀ (AV.sp S₀ K) where
  hom := pullback.lift (pullback.fst _ _ ≫ gA) (pullback.snd _ _) (by
    rw [Category.assoc, hg.w, pullback.condition_assoc, hsp])
  inv := pullback.lift (hg.lift (pullback.fst _ _) (pullback.snd _ _ ≫ AV.sp S K) (by
    rw [Category.assoc, hsp, pullback.condition])) (pullback.snd _ _) (hg.lift_snd _ _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pt_ext hg
      · rw [Category.assoc, hg.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, hg.lift_snd, pullback.lift_snd_assoc, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hg.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

@[reassoc (attr := simp)] theorem comparisonIso_fst (hg : IsPullback gA f f₀ (AV.sp S₀ S)) :
    (cI (K := K) hg).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ gA := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem comparisonIso_snd (hg : IsPullback gA f f₀ (AV.sp S₀ S)) :
    (cI (K := K) hg).hom ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

def GroupLawsCompatible (L : RelativeGroupLaw S f) (L₀ : RelativeGroupLaw S₀ f₀)
    (hg : IsPullback gA f f₀ (AV.sp S₀ S)) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t f),
    (L.mul t x y).1 ≫ gA = (L₀.mul (t ≫ AV.sp S₀ S)
      ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
      ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1

theorem compat_baseChange {L : RelativeGroupLaw S f} {L₀ : RelativeGroupLaw S₀ f₀}
    {hg : IsPullback gA f f₀ (AV.sp S₀ S)} (h : GroupLawsCompatible L L₀ hg) :
    Compat (L.baseChange (AV.sp S K)) (L₀.baseChange (AV.sp S₀ K)) (cI hg).hom (comparisonIso_snd hg) := by
  intro T t x y
  apply pullback.hom_ext
  · simp only [baseChange_mul, baseChangePointOfBase_coe, Category.assoc, comparisonIso_fst, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rw [h]
    refine mul_congr L₀ (by rw [Category.assoc, hsp]) _ _ _ _ ?_ ?_ <;> simp [baseChangePointToBase]
  · simp only [baseChange_mul, baseChangePointOfBase_coe, Category.assoc, comparisonIso_snd, pullback.lift_snd]

def eP {L : RelativeGroupLaw S f} {L₀ : RelativeGroupLaw S₀ f₀} (hc : L.IsCommutative)
    (hc₀ : L₀.IsCommutative) (hg : IsPullback gA f f₀ (AV.sp S₀ S)) (h : GroupLawsCompatible L L₀ hg) :
    L.AlgPoints hc K ≃+ L₀.AlgPoints hc₀ K where
  toFun x := AlgPoints.ofPoint (ptF hg (AlgPoints.toPoint x))
  invFun y := AlgPoints.ofPoint (ptB hg (AlgPoints.toPoint y))
  left_inv x := AlgPoints.toPoint_injective (Subtype.ext (pt_ext hg (hg.lift_fst _ _ _)
    ((ptB hg (ptF hg (AlgPoints.toPoint x))).2.trans (AlgPoints.toPoint x).2.symm)))
  right_inv y := AlgPoints.toPoint_injective (Subtype.ext (hg.lift_fst _ _ _))
  map_add' x y := by
    apply AlgPoints.toPoint_injective
    apply Subtype.ext
    refine (h _ _ _).trans (mul_congr L₀ (hsp S₀ S K) _ _ _ _ rfl rfl)

theorem toPoint_eP_eq_comp_gA {L : RelativeGroupLaw S f} {L₀ : RelativeGroupLaw S₀ f₀} (hc : L.IsCommutative)
    (hc₀ : L₀.IsCommutative) (hg : IsPullback gA f f₀ (AV.sp S₀ S)) (h : GroupLawsCompatible L L₀ hg)
    (x : L.AlgPoints hc K) : (AlgPoints.toPoint (eP hc hc₀ hg h x)).1 = (AlgPoints.toPoint x).1 ≫ gA := rfl

theorem comparisonIso_inv_snd (hg : IsPullback gA f f₀ (AV.sp S₀ S)) :
    (cI (K := K) hg).symm.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [Iso.symm_hom, ← comparisonIso_snd hg, Iso.inv_hom_id_assoc]

theorem sec_f {T : Scheme.{0}} (y : T ⟶ pullback f (AV.sp S K)) :
    (y ≫ pullback.fst _ _) ≫ f = (y ≫ pullback.snd _ _) ≫ AV.sp S K := by
  rw [Category.assoc, Category.assoc, pullback.condition]
end Square

theorem isAlg_iff {S₀ S K : Type} [CommRing S₀] [CommRing S] [Field K] [Algebra S₀ S] [Algebra S K]
    [Algebra S₀ K] [IsScalarTower S₀ S K] {g : ℕ} (A : AV S g) (A₀ : AV S₀ g) {gA : A.X ⟶ A₀.X}
    (hg : IsPullback gA A.f A₀.f (AV.sp S₀ S)) (h : GroupLawsCompatible A.L A₀.L hg)
    (φ : Module.End ℤ (A.Pt K)) (φ₀ : Module.End ℤ (A₀.Pt K))
    (he : ∀ x, eP A.hc A₀.hc hg h (φ x) = φ₀ (eP A.hc A₀.hc hg h x)) : A.IsAlg K φ ↔ A₀.IsAlg K φ₀ := by
  have hcs := comparisonIso_inv_snd (K := K) hg
  constructor
  · rintro ⟨β, hβ, hi⟩
    refine ⟨conj (cI hg) (comparisonIso_snd hg) β, conj_hom _ _ (compat_baseChange h) hβ, ?_⟩
    intro x₀ y₀ hy hx
    obtain ⟨x, rfl⟩ := (eP A.hc A₀.hc hg h).surjective x₀
    rw [toPoint_eP_eq_comp_gA] at hx
    have hsec : (y₀ ≫ (cI hg).inv) ≫ pullback.snd _ _ = 𝟙 _ := by
      rw [Category.assoc]; erw [hcs]; exact hy
    have hyx : (y₀ ≫ (cI hg).inv) ≫ pullback.fst _ _ = (AlgPoints.toPoint x).1 := by
      apply pt_ext hg
      · rw [Category.assoc, Category.assoc, ← comparisonIso_fst hg, Iso.inv_hom_id_assoc, hx]
      · rw [sec_f, hsec, Category.id_comp, (AlgPoints.toPoint x).2]
    have h3 := hi x _ hsec hyx
    rw [← he, toPoint_eP_eq_comp_gA, ← h3]
    simp only [conj, Category.assoc, comparisonIso_fst]
  · rintro ⟨β₀, hβ, hi⟩
    refine ⟨conj (cI hg).symm hcs β₀, conj_hom _ _ (Compat.symm (cI hg) (comparisonIso_snd hg) (compat_baseChange h)) hβ, ?_⟩
    intro x y hy hx
    have h3 := hi (eP A.hc A₀.hc hg h x) (y ≫ (cI hg).hom)
      (by rw [Category.assoc]; erw [comparisonIso_snd]; exact hy)
      (by rw [Category.assoc, comparisonIso_fst, ← Category.assoc, hx]; rfl)
    rw [← he, toPoint_eP_eq_comp_gA] at h3
    have hB := (conj (cI hg).symm hcs β₀).2
    apply pt_ext hg
    · rw [← h3]
      simp only [conj, Iso.symm_hom, Iso.symm_inv, Category.assoc]
      rw [← comparisonIso_fst hg, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, Category.assoc]
      have h4 := sec_f (y ≫ (conj (cI hg).symm hcs β₀).1)
      rw [Category.assoc, Category.assoc] at h4
      rw [h4, (AlgPoints.toPoint (φ x)).2]
      have hy' : y ≫ pullback.snd A.f (AV.sp S K) = 𝟙 _ := hy
      rw [Category.assoc y, hB, hy', Category.id_comp]
end AbelianVarietySpreadingOut

theorem abelianSpreadingOut_holds : T.AbelianSpreadingOut := by
  intro g A
  obtain ⟨S₀, hfg, X₀, f₀, L₀, hb, -, M₀, hinv, hamp, gA, hg, hcom, hmul, -⟩ :=
    AbelianSchemePropertyBundle.exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso
      A.L A.ab A.M A.inv A.amp
  obtain ⟨x, -⟩ := (A.ab.connectedFibres (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ)).nonempty
  have hs := AbelianVarietySpreadingOut.relDim hg hb x g A.sm
  let A₀ : AV S₀ g := ⟨X₀, f₀, L₀, hcom A.hc, hb, hs, M₀, hinv, hamp⟩
  have hm : AbelianVarietySpreadingOut.GroupLawsCompatible A.L A₀.L hg := fun t x y => hmul t x y
  refine ⟨S₀, A₀, AbelianVarietySpreadingOut.eP A.hc A₀.hc hg hm, hfg, fun s x => ?_, fun φ φ₀ he => AbelianVarietySpreadingOut.isAlg_iff A A₀ hg hm φ φ₀ he⟩
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  exact Category.assoc _ _ _
end AbelianSurfaceModularity
