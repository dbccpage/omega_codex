import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.LevelBase
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.NormalOfEtale
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.ResidueFieldLift
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.IntegralTower
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem good_iff (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L) : C.IsUnobstructedOutside C.EisensteinClosureIdeal y ↔ C.Good y := by
  unfold Cx.IsUnobstructedOutside Cx.Good Cx.InE Cx.EisensteinClosureIdeal
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
  constructor
  · rintro ⟨h1, h2, a, ha, hy⟩
    refine ⟨h1, h2, fun h => hy ?_⟩
    exact h ha
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hc
    push Not at hc
    exact h3 fun a ha => hc a ha

theorem bar_unique {R Z L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing Z] [IsDomain Z]
    [Algebra R Z] [Module.Finite R Z] [Field L] (hinj : Function.Injective (algebraMap R Z)) (a : Z)
    [Algebra.Etale R (Localization.Away a)] (y1 y2 : integralClosure Z (FractionRing Z) →+* L)
    (h : y1.comp (algebraMap Z _) = y2.comp (algebraMap Z _)) (ha : y1 (algebraMap Z _ a) ≠ 0) : y1 = y2 := by
  have : IsIntegrallyClosed (Localization.Away a) := ArtinGaloisProofs.LocalizationAwayNormal.away_normal hinj a
  ext e
  obtain ⟨k, b, hb⟩ := ArtinGaloisProofs.f2_21k.pow_mem_cond a e.1 e.2
  have he : algebraMap Z (integralClosure Z (FractionRing Z)) (a ^ k) * e =
      algebraMap Z (integralClosure Z (FractionRing Z)) b := Subtype.ext (by simpa using hb)
  have h1 := congrArg y1 he
  have h2 := congrArg y2 he
  have hb1 : y1 (algebraMap Z _ b) = y2 (algebraMap Z _ b) := RingHom.congr_fun h b
  have ha1 : y1 (algebraMap Z _ (a ^ k)) = y2 (algebraMap Z _ (a ^ k)) := RingHom.congr_fun h (a ^ k)
  rw [map_mul] at h1 h2
  have hne : y1 (algebraMap Z _ (a ^ k)) ≠ 0 := by rw [map_pow, map_pow]; exact pow_ne_zero _ ha
  rw [hb1, ← h2, ← ha1] at h1
  exact mul_left_cancel₀ hne h1

section fam
variable (b : FiniteOrderDiamondBase D c) {n : ℕ} (hlev : ∀ x : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1)
  (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hn : 1 ≤ n) (hf : b.IsTo f) (C : Cx D c H) {J : Ideal (bT D c)}

theorem single_algebraMap_eq_levelwiseAlgebraMap (s : LevelWeightDiamondAlgebra D c n) : ArtinGaloisProofs.F8t_cl.sg n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) =
    levelwiseAlgebraMap D c (show bS D c from Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n s) := by
  funext k
  by_cases hk : k = n
  · subst hk
    rw [ArtinGaloisProofs.F8t_cl.levelwiseAlgebraMap_single, ArtinGaloisProofs.F8t_cl.levelSingle_apply, Pi.single_eq_same]
  · rw [ArtinGaloisProofs.F8t_cl.levelSingle_apply, Pi.single_eq_of_ne hk]
    show (0 : AbstractLevelHeckeAlgebra D c k) = algebraMap (LevelWeightDiamondAlgebra D c k) (AbstractLevelHeckeAlgebra D c k) (Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n s k)
    rw [Pi.single_eq_of_ne hk, map_zero]

theorem ρN_alg (s : LevelWeightDiamondAlgebra D c n) : ρN b hlev f hn hf (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) =
    algebraMap (bN b hlev f hn hf).A (bN b hlev f hn hf).T (f (liftLevelToIwasawa D c s)) := by
  show (bN b hlev f hn hf).incl (ArtinGaloisProofs.F8t_cl.sg n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) = _
  rw [single_algebraMap_eq_levelwiseAlgebraMap, incl_levelwiseAlgebraMap]
  show algebraMap (bN b hlev f hn hf).A _ (sN b hlev f ((Pi.single (M := fun k => LevelWeightDiamondAlgebra D c k) n s) n)) = _
  rw [Pi.single_eq_same, sN_eq_liftS b hlev f hf]

instance component_algebra_weightRing (Zc : (bN b hlev f hn hf).GoodFamilyComponent C J) : Algebra (WeightIwasawaAlgebra D b.c') Zc.Z := Zc.alg

theorem gen_aux (Zc : (bN b hlev f hn hf).GoodFamilyComponent C J) :
    Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range (Zc.π.comp (ρN b hlev f hn hf))) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun z => ?_
  obtain ⟨x, rfl⟩ := Zc.surj z
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | tmul a t =>
    have e : (a ⊗ₜ[bS D c] t : (bN b hlev f hn hf).T) =
        algebraMap (bN b hlev f hn hf).A (bN b hlev f hn hf).T a * (bN b hlev f hn hf).incl t := by
      simp [Bse.incl, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    rw [e, map_mul, Zc.hπ, ← rhoN_prT_eq_incl b hlev f hn hf t]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (show WeightIwasawaAlgebra D b.c' from a))
      (Algebra.subset_adjoin ⟨prT D c n t, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy

def ovr (Zc : (bN b hlev f hn hf).GoodFamilyComponent C J) (hinj : Function.Injective (algebraMap (bN b hlev f hn hf).A Zc.Z))
    (hfin : Module.Finite (bN b hlev f hn hf).A Zc.Z) : Over b (AbstractLevelHeckeAlgebra D c n) where
  Z := Zc.Z
  ρ := Zc.π.comp (ρN b hlev f hn hf)
  inj := hinj
  fin := hfin
  gen := gen_aux b hlev f hn hf C Zc

theorem isHida_ovr (Zc : (bN b hlev f hn hf).GoodFamilyComponent C J) (hinj : Function.Injective (algebraMap (bN b hlev f hn hf).A Zc.Z))
    (hfin : Module.Finite (bN b hlev f hn hf).A Zc.Z) (huniq : ∀ f', b.IsTo f' → f' = f)
    (hgood : C.Good ((algebraMap Zc.Z (FractionRing Zc.Z)).comp ((Zc.π.comp (ρN b hlev f hn hf)).comp (prT D c n)))) :
    IsHida C.loci n (ovr b hlev f hn hf C Zc hinj hfin) := by
  refine ⟨hn, hlev, fun f' hf' s => ?_, hgood⟩
  rw [huniq f' hf']
  show Zc.π (ρN b hlev f hn hf (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) = _
  rw [ρN_alg]
  exact Zc.hπ _

def ptT (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (g : bT D c →+* Ql B.p)
    (hc : ∀ σ : bS D c, x ((bN b hlev f hn hf).s σ) = g (levelwiseAlgebraMap D c σ)) : (bN b hlev f hn hf).T →+* Ql B.p :=
  letI : Algebra (bS D c) (Ql B.p) := (g.comp (levelwiseAlgebraMap D c)).toAlgebra
  (Algebra.TensorProduct.lift
    ({ toRingHom := (show (bN b hlev f hn hf).A →+* Ql B.p from x), commutes' := fun σ => hc σ } :
      (bN b hlev f hn hf).A →ₐ[bS D c] Ql B.p)
    ({ toRingHom := g, commutes' := fun _ => rfl } : bT D c →ₐ[bS D c] Ql B.p)
    fun _ _ => Commute.all _ _).toRingHom

theorem ptT_incl (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (g : bT D c →+* Ql B.p) (hc) (t : bT D c) :
    ptT b hlev f hn hf x g hc ((bN b hlev f hn hf).incl t) = g t := by
  simp [ptT, Bse.incl, Algebra.TensorProduct.lift_tmul]

theorem ptT_algebraMap (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (g : bT D c →+* Ql B.p) (hc) (a : (bN b hlev f hn hf).A) :
    ptT b hlev f hn hf x g hc (algebraMap (bN b hlev f hn hf).A (bN b hlev f hn hf).T a) = x a := by
  simp [ptT, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul]
  rfl

def componentOfMinimalPrime (Q : Ideal (bN b hlev f hn hf).T) (hQ : Q ∈ ((bN b hlev f hn hf).OccurringPointsIdeal C).minimalPrimes)
    (hg : ∃ (L : Type) (_ : Field L) (y : (bN b hlev f hn hf).T ⧸ Q →+* L),
      C.IsUnobstructedOutside J ((y.comp (Ideal.Quotient.mk Q)).comp (bN b hlev f hn hf).incl)) : (bN b hlev f hn hf).GoodFamilyComponent C J :=
  have : Q.IsPrime := hQ.1.1
  { Z := (bN b hlev f hn hf).T ⧸ Q
    π := Ideal.Quotient.mk Q
    surj := Ideal.Quotient.mk_surjective
    hπ := fun _ => rfl
    comp := by rw [Ideal.mk_ker]; exact hQ
    good := hg }

end fam

theorem ringHom_eq_of_adjoin {R Z L : Type} [CommRing R] [CommRing Z] [Algebra R Z] [CommRing L] {T : Type} [CommRing T]
    (ρ : T →+* Z) (hgen : Algebra.adjoin R (Set.range ρ) = ⊤) (u v : Z →+* L)
    (h1 : u.comp (algebraMap R Z) = v.comp (algebraMap R Z)) (h2 : u.comp ρ = v.comp ρ) : u = v := by
  ext z
  have hz : z ∈ Algebra.adjoin R (Set.range ρ) := by rw [hgen]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact RingHom.congr_fun h2 t
  | algebraMap r => exact RingHom.congr_fun h1 r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end ArtinGaloisProofs.HidaGeneralisedEigenvectors
