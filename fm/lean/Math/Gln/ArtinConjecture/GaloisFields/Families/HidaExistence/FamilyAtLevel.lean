import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.DegreeBound
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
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

set_option maxHeartbeats 800000 in
theorem hida_at [CanP] (hUp : Up) (hS : WeightRingProperties) (C : Cx D c H) (h0 : C.FamilyComplexHypotheses) (hOK : D.SatisfiesStandingConditions) (hGal : D.IsGal)
    (b : FiniteOrderDiamondBase D c) {n : ℕ} (hlev : ∀ x : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1)
    (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hn : 1 ≤ n) (hf : b.IsTo f) (huniq : ∀ f', b.IsTo f' → f' = f)
    (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (fn : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p)
    (hχ : IsOfFinOrder χ.μ) (hform : IsForm n χ φ) (hinv : IsInv φ) (hev : EvF n χ φ fn)
    (hgood : C.Good (fn.comp (prT D c n)))
    (hcomp : ∀ σ : LevelWeightDiamondAlgebra D c n, x (f (liftLevelToIwasawa D c σ)) = fn (algebraMap _ _ σ)) :
    ∃ Zn : Over b (AbstractLevelHeckeAlgebra D c n), IsHida C.loci n Zn ∧ Module.finrank (WeightIwasawaAlgebra D b.c') Zn.Z ≤ C.rk n D.β ∧
      ∃! yn : Zn.bar →+* Ql B.p, FormLiesOnHidaFamily Zn x χ φ yn := by
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c'
  set g := fn.comp (prT D c n) with hgdef
  have hc : ∀ σ : bS D c, x ((bN b hlev f hn hf).s σ) = g (levelwiseAlgebraMap D c σ) := fun σ => by
    show x (sN b hlev f (σ n)) = fn ((levelwiseAlgebraMap D c σ) n)
    rw [sN_eq_liftS b hlev f hf]
    exact hcomp (σ n)
  set y' := ptT b hlev f hn hf x g hc with hy'def
  have hy' : y'.comp (bN b hlev f hn hf).incl = g := RingHom.ext fun t => ptT_incl b hlev f hn hf x g hc t
  obtain ⟨Q, ⟨hQ, hQy⟩, -⟩ := (hUp.f74 B D c H C h0 hOK hGal n (bN b hlev f hn hf) hn (bN_has_level b hlev f hn hf)).1
    χ φ fn y' hχ hform (ArtinGaloisProofs.F8F_rec.sph_of_form hform) hinv hev hgood.2.2 hy'
  let ψ : (bN b hlev f hn hf).T ⧸ Q →+* Ql B.p := Ideal.Quotient.lift Q y' fun a ha => hQy ha
  have hψ : (ψ.comp (Ideal.Quotient.mk Q)).comp (bN b hlev f hn hf).incl = g := by
    rw [← hy']; rfl
  have hgJ : C.IsUnobstructedOutside C.EisensteinClosureIdeal g := (good_iff C g).2 hgood
  let Zc := componentOfMinimalPrime b hlev f hn hf C Q hQ ⟨Ql B.p, inferInstance, ψ, hψ ▸ hgJ⟩
  obtain ⟨-, hinj, hfin, ⟨J', hJ', het⟩, -⟩ := (hUp.f64 B D c H C h0 C.EisensteinClosureIdeal (bN b hlev f hn hf)).2 Zc
  let ψZ : Zc.Z →+* Ql B.p := ψ
  have hψZ : (ψZ.comp Zc.π).comp (bN b hlev f hn hf).incl = g := hψ
  obtain ⟨a, ha, hψa⟩ := (hJ' (Ql B.p) ψZ).1 (by rw [hψZ]; exact hgJ)
  let Zn := ovr b hlev f hn hf C Zc hinj hfin
  have hcompρ : (Zc.π.comp (ρN b hlev f hn hf)).comp (prT D c n) = Zc.π.comp (bN b hlev f hn hf).incl :=
    RingHom.ext fun t => by simp [rhoN_prT_eq_incl]
  have hgen : C.Good ((algebraMap Zc.Z (FractionRing Zc.Z)).comp ((Zc.π.comp (ρN b hlev f hn hf)).comp (prT D c n))) := by
    rw [hcompρ, ← RingHom.comp_assoc]
    apply (good_iff C _).1
    apply (hJ' (FractionRing Zc.Z) (algebraMap Zc.Z (FractionRing Zc.Z))).2
    refine ⟨a, ha, ?_⟩
    intro h0'
    apply hψa
    have : a = 0 := IsFractionRing.injective Zc.Z (FractionRing Zc.Z) (by rw [h0', map_zero])
    rw [this, map_zero]
  have hw : ∀ s, Zn.ρ (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (WeightIwasawaAlgebra D b.c') Zn.Z (f (liftLevelToIwasawa D c s)) := by
    intro s
    show Zc.π (ρN b hlev f hn hf (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) = _
    rw [ρN_alg]
    exact Zc.hπ _
  have : CharZero (FractionRing Zn.Z) := hgen.1
  refine ⟨Zn, isHida_ovr b hlev f hn hf C Zc hinj hfin huniq hgen,
    finrank_le_rk C Zn hgen.2.1.1.2.1 (fun s => f (liftLevelToIwasawa D c s)) hw, ?_⟩
  obtain ⟨Ψ, hΨ⟩ := ArtinGaloisProofs.r15_3.exists_extend (T := Zc.Z) (R := FractionRing Zc.Z)
    (IsFractionRing.injective Zc.Z (FractionRing Zc.Z)) ψZ
  have hΨρ : Ψ.comp Zn.bT = fn := RingHom.ext fun u => by
    show Ψ (algebraMap Zc.Z _ (Zc.π (ρN b hlev f hn hf u))) = fn u
    rw [hΨ]
    show y' ((bN b hlev f hn hf).incl (ArtinGaloisProofs.F8t_cl.sg n u)) = fn u
    rw [hy'def, ptT_incl]
    show fn ((ArtinGaloisProofs.F8t_cl.sg n u : bT D c) n) = fn u
    rw [ArtinGaloisProofs.F8t_cl.levelSingle_apply, Pi.single_eq_same]
  have hΨB : Ψ.comp Zn.bB = x := RingHom.ext fun a' => by
    show Ψ (algebraMap Zc.Z _ (algebraMap (WeightIwasawaAlgebra D b.c') Zc.Z a')) = x a'
    rw [hΨ]
    show y' (algebraMap (bN b hlev f hn hf).A (bN b hlev f hn hf).T a') = x a'
    rw [hy'def]
    exact ptT_algebraMap b hlev f hn hf x g hc a'
  refine ⟨Ψ, ⟨hΨB, hΨρ ▸ hev⟩, ?_⟩
  rintro yn ⟨hyB, hyE⟩
  have hyT : yn.comp Zn.bT = fn := ArtinGaloisProofs.FamilyInductionBase.evaluation_unique_of_isForm hS hform hyE hev
  have : Module.Finite (WeightIwasawaAlgebra D b.c') Zc.Z := hfin
  have : Algebra.Etale (WeightIwasawaAlgebra D b.c') (Localization.Away a) := het a ha
  have hagree : yn.comp (algebraMap Zc.Z (integralClosure Zc.Z (FractionRing Zc.Z))) =
      Ψ.comp (algebraMap Zc.Z (integralClosure Zc.Z (FractionRing Zc.Z))) :=
    ringHom_eq_of_adjoin (R := WeightIwasawaAlgebra D b.c') Zn.ρ Zn.gen _ _
      (show yn.comp Zn.bB = Ψ.comp Zn.bB from hyB.trans hΨB.symm)
      (show yn.comp Zn.bT = Ψ.comp Zn.bT from hyT.trans hΨρ.symm)
  have hd : IsDomain (WeightIwasawaAlgebra D b.c') := (ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c').1
  have hic : IsIntegrallyClosed (WeightIwasawaAlgebra D b.c') := (ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c').2
  refine @bar_unique (WeightIwasawaAlgebra D b.c') Zc.Z (Ql B.p) _ hd hic _ _ _ _ _ hinj a _ yn Ψ hagree ?_
  exact fun h => hψa ((hΨ a).symm.trans ((RingHom.congr_fun hagree a).symm.trans h))

end ArtinGaloisProofs.HidaGeneralisedEigenvectors
