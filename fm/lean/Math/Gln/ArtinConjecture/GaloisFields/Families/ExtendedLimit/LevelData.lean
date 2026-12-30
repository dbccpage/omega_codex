import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.PolynomialBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

def Dat (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Z : Over b 𝓕.A) (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)) (χ : Arith D) (y : Z.bar →+* Ql B.p)
    (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
    (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]) : Prop :=
  𝓕.ZAppr Z χ y Fs ∧ Y.comp (Z.eL _) = (cstQ B.p).comp y ∧
    (∀ o : b.c'.WW, Y (Z.eR _ (algebraMap b.c'.WW _ o)) = o.1) ∧
    ∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) ∧
      (Yn n).comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) ∧
      ∀ o : b.c'.Br, Yn n ((Zn n).eR _ (algebraMap b.c'.Br _ o)) = o.1

theorem Dat.exW {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (h : Dat 𝓕 Z Zn χ y Fs yn Y Yn) : ExW (y.comp Z.bB) (Y.comp (Z.eR _)) := by
  refine ⟨RingHom.ext fun s => ?_, h.2.2.1⟩
  show Y (Z.eR _ (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (oW b.c') s)) = cstQ B.p (y (Z.bB s))
  rw [eR_mapCoeff_eq_eL_bB]
  exact RingHom.congr_fun h.2.1 (Z.bB s)

theorem Dat.eventually_isUnramifiedLinearExtension {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (h : Dat 𝓕 Z Zn χ y Fs yn Y Yn) : ∀ᶠ n in NatHyperfilter₂, IsUnramifiedLinearExtension (y.comp Z.bB) ((Yn n).comp ((Zn n).eR _)) := by
  filter_upwards [h.2.2.2] with n hn
  refine ⟨RingHom.ext fun s => ?_, hn.2.2⟩
  show Yn n ((Zn n).eR _ (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c') s)) = algebraMap (Ql B.p) ℂ_[B.p] (y (Z.bB s))
  rw [eR_mapCoeff_eq_eL_bB, ← RingHom.comp_apply, hn.2.1, RingHom.comp_apply, ← RingHom.comp_apply (yn n), hn.1.1]
  rfl

abbrev tn (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)) (s : bT D c) (n : ℕ) : (Zn n).Z := (Zn n).ρ (prT D c n s)

def Gd (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)) (s : bT D c) (n : ℕ) : Prop :=
  (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z

def qn (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (n : ℕ) :
    (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X] :=
  Classical.epsilon fun q : (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X] => Gd Zn s n →
    q.natDegree < (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree ∧
      (Zn n).eL _ (algebraMap (Zn n).Z (Zn n).bar (aeval (tn Zn s n) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))))) *
        f n = q.eval₂ ((Zn n).eR _) ((Zn n).eL _ (algebraMap (Zn n).Z (Zn n).bar (tn Zn s n)))

def Qn (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (n : ℕ) :
    (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X] :=
  Classical.epsilon fun Q : (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X] => Gd Zn s n →
    Q.Monic ∧ Q.natDegree = (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree ∧ Q.eval₂ ((Zn n).eR _) (f n) = 0

theorem mul_eq_eval2_qn (hAlg : DerivativeClearsDenominators) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) {n : ℕ}
    (h : Gd Zn s n) : (qn Zn f s n).natDegree < (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree ∧
      (Zn n).eL _ (algebraMap (Zn n).Z (Zn n).bar (aeval (tn Zn s n) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))))) *
        f n = (qn Zn f s n).eval₂ ((Zn n).eR _) ((Zn n).eL _ (algebraMap (Zn n).Z (Zn n).bar (tn Zn s n))) := by
  have ex := (hAlg hO hS B D c b (AbstractLevelHeckeAlgebra D c n) (Zn n) (tn Zn s n) h (f n)).1
  exact Classical.epsilon_spec (p := fun q : (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X] => Gd Zn s n →
    q.natDegree < (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree ∧
      (Zn n).eL _ (algebraMap (Zn n).Z (Zn n).bar (aeval (tn Zn s n) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))))) *
        f n = q.eval₂ ((Zn n).eR _) ((Zn n).eL _ (algebraMap (Zn n).Z (Zn n).bar (tn Zn s n))))
    (ex.imp fun _ hq _ => hq) h

theorem Qn_monic_natDegree_eq_and_eval2_eq_zero (hAlg : DerivativeClearsDenominators) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) {n : ℕ}
    (h : Gd Zn s n) : (Qn Zn f s n).Monic ∧
      (Qn Zn f s n).natDegree = (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree ∧
      (Qn Zn f s n).eval₂ ((Zn n).eR _) (f n) = 0 := by
  have ex := (hAlg hO hS B D c b (AbstractLevelHeckeAlgebra D c n) (Zn n) (tn Zn s n) h (f n)).2
  exact Classical.epsilon_spec (p := fun Q : (ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D))[X] => Gd Zn s n →
    Q.Monic ∧ Q.natDegree = (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree ∧ Q.eval₂ ((Zn n).eR _) (f n) = 0)
    (ex.imp fun _ hq _ => hq) h

def lim (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (c' : Coef B) (r : ℕ → ArtinSoluble.Iwasawa c'.Br (WeightGroup D)) :
    ArtinSoluble.Iwasawa c'.WW (WeightGroup D) :=
  ((hIw hO hS B D c').2.2.2.2.2 r).choose

theorem lim_spec (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) {c' : Coef B} (r : ℕ → ArtinSoluble.Iwasawa c'.Br (WeightGroup D))
    {x : WeightIwasawaAlgebra D c' →+* Ql B.p} {φ : ℕ → ArtinSoluble.Iwasawa c'.Br (WeightGroup D) →+* ℂ_[B.p]} {Φ : ArtinSoluble.Iwasawa c'.WW (WeightGroup D) →+* PadicComplexUltrapower B.p}
    (hx : IsFiniteOrderCharacterPoint x) (hφ : ∀ᶠ n in NatHyperfilter₂, IsUnramifiedLinearExtension x (φ n)) (hΦ : ExW x Φ) :
    ArtinSoluble.Ultra.HasLim (fun n => φ n (r n)) (Φ (lim hIw hO hS c' r)) :=
  ((hIw hO hS B D c').2.2.2.2.2 r).choose_spec x φ Φ hx hφ hΦ

end ArtinGaloisProofs.UnramifiedIwasawaPoints
