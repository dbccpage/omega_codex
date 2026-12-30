import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.ClassicalValues
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

theorem hasLim_eq {F : Type} [NormedField F] {a : ℕ → F} {z w : ArtinSoluble.Ultra F} (h : ArtinSoluble.Ultra.HasLim a z)
    (e : z = w) : ArtinSoluble.Ultra.HasLim a w := e ▸ h

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

theorem ev_good (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hdeg : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (hD : Dat 𝓕 Z Zn χ y Fs yn Y Yn) : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).natDegree = P.natDegree ∧
      (yn n).comp (Zn n).bB = y.comp Z.bB ∧
      (Yn n).comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) ∧
      IsUnramifiedLinearExtension (y.comp Z.bB) ((Yn n).comp ((Zn n).eR _)) := by
  filter_upwards [hdeg, hD.2.2.2, hD.eventually_isUnramifiedLinearExtension] with n h1 h2 h3
  exact ⟨h1.1, h1.1.trans h1.2.symm, h2.1.1, h2.2.1, h3⟩

theorem lim_U (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hcoef : ∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).coeff i) (P.coeff i))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (hD : Dat 𝓕 Z Zn χ y Fs yn Y Yn) :
    ArtinSoluble.Ultra.HasLim (fun n => Yn n ((Zn n).eL _ (algebraMap _ _
      (aeval (tn Zn s n) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))))))) (Y (uE Z s P)) := by
  have hx : IsFiniteOrderCharacterPoint (y.comp Z.bB) := isCh_comp_of_approximable hS hZ hD.1
  have hG := ev_good s P hdeg hD
  have ha : ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (yn n (algebraMap _ _ (tn Zn s n))))
      (cstQ B.p (y (Z.bT (𝓕.π s)))) := hasLim_hecke_values hS hD.1 (hD.2.2.2.mono fun _ h => h.1) s
  have e1 : Y (uE Z s P) = cstQ B.p ((derivative P).eval₂ (y.comp Z.bB) (y (Z.bT (𝓕.π s)))) :=
    (RingHom.congr_fun hD.2.1 _).trans (congrArg (cstQ B.p) (y_eval Z y _ _))
  refine hasLim_eq ?_ e1.symm
  refine (limit_eval hIw hO hS hx (P.natDegree + 1)
    (pn := fun n => derivative (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))) ?_ ?_ ?_ ha).congr ?_
  · filter_upwards [hG] with n hn
    have := natDegree_derivative_le (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))
    omega
  · have := natDegree_derivative_le P
    omega
  · intro i
    simp only [coeff_derivative]
    exact iwLim_mul_const (hcoef (i + 1)) _
  · filter_upwards [hG] with n hn
    refine Eq.symm ((RingHom.congr_fun hn.2.2.2.1 _).trans ?_)
    exact congrArg (algebraMap (Ql B.p) ℂ_[B.p]) ((yn_aeval _ _ _ _).trans (congrArg (fun g : WeightIwasawaAlgebra D b.c' →+* Ql B.p =>
      (derivative (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))).eval₂ g (yn n (algebraMap _ _ (tn Zn s n)))) hn.2.2.1))

theorem lim_H (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hcoef : ∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).coeff i) (P.coeff i))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (hD : Dat 𝓕 Z Zn χ y Fs yn Y Yn) :
    ArtinSoluble.Ultra.HasLim (fun n => Yn n ((qn Zn f s n).eval₂ ((Zn n).eR _)
      ((Zn n).eL _ (algebraMap _ _ (tn Zn s n))))) (Y (hE hIw hO hS Z Zn f s P)) := by
  have hx : IsFiniteOrderCharacterPoint (y.comp Z.bB) := isCh_comp_of_approximable hS hZ hD.1
  have hG := ev_good s P hdeg hD
  have ha : ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (yn n (algebraMap _ _ (tn Zn s n))))
      (cstQ B.p (y (Z.bT (𝓕.π s)))) := hasLim_hecke_values hS hD.1 (hD.2.2.2.mono fun _ h => h.1) s
  have hYt : Y (Z.eL _ (Z.bT (𝓕.π s))) = cstQ B.p (y (Z.bT (𝓕.π s))) := RingHom.congr_fun hD.2.1 _
  have e2 : Y (hE hIw hO hS Z Zn f s P) = ∑ i ∈ Finset.range P.natDegree,
      (Y.comp (Z.eR _)) (rq hIw hO hS Zn f s i) * cstQ B.p (y (Z.bT (𝓕.π s))) ^ i := by
    unfold hE
    exact (map_sum Y _ _).trans (Finset.sum_congr rfl fun i _ => (map_mul Y _ _).trans
      (congrArg₂ (· * ·) rfl ((map_pow Y _ _).trans (congrArg (· ^ i) hYt))))
  refine hasLim_eq ?_ e2.symm
  refine (hasLim_sum_pow P.natDegree
    (c := fun n i => ((Yn n).comp ((Zn n).eR _)) ((qn Zn f s n).coeff i))
    (cl := fun i => (Y.comp (Z.eR _)) (rq hIw hO hS Zn f s i))
    (fun i _ => lim_spec hIw hO hS (fun n => (qn Zn f s n).coeff i) hx hD.eventually_isUnramifiedLinearExtension hD.exW) ha).congr ?_
  filter_upwards [hG] with n hn
  have hq := (mul_eq_eval2_qn hAlg hO hS f s hn.1).1
  rw [hn.2.1] at hq
  refine Eq.symm ((Polynomial.hom_eval₂ _ _ _ _).trans ?_)
  refine (eval₂_eq_sum_range' _ hq _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg₂ (· * ·) rfl (congrArg (· ^ i) (RingHom.congr_fun hn.2.2.2.1 _))

theorem ev_rel (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hcoef : ∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).coeff i) (P.coeff i))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (hD : Dat 𝓕 Z Zn χ y Fs yn Y Yn) :
    ∀ᶠ n in NatHyperfilter₂, (fun n => Yn n ((Zn n).eL _ (algebraMap _ _
      (aeval (tn Zn s n) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n))))))) n * Yn n (f n) = (fun n => Yn n ((qn Zn f s n).eval₂ ((Zn n).eR _)
      ((Zn n).eL _ (algebraMap _ _ (tn Zn s n))))) n := by
  filter_upwards [ev_good s P hdeg hD] with n hn
  exact (map_mul (Yn n) _ _).symm.trans (congrArg (Yn n) (mul_eq_eval2_qn hAlg hO hS f s hn.1).2)

theorem ev_Q (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hcoef : ∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).coeff i) (P.coeff i))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (hD : Dat 𝓕 Z Zn χ y Fs yn Y Yn) :
    ∀ᶠ n in NatHyperfilter₂, Yn n (f n) ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
      ((Yn n).comp ((Zn n).eR _)) ((Qn Zn f s n).coeff i) * Yn n (f n) ^ i = 0 ∧
      ∀ i, ‖((Yn n).comp ((Zn n).eR _)) ((Qn Zn f s n).coeff i)‖ ≤ 1 := by
  have hx : IsFiniteOrderCharacterPoint (y.comp Z.bB) := isCh_comp_of_approximable hS hZ hD.1
  filter_upwards [ev_good s P hdeg hD] with n hn
  refine ⟨?_, fun i => (hIw hO hS B D b.c').2.2.2.1 _ hx _ hn.2.2.2.2 _⟩
  have hQs := Qn_monic_natDegree_eq_and_eval2_eq_zero hAlg hO hS f s hn.1
  have hm := hQs.1
  have hd : (Qn Zn f s n).natDegree = P.natDegree := hQs.2.1.trans hn.2.1
  have h0 := hQs.2.2
  have h1 : (Qn Zn f s n).eval₂ ((Yn n).comp ((Zn n).eR _)) (Yn n (f n)) = 0 :=
    (Polynomial.hom_eval₂ (Qn Zn f s n) ((Zn n).eR (integersToCompletedUnramified b.c')) (Yn n) (f n)).symm.trans
      ((congrArg (Yn n) h0).trans (map_zero (Yn n)))
  have h2 := (eval₂_eq_sum_range' _ (by omega : (Qn Zn f s n).natDegree < P.natDegree + 1) _).symm.trans h1
  rw [Finset.sum_range_succ] at h2
  have hc : (Qn Zn f s n).coeff P.natDegree = 1 := hd ▸ hm.coeff_natDegree
  have e : ((Yn n).comp ((Zn n).eR _)) ((Qn Zn f s n).coeff P.natDegree) = 1 := (congrArg _ hc).trans (map_one _)
  linear_combination h2 - Yn n (f n) ^ P.natDegree * e

end ArtinGaloisProofs.UnramifiedIwasawaPoints
