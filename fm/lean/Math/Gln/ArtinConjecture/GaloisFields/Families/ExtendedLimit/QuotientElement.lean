import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.HomogeneousRelation
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

theorem homog_id {K : Type} [CommRing K] (d : ℕ) (c : ℕ → K) (U F : K) :
    U ^ d * (F ^ d + ∑ i ∈ Finset.range d, c i * F ^ i) =
      (U * F) ^ d + ∑ i ∈ Finset.range d, c i * (U * F) ^ i * U ^ (d - i) := by
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i hi => ?_)
  have hi' : i ≤ d := (Finset.mem_range.1 hi).le
  have e : U ^ d = U ^ i * U ^ (d - i) := by rw [← pow_add]; congr 1; omega
  rw [e]
  ring

theorem homog' {K : Type} [CommRing K] (d : ℕ) (c : ℕ → K) (U F H : K) (hUF : U * F = H)
    (h : F ^ d + ∑ i ∈ Finset.range d, c i * F ^ i = 0) :
    H ^ d + ∑ i ∈ Finset.range d, c i * H ^ i * U ^ (d - i) = 0 := by
  rw [← hUF, ← homog_id, h, mul_zero]

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

theorem datum_facts (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hcoef : ∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).coeff i) (P.coeff i))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p} {Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (hD : Dat 𝓕 Z Zn χ y Fs yn Y Yn) :
    (∃ L, ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) L ∧ Y (uE Z s P) * L = Y (hE hIw hO hS Z Zn f s P)) ∧
      Y (HmE hIw hO hS Z Zn f s P) = 0 := by
  have hx : IsFiniteOrderCharacterPoint (y.comp Z.bB) := isCh_comp_of_approximable hS hZ hD.1
  have hU := lim_U hIw hAlg hO hS hZ f s P hcoef hdeg hD
  have hH := lim_H hIw hAlg hO hS hZ f s P hcoef hdeg hD
  have hrel := ev_rel hIw hAlg hO hS hZ f s P hcoef hdeg hD
  have hQ := ev_Q hIw hAlg hO hS hZ f s P hcoef hdeg hD
  have hB : ∀ᶠ n in NatHyperfilter₂, ‖Yn n (f n)‖ ≤ 1 :=
    hQ.mono fun n h => norm_le_one_of_root P.natDegree
      (fun i => ((Yn n).comp ((Zn n).eR (integersToCompletedUnramified b.c'))) ((Qn Zn f s n).coeff i)) (Yn n (f n)) (fun i _ => h.2 i) h.1
  have hex := ArtinSoluble.Ultra.exists_hasLim (F := ℂ_[B.p]) (a := fun n => Yn n (f n)) (C := 1) hB
  have hL := hex.choose_spec
  refine ⟨⟨hex.choose, hL, ((hU.mul hL).congr hrel).unique hH⟩, ?_⟩
  have hlim := (hH.pow P.natDegree).add (ArtinSoluble.Ultra.HasLim.sum (Finset.range P.natDegree) fun i _ =>
    ((lim_spec hIw hO hS (fun n => (Qn Zn f s n).coeff i) hx hD.eventually_isUnramifiedLinearExtension hD.exW).mul (hH.pow i)).mul
      (hU.pow (P.natDegree - i)))
  have e3 : Y (HmE hIw hO hS Z Zn f s P) = Y (hE hIw hO hS Z Zn f s P) ^ P.natDegree +
      ∑ i ∈ Finset.range P.natDegree, (Y.comp (Z.eR _)) (limitCoefficient hIw hO hS Zn f s i) *
        Y (hE hIw hO hS Z Zn f s P) ^ i * Y (uE Z s P) ^ (P.natDegree - i) := by
    unfold HmE
    exact (map_add Y _ _).trans (congrArg₂ (· + ·) (map_pow Y _ _) ((map_sum Y _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_mul Y _ _).trans (congrArg₂ (· * ·)
        ((map_mul Y _ _).trans (congrArg₂ (· * ·) rfl (map_pow Y _ _))) (map_pow Y _ _)))))
  refine e3.trans (hlim.unique (ArtinSoluble.Ultra.HasLim.zero.congr ?_))
  filter_upwards [hQ, hrel] with n hq hr
  exact (homog' P.natDegree _ _ _ _ hr hq.1).symm

end ArtinGaloisProofs.UnramifiedIwasawaPoints
