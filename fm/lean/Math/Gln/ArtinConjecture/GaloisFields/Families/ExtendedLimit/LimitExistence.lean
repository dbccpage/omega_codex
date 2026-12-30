import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.QuotientElement
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

theorem eval_fin_poly {R K : Type} [CommRing R] [CommRing K] [Algebra R K] (d : ℕ) (a : ℕ → R) (z : K) :
    (X ^ d + ∑ i : Fin d, C (a i) * X ^ (i : ℕ)).eval₂ (algebraMap R K) z =
      z ^ d + ∑ i ∈ Finset.range d, algebraMap R K (a i) * z ^ i := by
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap R K (a i) * z ^ i)]

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

theorem root_z (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c)
    (P : (WeightIwasawaAlgebra D b.c')[X]) (hHm : HmE hIw hO hS Z Zn f s P = 0)
    (hnz : uE Z s P ∈ nonZeroDivisors (Z.ext (oW b.c'))) :
    ∃ z : FractionRing (Z.ext (oW b.c')),
      algebraMap _ (FractionRing (Z.ext (oW b.c'))) (uE Z s P) * z =
        algebraMap _ (FractionRing (Z.ext (oW b.c'))) (hE hIw hO hS Z Zn f s P) ∧
      z ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
        algebraMap _ (FractionRing (Z.ext (oW b.c'))) (Z.eR (oW b.c') (limitCoefficient hIw hO hS Zn f s i)) * z ^ i = 0 := by
  let K := FractionRing (Z.ext (oW b.c'))
  let u : nonZeroDivisors (Z.ext (oW b.c')) := ⟨uE Z s P, hnz⟩
  let z : K := IsLocalization.mk' K (hE hIw hO hS Z Zn f s P) u
  have hz : algebraMap _ K (uE Z s P) * z = algebraMap _ K (hE hIw hO hS Z Zn f s P) :=
    (mul_comm _ _).trans (IsLocalization.mk'_spec K _ u)
  let a : ℕ → K := fun i => algebraMap _ K (Z.eR (oW b.c') (limitCoefficient hIw hO hS Zn f s i))
  have hHK : algebraMap _ K (HmE hIw hO hS Z Zn f s P) =
      algebraMap _ K (hE hIw hO hS Z Zn f s P) ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
        a i * algebraMap _ K (hE hIw hO hS Z Zn f s P) ^ i * algebraMap _ K (uE Z s P) ^ (P.natDegree - i) := by
    unfold HmE
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_pow _ _ _) ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) rfl (map_pow _ _ _))) (map_pow _ _ _)))))
  have hrelK : algebraMap _ K (uE Z s P) ^ P.natDegree *
      (z ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, a i * z ^ i) = 0 := by
    exact (homog_id P.natDegree a (algebraMap _ K (uE Z s P)) z).trans ((congrArg (fun H : K =>
      H ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, a i * H ^ i * algebraMap _ K (uE Z s P) ^ (P.natDegree - i))
      hz).trans (hHK.symm.trans ((congrArg (algebraMap _ K) hHm).trans (map_zero _))))
  have hunit : IsUnit (algebraMap _ K (uE Z s P)) := IsLocalization.map_units K u
  exact ⟨z, hz, (hunit.pow _).mul_right_eq_zero.1 hrelK⟩

theorem exists_G0 (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c)
    (P : (WeightIwasawaAlgebra D b.c')[X]) (hHm : HmE hIw hO hS Z Zn f s P = 0)
    (hnz : uE Z s P ∈ nonZeroDivisors (Z.ext (oW b.c'))) (hic : IsIntegrallyClosed (Z.ext (oW b.c'))) :
    ∃ G, uE Z s P * G = hE hIw hO hS Z Zn f s P := by
  have hz := root_z hIw hO hS f s P hHm hnz
  have hint : IsIntegral (Z.ext (oW b.c')) hz.choose :=
    ⟨X ^ P.natDegree + ∑ i : Fin P.natDegree, C (Z.eR (oW b.c') (limitCoefficient hIw hO hS Zn f s i)) * X ^ (i : ℕ),
      monic_X_pow_add (degree_sum_fin_lt _),
      (eval_fin_poly P.natDegree (fun i => Z.eR (oW b.c') (limitCoefficient hIw hO hS Zn f s i)) _).trans hz.choose_spec.2⟩
  have hG := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨hG.choose, IsLocalization.injective (FractionRing (Z.ext (oW b.c'))) (le_refl _) ?_⟩
  exact (map_mul _ _ _).trans ((congrArg (algebraMap _ _ (uE Z s P) * ·) hG.choose_spec).trans hz.choose_spec.1)

theorem exists_G (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hNorm : TensorIntegrallyClosed) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hN2 : ArtinGalois.FA.NormalDomainTensorNormal)
    (hZ : 𝓕.IsGoodComponent Z)
    (hdens : ∀ h : Z.ext (oW b.c'), (∀ χ y Fs yn Y Yn, Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y h = 0) → h = 0)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hcoef : ∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') (tn Zn s n)).coeff i) (P.coeff i))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, Gd Zn s n ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    (hu : (derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)) ≠ 0) :
    ∃ G : Z.ext (oW b.c'), ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y (uE Z s P) ≠ 0 →
        ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y G) := by
  have hHm : HmE hIw hO hS Z Zn f s P = 0 :=
    hdens _ fun χ y Fs yn Y Yn hD => (datum_facts hIw hAlg hO hS hZ f s P hcoef hdeg hD).2
  have hN := hNorm hO hS hN2 B D c b 𝓕.A Z
  have hG := exists_G0 hIw hO hS f s P hHm (hN.2 _ hu) hN.1
  refine ⟨hG.choose, fun χ y Fs yn Y Yn hD hYu => ?_⟩
  have hex := (datum_facts hIw hAlg hO hS hZ f s P hcoef hdeg hD).1
  have hL := hex.choose_spec
  have e : hex.choose = Y hG.choose :=
    mul_left_cancel₀ hYu (hL.2.trans ((congrArg Y hG.choose_spec).symm.trans (map_mul Y _ _)))
  exact hasLim_eq hL.1 e

end ArtinGaloisProofs.UnramifiedIwasawaPoints
