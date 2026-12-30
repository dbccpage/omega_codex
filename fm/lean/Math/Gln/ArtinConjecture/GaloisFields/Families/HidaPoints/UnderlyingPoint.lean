import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.Slices
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CoefficientRingNorms
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebras.FiniteOrderFactorization
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaFiniteOrderFactorization
open ArtinSoluble ArtinSoluble.Iwasawa ArtinGalois.Fam Polynomial
open DworkFamily.St (Ql)
open scoped TensorProduct

section ov
variable {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c} {T : Type} [CommRing T]

theorem eL_bB_eq_eR_mapCoeff (Z : Over b T) {R : Type} [CommRing R] (f : b.c'.O →+* R) (s : WeightIwasawaAlgebra D b.c') :
    Z.eL f (Z.bB s) = Z.eR f (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f s) :=
  Algebra.TensorProduct.tmul_one_eq_one_tmul (R := WeightIwasawaAlgebra D b.c') (A := Via Z.bB)
    (B := Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f)) s

theorem constantEmbedding_injective (p : ℕ) [Fact p.Prime] : Function.Injective (cstQ p) := (cstQ p).injective

theorem finOrder_mem (p : ℕ) [Fact p.Prime] {ζ : PadicComplexUltrapower p} (h : IsOfFinOrder ζ) : ζ ∈ (cstQ p).range := by
  obtain ⟨n, hn, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 h
  have h1 : (X ^ n - C (1 : Ql p)) ≠ 0 := X_pow_sub_C_ne_zero hn 1
  exact root_mem_range (cstQ p) (X ^ n - C 1) h1 (by simp [e])
end ov

set_option maxHeartbeats 800000
section pt
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c} (Sl : Slice a b) (Z : Over b 𝓕.A)
  (z : Z.ext (oW b.c') →+* Sl.Λ) (x : Sl.Λ →+* PadicComplexUltrapower B.p)

def slicePointWeightMap : WeightIwasawaAlgebra D b.c' →+* PadicComplexUltrapower B.p :=
  ((x.comp (algebraMap (A.IW b.c') Sl.Λ)).comp (iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1)).comp (mapCoeff (WeightGroup D) (oW b.c'))

theorem slicePointWeightMap_of (g : WeightGroup D) : slicePointWeightMap Sl x (of _ g) = x (algebraMap _ Sl.Λ (of b.c'.WW (a.j g))) := by
  simp [slicePointWeightMap, iwasawaAlgebraMap, push_of]; rfl

theorem slicePointWeightMap_algebraMap (o : b.c'.O) :
    slicePointWeightMap Sl x (algebraMap _ _ o) = x (algebraMap _ Sl.Λ (algebraMap b.c'.WW (A.IW b.c') (oW b.c' o))) := by
  simp [slicePointWeightMap, iwasawaAlgebraMap]

def theta : Z.bar →+* PadicComplexUltrapower B.p := (x.comp z).comp (Z.eL (oW b.c'))

theorem theta_apply (e : Z.bar) : theta Sl Z z x e = x (z (Z.eL (oW b.c') e)) := rfl

variable {Sl x}

theorem isOfFinOrder_slicePointWeightMap_of (hx : Sl.IsFiniteOrderSlicePoint x) (g : WeightGroup D) : IsOfFinOrder (slicePointWeightMap Sl x (of _ g)) := by
  rw [slicePointWeightMap_of]; exact hx.2 (a.j g)

theorem slicePointWeightMap_algebraMap_eq_const (hx : Sl.IsFiniteOrderSlicePoint x) (o : b.c'.O) : slicePointWeightMap Sl x (algebraMap _ _ o) = cstQ B.p (o : Ql B.p) := by
  rw [slicePointWeightMap_algebraMap, hx.1]; rfl

theorem slicePointWeightMap_mem_range_const (hx : Sl.IsFiniteOrderSlicePoint x) (s : WeightIwasawaAlgebra D b.c') : slicePointWeightMap Sl x s ∈ (cstQ B.p).range := by
  haveI := ArtinGaloisProofs.f6_64.WeightGroup_isFiniteZpModule D
  haveI := ArtinGaloisProofs.f6_64.CoefficientRing_pComplete b.c'
  exact mem_of_factor (p := B.p) (slicePointWeightMap Sl x) (isOfFinOrder_slicePointWeightMap_of hx) _ (fun o => RingHom.mem_range.2 ⟨_, (slicePointWeightMap_algebraMap_eq_const hx o).symm⟩)
    (fun g => finOrder_mem _ (isOfFinOrder_slicePointWeightMap_of hx g)) s

variable {Z z}
variable (hzR : ∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u))
include hzR

theorem theta_weight_eq_slicePointWeightMap (s : WeightIwasawaAlgebra D b.c') : theta Sl Z z x (Z.bB s) = slicePointWeightMap Sl x s := by
  rw [theta_apply, eL_bB_eq_eR_mapCoeff Z (oW b.c') s, hzR]; simp only [slicePointWeightMap, RingHom.comp_apply]

variable (hx : Sl.IsFiniteOrderSlicePoint x) {yx : 𝓕.TT →+* Ql B.p} (hext : 𝓕.Ext yx (x.comp Sl.s))
  (hzL : ∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t)))
include hx hext hzL

omit hzR hx in
theorem theta_hecke_eq_const (t : 𝓕.A) : theta Sl Z z x (Z.bT t) = cstQ B.p (yx (algebraMap _ _ t)) := by
  rw [theta_apply, hzL]; exact hext.1 _

theorem theta_Z (w : Z.Z) : theta Sl Z z x (algebraMap Z.Z Z.bar w) ∈ (cstQ B.p).range := by
  have hw : w ∈ Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range Z.ρ) := Z.gen ▸ Algebra.mem_top
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨t, rfl⟩ := hw
    exact RingHom.mem_range.2 ⟨_, (theta_hecke_eq_const hext hzL t).symm⟩
  | algebraMap s =>
    have := theta_weight_eq_slicePointWeightMap hzR (x := x) s
    exact (show theta Sl Z z x (Z.bB s) = _ from this) ▸ slicePointWeightMap_mem_range_const hx s
  | add w w' _ _ h h' => rw [map_add, map_add]; exact Subring.add_mem _ h h'
  | mul w w' _ _ h h' => rw [map_mul, map_mul]; exact Subring.mul_mem _ h h'

theorem theta_mem (e : Z.bar) : theta Sl Z z x e ∈ (cstQ B.p).range := by
  obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := Z.Z) e
  refine integral_mem_range (cstQ B.p) (P.map ((theta Sl Z z x).comp (algebraMap Z.Z Z.bar))) (hPm.map _)
    (fun i => ?_) ?_
  · rw [coeff_map]; exact theta_Z hzR hx hext hzL _
  · rw [eval_map, ← hom_eval₂, hP, map_zero]

theorem y_ex : ∃ y : Z.bar →+* Ql B.p, (x.comp z).comp (Z.eL (oW b.c')) = (cstQ B.p).comp y ∧
    y.comp Z.bT = yx.comp (algebraMap 𝓕.A 𝓕.TT) ∧ (∀ s, cstQ B.p (y (Z.bB s)) = slicePointWeightMap Sl x s) ∧
    ∀ o : b.c'.O, y (Z.bB (algebraMap b.c'.O _ o)) = o := by
  have hmem : ∀ e, theta Sl Z z x e ∈ (cstQ B.p).range := theta_mem hzR hx hext hzL
  let eq : Ql B.p ≃+* (cstQ B.p).range :=
    RingEquiv.ofBijective (cstQ B.p).rangeRestrict ⟨fun u v h => constantEmbedding_injective B.p (congrArg Subtype.val h),
      (cstQ B.p).rangeRestrict_surjective⟩
  let y : Z.bar →+* Ql B.p := eq.symm.toRingHom.comp ((theta Sl Z z x).codRestrict _ hmem)
  have hy : ∀ e, cstQ B.p (y e) = theta Sl Z z x e := fun e => by
    have := congrArg Subtype.val (eq.apply_symm_apply ((theta Sl Z z x).codRestrict _ hmem e))
    exact this
  refine ⟨y, RingHom.ext fun e => (hy e).symm, RingHom.ext fun t => constantEmbedding_injective B.p ?_, fun s => ?_, fun o => ?_⟩
  · rw [RingHom.comp_apply, hy]; exact theta_hecke_eq_const hext hzL t
  · rw [hy]; exact theta_weight_eq_slicePointWeightMap hzR s
  · refine constantEmbedding_injective B.p ?_
    rw [hy]; exact (theta_weight_eq_slicePointWeightMap hzR _).trans (slicePointWeightMap_algebraMap_eq_const hx o)
end pt

end ArtinGaloisProofs.IwasawaFiniteOrderFactorization
