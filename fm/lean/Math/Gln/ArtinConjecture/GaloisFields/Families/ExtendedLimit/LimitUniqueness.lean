import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.ClassicalDataExistence
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

theorem G_unique (hdens : ∀ h : Z.ext (oW b.c'), (∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y h = 0) → h = 0)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) {u u' G G' : Z.ext (oW b.c')}
    (hu : u ∈ nonZeroDivisors (Z.ext (oW b.c'))) (hu' : u' ∈ nonZeroDivisors (Z.ext (oW b.c')))
    (hG : ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y u ≠ 0 → ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y G))
    (hG' : ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y u' ≠ 0 → ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y G')) : G = G' := by
  have h0 : u * (u' * (G - G')) = 0 := hdens _ fun χ y Fs yn Y Yn hD => by
    have e : Y (u * (u' * (G - G'))) = Y u * (Y u' * (Y G - Y G')) :=
      (map_mul Y _ _).trans (congrArg (Y u * ·) ((map_mul Y _ _).trans (congrArg (Y u' * ·) (map_sub Y _ _))))
    refine e.trans ?_
    by_cases a : Y u = 0
    · exact (congrArg (· * (Y u' * (Y G - Y G'))) a).trans (zero_mul _)
    by_cases a' : Y u' = 0
    · exact (congrArg (Y u * ·) ((congrArg (· * (Y G - Y G')) a').trans (zero_mul _))).trans (mul_zero _)
    exact (congrArg (Y u * ·) ((congrArg (Y u' * ·)
      (sub_eq_zero.2 ((hG χ y Fs yn Y Yn hD a).unique (hG' χ y Fs yn Y Yn hD a')))).trans (mul_zero _))).trans
      (mul_zero _)
  have h1 := (mul_left_mem_nonZeroDivisors_eq_zero_iff hu).1 h0
  exact sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff hu').1 h1)

theorem G_at (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hNorm : TensorIntegrallyClosed) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hN2 : ArtinGalois.FA.NormalDomainTensorNormal)
    (hZ : 𝓕.IsGoodComponent Z) (hSep : ArtinGalois.Fam.F11_one.Sep 𝓕 Z Zn)
    (hdens : ∀ h : Z.ext (oW b.c'), (∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y h = 0) → h = 0)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (hA : 𝓕.ZAppr Z χ y Fs) :
    ∃ (u G : Z.ext (oW b.c')), u ∈ nonZeroDivisors (Z.ext (oW b.c')) ∧ (∀ Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p,
      Y.comp (Z.eL _) = (cstQ B.p).comp y → Y u ≠ 0) ∧
      ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y u ≠ 0 → ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y G) := by
  have hs := hSep χ y Fs hA
  have hP := hs.choose_spec
  have hsp := hP.choose_spec
  have hu : (derivative hP.choose).eval₂ Z.bB (Z.bT (𝓕.π hs.choose)) ≠ 0 := fun h0 =>
    hsp.2.2.1 (by rw [h0, map_zero])
  have hG := exists_G hIw hAlg hNorm hO hS hN2 hZ hdens f hs.choose hP.choose hsp.2.2.2.1 hsp.2.2.2.2 hu
  refine ⟨uE Z hs.choose hP.choose, hG.choose, (hNorm hO hS hN2 B D c b 𝓕.A Z).2 _ hu, fun Y hY => ?_, hG.choose_spec⟩
  have e : Y (uE Z hs.choose hP.choose) = cstQ B.p (y ((derivative hP.choose).eval₂ Z.bB (Z.bT (𝓕.π hs.choose)))) :=
    RingHom.congr_fun hY _
  rw [e]
  exact (map_ne_zero_iff _ (cstQ B.p).injective).2 hsp.2.2.1

end ArtinGaloisProofs.UnramifiedIwasawaPoints
