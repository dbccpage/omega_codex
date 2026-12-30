import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open scoped TensorProduct
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

section gen
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c}

theorem eR_mapCoeff_eq_eL_bB {T : Type} [CommRing T] (W : Over b T) {R : Type} [CommRing R] (f : b.c'.O →+* R)
    (s : WeightIwasawaAlgebra D b.c') : W.eR f (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f s) = W.eL f (W.bB s) := by
  have h1 : (show Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f) from ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f s) =
      s • (1 : Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f)) :=
    Algebra.algebraMap_eq_smul_one (A := Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f)) s
  have h2 : (show Via W.bB from W.bB s) = s • (1 : Via W.bB) :=
    Algebra.algebraMap_eq_smul_one (A := Via W.bB) s
  have e1 : W.eR f (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f s) = (1 : Via W.bB) ⊗ₜ[WeightIwasawaAlgebra D b.c']
      (show Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f) from ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f s) := rfl
  have e2 : W.eL f (W.bB s) = (show Via W.bB from W.bB s) ⊗ₜ[WeightIwasawaAlgebra D b.c']
      (1 : Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f)) := rfl
  refine e1.trans (((congrArg (TensorProduct.tmul (WeightIwasawaAlgebra D b.c') (1 : Via W.bB)) h1).trans
    (TensorProduct.smul_tmul _ _ _).symm).trans ((congrArg (fun z => TensorProduct.tmul (WeightIwasawaAlgebra D b.c') z
      (1 : Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) f))) h2.symm).trans e2.symm))

theorem isCh_comp_of_approximable (hS : WeightRingProperties) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {Z : Over b 𝓕.A}
    (hZ : 𝓕.IsGoodComponent Z) {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (h : 𝓕.ZAppr Z χ y Fs) :
    IsFiniteOrderCharacterPoint (y.comp Z.bB) := by
  refine ⟨h.1, fun g => ?_⟩
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  have e1 : Z.bB (f (ArtinSoluble.Iwasawa.of c.O (g, 1))) = Z.bT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A (ArtinSoluble.Iwasawa.of c.O (g, 1))) := by
    show algebraMap Z.Z Z.bar (algebraMap _ Z.Z (f _)) = algebraMap Z.Z Z.bar (Z.ρ _)
    rw [hZ.1 f hf]
  have e2 : f (ArtinSoluble.Iwasawa.of c.O (g, 1)) = ArtinSoluble.Iwasawa.of b.c'.O g := by
    rw [ArtinGaloisProofs.ClassicalPointsDense.isTo_of hf]
    simp
  have e3 : y (Z.bT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A (ArtinSoluble.Iwasawa.of c.O (g, 1)))) = (χ.μ g : Ql B.p) * χ.δ 1 :=
    h.2.2.2.1.2.1 (g, 1)
  show IsOfFinOrder (y (Z.bB (ArtinSoluble.Iwasawa.of b.c'.O g)))
  rw [← e2, e1, e3, map_one, Units.val_one, mul_one]
  obtain ⟨m, hm, hμ⟩ := isOfFinOrder_iff_pow_eq_one.1 h.2.2.1
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩
  have : χ.μ g ^ m = 1 := DFunLike.congr_fun hμ g
  rw [← Units.val_pow_eq_pow_val, this, Units.val_one]

end gen

section lim
variable {F : Type} [NormedField F]

theorem hasLim_sum_pow (N : ℕ) {c : ℕ → ℕ → F} {cl : ℕ → ArtinSoluble.Ultra F} {a : ℕ → F} {z : ArtinSoluble.Ultra F}
    (hc : ∀ i < N, ArtinSoluble.Ultra.HasLim (fun n => c n i) (cl i)) (ha : ArtinSoluble.Ultra.HasLim a z) :
    ArtinSoluble.Ultra.HasLim (fun n => ∑ i ∈ Finset.range N, c n i * a n ^ i) (∑ i ∈ Finset.range N, cl i * z ^ i) :=
  ArtinSoluble.Ultra.HasLim.sum _ fun i hi => (hc i (Finset.mem_range.1 hi)).mul (ha.pow i)

end lim

theorem hasLim_of_tendsto {p : ℕ} [Fact p.Prime] {a : ℕ → PadicAlgCl p} {v : PadicAlgCl p}
    (h : Tendsto a (hyperfilter ℕ) (𝓝 v)) :
    ArtinSoluble.Ultra.HasLim (fun n => algebraMap (PadicAlgCl p) ℂ_[p] (a n)) (cstQ p v) := by
  show ArtinSoluble.Ultra.HasLim _ (algebraMap ℂ_[p] (PadicComplexUltrapower p) (algebraMap (PadicAlgCl p) ℂ_[p] v))
  rw [ArtinSoluble.Ultra.hasLim_const_iff, tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  refine h.congr fun n => ?_
  rw [← map_sub]
  exact (PadicComplex.norm_extends p _).symm

end ArtinGaloisProofs.UnramifiedIwasawaPoints
