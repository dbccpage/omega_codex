import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.EigensystemCount
import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.Statements
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

section lvl
variable (b : FiniteOrderDiamondBase D c) (n : ℕ)

theorem liftD_mul (d1 d2 : DiamondGroupModPow D n) : ∃ k : Fin D.r → ℤ_[B.p],
    diamondRepresentativeLift (D := D) d1 * diamondRepresentativeLift d2 = diamondRepresentativeLift (d1 * d2) * Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • k) := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero⟩
  refine ⟨fun i => (((Multiplicative.toAdd d1 i).val + (Multiplicative.toAdd d2 i).val) / B.p ^ n : ℕ), ?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  simp only [diamondRepresentativeLift, toAdd_mul, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_add]
  have h := Nat.mod_add_div ((Multiplicative.toAdd d1 i).val + (Multiplicative.toAdd d2 i).val) (B.p ^ n)
  have h' : (((Multiplicative.toAdd d1 i).val + (Multiplicative.toAdd d2 i).val : ℕ) : ℤ_[B.p]) =
      (((((Multiplicative.toAdd d1 i).val + (Multiplicative.toAdd d2 i).val) % B.p ^ n : ℕ) +
        B.p ^ n * (((Multiplicative.toAdd d1 i).val + (Multiplicative.toAdd d2 i).val) / B.p ^ n) : ℕ) : ℤ_[B.p]) := by
    rw [h]
  push_cast at h' ⊢
  exact h'

def deltaOnLevelQuotient (d : DiamondGroupModPow D n) : WeightIwasawaAlgebra D b.c' := algebraMap b.c'.O (WeightIwasawaAlgebra D b.c') (b.δ (diamondRepresentativeLift d) : b.c'.O)

theorem dNf_one : deltaOnLevelQuotient b n 1 = 1 := by
  have h1 : diamondRepresentativeLift (D := D) (1 : DiamondGroupModPow D n) = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    simp only [diamondRepresentativeLift, toAdd_ofAdd, toAdd_one, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  have h2 : ((b.δ (diamondRepresentativeLift (1 : DiamondGroupModPow D n)) : b.c'.O)) = 1 := by rw [h1, map_one, Units.val_one]
  unfold deltaOnLevelQuotient
  rw [h2, map_one]

variable {n} in
theorem dNf_mul (hlev : ∀ x : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1)
    (d1 d2 : DiamondGroupModPow D n) : deltaOnLevelQuotient b n (d1 * d2) = deltaOnLevelQuotient b n d1 * deltaOnLevelQuotient b n d2 := by
  obtain ⟨k, hk⟩ := liftD_mul n d1 d2
  have : b.δ (diamondRepresentativeLift (d1 * d2)) = b.δ (diamondRepresentativeLift d1) * b.δ (diamondRepresentativeLift d2) := by
    calc b.δ (diamondRepresentativeLift (d1 * d2)) = b.δ (diamondRepresentativeLift (d1 * d2)) * b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • k)) := by
          rw [hlev k, mul_one]
      _ = b.δ (diamondRepresentativeLift (d1 * d2) * Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • k)) := (map_mul b.δ _ _).symm
      _ = b.δ (diamondRepresentativeLift d1 * diamondRepresentativeLift d2) := by rw [hk]
      _ = b.δ (diamondRepresentativeLift d1) * b.δ (diamondRepresentativeLift d2) := map_mul b.δ _ _
  unfold deltaOnLevelQuotient
  rw [this, Units.val_mul, map_mul]

variable {n} (hlev : ∀ x : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1)

def dN : DiamondGroupModPow D n →* WeightIwasawaAlgebra D b.c' where
  toFun := deltaOnLevelQuotient b n
  map_one' := dNf_one b n
  map_mul' := dNf_mul b hlev

variable (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c')

def sN : LevelWeightDiamondAlgebra D c n →+* WeightIwasawaAlgebra D b.c' :=
  MonoidAlgebra.liftNCRingHom (f.comp (inW D c)) (dN b hlev) fun _ _ => Commute.all _ _

theorem sN_eq_sum_coeff_mul (σ : LevelWeightDiamondAlgebra D c n) : sN b hlev f σ =
    ∑ e : DiamondGroupModPow D n, f (inW D c ((show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from σ).coeff e)) * deltaOnLevelQuotient b n e := by
  have h : sN b hlev f σ = (Finsupp.liftAddHom fun x => (AddMonoidHom.mulRight (dN b hlev x)).comp
      ((f.comp (inW D c) : WeightIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') : WeightIwasawaAlgebra D c →+ WeightIwasawaAlgebra D b.c'))
      (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from σ).coeff := rfl
  rw [h, Finsupp.liftAddHom_apply, Finsupp.sum_fintype]
  · rfl
  · intro e; simp

theorem sN_eq_liftS (hf : b.IsTo f) (σ : LevelWeightDiamondAlgebra D c n) : sN b hlev f σ = f (liftLevelToIwasawa D c σ) := by
  rw [sN_eq_sum_coeff_mul, liftLevelToIwasawa, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, hf.2]
  rfl

variable (hn : 1 ≤ n) (hf : b.IsTo f)

def bN : Bse D c where
  A := WeightIwasawaAlgebra D b.c'
  s := (sN b hlev f).comp (Pi.evalRingHom (fun k => LevelWeightDiamondAlgebra D c k) n)
  kind := Or.inr ⟨b, RingEquiv.refl _, f, hf, Or.inr ⟨n, hn, hlev, fun x => sN_eq_liftS b hlev f hf (x n)⟩⟩

theorem bN_has_level : (bN b hlev f hn hf).Lvl n := ⟨b, RingEquiv.refl _, f, hf, hlev, fun x => sN_eq_liftS b hlev f hf (x n)⟩

end lvl

theorem incl_levelwiseAlgebraMap (bb : Bse D c) (s : bS D c) : bb.incl (levelwiseAlgebraMap D c s) = algebraMap bb.A bb.T (bb.s s) :=
  ((Algebra.TensorProduct.includeRight : bT D c →ₐ[bS D c] bb.T).commutes s).trans
    (IsScalarTower.algebraMap_apply (bS D c) bb.A bb.T s)

section lvl2
variable (b : FiniteOrderDiamondBase D c) {n : ℕ} (hlev : ∀ x : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1)
  (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hn : 1 ≤ n) (hf : b.IsTo f)

theorem incl_ind : (bN b hlev f hn hf).incl (ind {n}) = 1 := by
  rw [← ArtinGaloisProofs.F8t_cl.levelwiseAlgebraMap_indicator, incl_levelwiseAlgebraMap]
  have : (bN b hlev f hn hf).s ((levelIndicator {n} : bS D c)) = 1 := by
    show sN b hlev f (((levelIndicator {n} : bS D c) : bS D c) n) = 1
    have h : ((levelIndicator {n} : bS D c) : bS D c) n = 1 := by simp [levelIndicator]
    rw [h, map_one]
  rw [this, map_one]

theorem incl_eq (t : bT D c) : (bN b hlev f hn hf).incl t = (bN b hlev f hn hf).incl (ArtinGaloisProofs.F8t_cl.sg n (t n)) := by
  rw [← ArtinGaloisProofs.F8t_cl.mul_ind_single, map_mul, incl_ind, mul_one]

def ρN : AbstractLevelHeckeAlgebra D c n →+* (bN b hlev f hn hf).T where
  toFun u := (bN b hlev f hn hf).incl (ArtinGaloisProofs.F8t_cl.sg n u)
  map_one' := by rw [ArtinGaloisProofs.F8t_cl.levelSingle_one, incl_ind]
  map_mul' x y := by rw [ArtinGaloisProofs.F8t_cl.levelMap_mul, map_mul]
  map_zero' := by rw [ArtinGaloisProofs.F8t_cl.levelSingle_zero, map_zero]
  map_add' x y := by rw [ArtinGaloisProofs.F8t_cl.levelSingle_add, map_add]

theorem rhoN_prT_eq_incl (t : bT D c) : ρN b hlev f hn hf (prT D c n t) = (bN b hlev f hn hf).incl t :=
  (incl_eq b hlev f hn hf t).symm

end lvl2
end ArtinGaloisProofs.HidaGeneralisedEigenvectors
