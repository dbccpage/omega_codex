import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.Characters
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

variable {B : Base} {D : Datum B} (A : F0 D) {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S)

include f in
theorem toGQ_mem_gal_of_mem {g : 𝔾 B.p} (hg : g ∈ S.K) : toAbsoluteGalois B.p g ∈ Gal D.K := (f.K g).1 hg

include f in
theorem act_eq {g : 𝔾 B.p} (hg : g ∈ S.K) (b : ZMod B.p) : S.act g b = affineIndexAction A (toAbsoluteGalois B.p g) b := by
  simp only [Setting.act, affineIndexAction, f.rot g (S.K_le_F hg), f.ω g]

omit f in
theorem rot_one : S.rot 1 = 0 := by
  have h := S.rot_mul 1 (one_mem _) 1 (one_mem _)
  simp only [mul_one, map_one, Units.val_one, Int.cast_one, one_mul] at h
  simpa using h

omit f in
theorem act_one (b : ZMod B.p) : S.act 1 b = b := by simp [Setting.act, rot_one]

omit f in
theorem act_mul {g h : 𝔾 B.p} (hg : g ∈ S.F) (hh : h ∈ S.F) (b : ZMod B.p) :
    S.act (g * h) b = S.act g (S.act h b) := by
  simp only [Setting.act, S.rot_mul g hg h hh, map_mul, Units.val_mul, Int.cast_mul]; ring

omit f in
theorem xi_one (j : ZMod B.p) : S.ξ j 1 = 1 := by
  have h := S.ξ_mul' j 1 S.K.one_mem 1 S.K.one_mem
  have e : S.rot 1 + ((S.ω 1 : ℤ) : ZMod B.p) * j = j := by simp [rot_one]
  rw [mul_one, e] at h
  exact (mul_eq_right.1 h.symm)

omit f in
theorem xi_mul (j : ZMod B.p) {g h : 𝔾 B.p} (hg : g ∈ S.K) (hh : h ∈ S.K) :
    S.ξ j (g * h) = S.ξ (S.act h j) g * S.ξ j h := S.ξ_mul' j g hg h hh

variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c)

def rM (θ : S.W →* (WeightAlgebra k S.d)ˣ) (g : 𝔾 B.p) : Matrix (ZMod B.p) (ZMod B.p) (WeightAlgebra k S.d) := fun a b =>
  if a = S.act g b then (MvPowerSeries.C (monomialCocycle₂ A k hk hv b g : k.O) : WeightAlgebra k S.d) * (θ (S.ξ b g) : WeightAlgebra k S.d) else 0

include f in
theorem monomialRep_mul (θ : S.W →* (WeightAlgebra k S.d)ˣ) {g h : 𝔾 B.p} (hg : g ∈ S.K) (hh : h ∈ S.K) :
    rM A k hk hv θ (g * h) = rM A k hk hv θ g * rM A k hk hv θ h := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (S.act h b)]
  · simp only [rM, act_mul (S.K_le_F hg) (S.K_le_F hh)]
    split_ifs with h1
    · rw [monomialCocycle_mul A k hk hv (toGQ_mem_gal_of_mem A f hg) (toGQ_mem_gal_of_mem A f hh), xi_mul b hg hh, ← act_eq A f hh, Units.val_mul, map_mul, map_mul, Units.val_mul]
      ring
    · simp
  · intro c' _ hc
    simp [rM, hc]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem monomialRep_one (θ : S.W →* (WeightAlgebra k S.d)ˣ) : rM A k hk hv θ 1 = 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [rM, act_one, monomialCocycle_one, xi_one, map_one, Units.val_one, map_one, mul_one, Matrix.one_apply]

def rr (θ : S.W →* (WeightAlgebra k S.d)ˣ) : MatRep S.GK (ZMod B.p) (WeightAlgebra k S.d) where
  toFun g := rM A k hk hv θ g.1
  map_one' := monomialRep_one A k hk hv θ
  map_mul' g h := monomialRep_mul A f k hk hv θ g.2 h.2

end ArtinGaloisProofs.rk_ax
