import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.CountFromPrimes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)

theorem picZeroDivisibleCharZero_holds : PicZeroTheorems.PicZeroDivisibleCharZero := by
  intro k _ _ _ X n hn
  refine exists_nsmul_eq_of_forall_prime_dvd n hn fun l hl _ x => ?_
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  have h0 : deg D = 0 := (mem_Dz_iff_deg_eq_zero D).1 hD.choose
  obtain ⟨f, hf, h⟩ := CurveSurfaceGroup.tateAlgebraLinearDivision_holds l k X.F 1 D (by rw [h0]; exact dvd_zero _)
  let E : Dv k X.F := (D - ClassGroupPTorsion.C.dv k f).mapRange (fun a : ℤ => a / (l : ℤ)) (Int.zero_ediv _)
  have hE : (l : ℤ) • E = D - ClassGroupPTorsion.C.dv k f := Finsupp.ext fun V => by
    have h1 := h V
    rw [pow_one] at h1
    exact Int.mul_ediv_cancel' (dvd_sub_comm.1 h1)
  have hd : deg E = 0 := by
    have h1 := congrArg deg hE
    rw [ClassGroupPTorsion.C.deg_smul, ClassGroupPTorsion.C.deg_sub, h0, ClassGroupPTorsion.C.deg_principal_divisor_eq_zero₃, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hl.ne_zero)
  have hy : Rep (degreeZeroDivisorClass ⟨E, (mem_Dz_iff_deg_eq_zero E).2 hd⟩) E := ⟨_, rfl⟩
  refine ⟨_, ((divisorClass_eq_iff_isDiv_sub_of_rep hD (rep_zsmul hy l)).2 ⟨f, ?_⟩).trans (natCast_zsmul _ _) |>.symm⟩
  rw [hE, sub_sub_cancel]
  exact isDiv_dv_of_ne_zero hf

end AbsoluteGrothendieck.PicTorsionPairing
