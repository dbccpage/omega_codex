import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.FunctionLifting

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv RankOneReductionValuation J IsDiv IsReductionOfDivisorClasses Rep DegreeZeroDivisors₂ PrincipalDivisors₂)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem reduction_inv {s : R.O} (h0 : R.r s ≠ 0) (h : (s : X.F)⁻¹ ∈ R.O) : R.r ⟨_, h⟩ = (R.r s)⁻¹ := by
  have h1 : (s : X.F) ≠ 0 := fun e => h0 (by rw [show s = 0 from Subtype.ext e, map_zero])
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, ← map_one R.r]
  exact congrArg R.r (Subtype.ext (mul_inv_cancel₀ h1))

theorem poleFunctions_reduction_surjective (hC : Crd_Cut R) (hO : On_Cut R) (hI : Int_Cut R) : Onto_Cut R := by
  intro s ⟨g, g1, g2⟩ hs
  have h0 : R.r s ≠ 0 := ne_zero_of_transcendental₄ hs.1
  have h1 : (s : X.F) ≠ 0 := fun e => h0 (by rw [show s = 0 from Subtype.ext e, map_zero])
  have hi := hC.1 s h0
  have e := reduction_inv R h0 hi
  have hs' : R.KeepsDegree ⟨_, hi⟩ := by
    refine ⟨?_, ?_⟩
    · rw [e]; exact fun h => hs.1 (by simpa using h.inv)
    · rw [e, deg_poleDivisor_inv, hs.2]; exact (deg_poleDivisor_inv _).symm
  have hin : ∀ (n : ℕ) (o : R.O), (o : X.F) ∈ LL (n • poleDivisor₇ k (s : X.F)) → R.r o ∈ LL (n • poleDivisor₇ κ (R.r s)) := by
    intro n o ho
    rw [mem_LL_nsmul_poleDivisor_iff h1] at ho
    rw [mem_LL_nsmul_poleDivisor_iff h0]
    refine ⟨(hI s o hs ho.1).1, ?_⟩
    have h2 := (hI ⟨_, hi⟩ (o * ⟨_, hi⟩ ^ n) hs' ho.2).1
    rwa [map_mul, map_pow, e] at h2
  refine ⟨⟨hi, hs'⟩, hin, 2 * g, fun n hn => (dm_le_dm_reduction_and_lift_of_ge R (hO s hs) _ _ (hin n)).2 ?_⟩
  have h3 := one_le_deg_poleDivisor_of_transcendental hs.1
  have h4 : deg (n • poleDivisor₇ κ (R.r s)) = n * deg (poleDivisor₇ κ (R.r s)) := by rw [← natCast_zsmul, deg_smul]
  have h5 : deg (n • poleDivisor₇ k (s : X.F)) = n * deg (poleDivisor₇ κ (R.r s)) := by rw [← natCast_zsmul, deg_smul, hs.2]
  have h6 : (n : ℤ) ≤ n * deg (poleDivisor₇ κ (R.r s)) := le_mul_of_one_le_right (by positivity) h3
  have h7 := riemannRoch_of_two_mul_genus_sub_one_le_deg g2 (D := n • poleDivisor₇ κ (R.r s)) (by omega)
  have h8 := g1.1 (n • poleDivisor₇ k (s : X.F))
  omega

end
end AbsoluteGrothendieck.ReductionOfPlaces
