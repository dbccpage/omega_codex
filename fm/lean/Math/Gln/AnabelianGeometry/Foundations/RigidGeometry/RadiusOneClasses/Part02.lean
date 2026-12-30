import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.OneUnitClasses
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.OneUnitRoots
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.DerivativeOfLogarithm
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem generatorsDivisibleByCoprime_of_weilBound (hN1 : N1) (hW1 : W1) : GeneratorsDivisibleByCoprime := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X p hp j z hz
  have : IsUltrametricDist K := C.toCe.um.1
  have : CompleteSpace K := C.toCe.um.2.1
  have hx : IsAlgebraic ℚ_[l] (b.j z) := (b.ok.2.2.2 (b.j z)).1 ⟨z, rfl⟩
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {b.j z}) :=
    IntermediateField.adjoin.finiteDimensional hx.isIntegral
  set L : IntermediateField ℚ_[l] ℂ_[l] := k.1 ⊔ IntermediateField.adjoin ℚ_[l] {b.j z} with hL
  have hLfd : FiniteDimensional ℚ_[l] L := inferInstance
  have hLc : IsClosed (L : Set ℂ_[l]) := by
    have : FiniteDimensional ℚ_[l] L.toSubalgebra.toSubmodule := hLfd
    exact Submodule.closed_of_finiteDimensional L.toSubalgebra.toSubmodule
  set T : Subring ℂ_[l] := L.toSubalgebra.toSubring with hTdef
  have hT : IsClosed (T : Set ℂ_[l]) := hLc
  have hkT : ∀ s ∈ k.1, s ∈ T := fun s hs => (le_sup_left : k.1 ≤ L) hs
  have hzT : b.j z ∈ T := (le_sup_right : IntermediateField.adjoin ℚ_[l] {b.j z} ≤ L)
    (IntermediateField.mem_adjoin_simple_self ℚ_[l] (b.j z))
  have hι : ∀ o, C.ι o ∈ T := by
    intro o
    rw [X.pl.2.1]
    exact hkT _ ((Subring.closure_le.2 (fun c hc => hc.1) : IntegerSubring₃ k ≤ k.1.toSubalgebra.toSubring) o.2)
  have hTj : ∀ s ∈ T, s ∈ b.j.fieldRange := by
    intro s hs
    have h1 : IsAlgebraic ℚ_[l] (⟨s, hs⟩ : L) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ℚ_[l] s := IntermediateField.isAlgebraic_iff.1 h1
    obtain ⟨ω, hω⟩ := (b.ok.2.2.2 s).2 h2
    exact ⟨ω, hω⟩
  have hp0 : (p : ℂ_[l]) ≠ 0 := by
    have h := padicComplex_norm_natCast_of_not_dvd₃ p hp
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have heT : C.c ((p : ℂ_[l])⁻¹) ∈ CoeffSubringSeries C T hT := by
    intro j' n
    rw [C.cs]
    split_ifs
    · exact L.inv_mem (natCast_mem L p)
    · exact T.zero_mem
  have hpe : (p : K) * C.c ((p : ℂ_[l])⁻¹) = 1 := by
    rw [← map_natCast C.c p, ← map_mul, mul_inv_cancel₀ hp0, map_one]
  have hen : ∀ x, ‖C.c ((p : ℂ_[l])⁻¹) * x‖ ≤ ‖x‖ := by
    intro x
    refine (C.nr _ _ (norm_nonneg x)).2 fun j' n => ?_
    rw [coeff_const_mul_logDeriv C.toLr, norm_mul, norm_inv, padicComplex_norm_natCast_of_not_dvd₃ p hp, inv_one, one_mul]
    exact norm_co_le_norm C.toLr x j' n
  have huT : C.pt j (b.j z) ∈ CoeffSubringSeries C T hT := by
    intro j' n
    show C.co (1 - C.toLr.of (Pi.single j (Pi.single (-1 : ℤ) (b.j z)))) j' n ∈ T
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, co_one_apply_eq_ite C.toLr,
      laurent_coeff_of C.toLr _ (exists_laurent_coeff_eq_single C.toLr j (b.j z))]
    refine T.sub_mem ?_ ?_
    · split_ifs
      · exact T.one_mem
      · exact T.zero_mem
    · rw [Pi.single_apply]
      split_ifs with h1
      · subst h1
        rw [Pi.single_apply]
        split_ifs
        · exact hzT
        · exact T.zero_mem
      · exact T.zero_mem
  have hU : U1 (C.pt j (b.j z)) := principalUnit_pt C j hz
  obtain ⟨v, hvT, hvU, hvp⟩ := exists_oneUnit_root C.toCe.um.2.2.1 (CoeffSubringSeries C T hT) (isClosed_coeffSubringSeries C T hT) p _ heT hpe hen _ huT hU
  obtain ⟨y, hy⟩ := oneUnit_class_mem_range hN1 hW1 X T hT hι hTj v hvT hvU
  obtain ⟨hinv, hmul, -⟩ := hN1 K C.toCe
  have hvu : IsUnit v := by
    obtain ⟨w, -, hvw, -⟩ := hinv v hvU
    exact (Units.mkOfMulEqOne _ _ hvw).isUnit
  have clpow : ∀ n : ℕ, C.toCe.cl (v ^ n) = n • C.toCe.cl v := by
    intro n
    induction n with
    | zero => rw [pow_zero, zero_smul]; exact cl_one_eq_zero hN1 C.toCe
    | succ n ih => rw [pow_succ, (hmul _ _ (hvu.pow n) hvu).1, ih, succ_nsmul]
  have hPf : df (X.Q j z) (X.Q j 0) ∈ M.SameDiscClasses := by
    rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨j, z, hz, rfl⟩
  refine ⟨y.1, y.2, ?_⟩
  have key : X.io (p • y) = X.io ⟨_, hPf⟩ := by
    rw [map_nsmul, hy, (X.pt j z hz).2.2.2 hPf, ← hvp, clpow]
  have h := congrArg Subtype.val (X.cls.1 key)
  simpa using h

end PadicSections.G.LocalCurveModels
