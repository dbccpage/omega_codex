import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.RadiusOneStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.IteratedRoots
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.SmallRadiusTorsionFree
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.AlgebraicApproximation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.OneUnitClasses
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.DerivativeOfLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem radiusOneTorsionInImage_of_weilBound (hN1 : N1) (hW1 : W1) : RadiusOneTorsionInImage := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X n y hy hyn
  have : IsUltrametricDist K := C.toCe.um.1
  have : CompleteSpace K := C.toCe.um.2.1
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have hl1 : (1 : ℝ) < l := by linarith
  have hl0 : (0 : ℝ) < l := by linarith
  set ε : ℝ := ((l : ℝ) ^ (n + 3))⁻¹ with hεdef
  have hε0 : 0 < ε := inv_pos.2 (pow_pos hl0 _)
  have hpos3 : (0 : ℝ) < (l : ℝ) ^ (n + 3) := pow_pos hl0 _
  have hi : (l : ℝ) ^ (n + 1) * ε < 1 := by
    rw [hεdef, ← div_eq_mul_inv, div_lt_one hpos3]; exact pow_lt_pow_right₀ hl1 (by omega)
  have hii : (l : ℝ) ^ n * ε * (l : ℝ) ^ 2 ≤ 1 := by
    rw [hεdef, mul_comm ((l : ℝ) ^ n), mul_assoc, ← pow_add, inv_mul_le_iff₀ hpos3, mul_one]
    exact pow_le_pow_right₀ hl1.le (by omega)
  have hiii : (l : ℝ) ^ n * ε < 1 := by
    rw [hεdef, ← div_eq_mul_inv, div_lt_one hpos3]; exact pow_lt_pow_right₀ hl1 (by omega)
  have hiv : ε ≤ (l : ℝ) ^ n * ε := le_mul_of_one_le_left hε0.le (one_le_pow₀ hl1.le)
  obtain ⟨hinv, hmul, hG⟩ := hN1 K C.toCe
  have unitK : ∀ u : K, U1 u → IsUnit u := fun u hu => by
    obtain ⟨w, -, huw, -⟩ := hinv u hu
    exact (Units.mkOfMulEqOne _ _ huw).isUnit
  obtain ⟨z, hzh, hz1, -, rfl⟩ := ((hG 1 zero_le_one).1 y).1 hy
  obtain ⟨z', hz'h, hz'n, hzz', A, hAr, hAco⟩ := exists_approx_finite_coeff_mem_range b C z hzh hε0
  have hz'1 : ‖z'‖ < 1 := lt_of_le_of_lt hz'n hz1
  obtain ⟨L, hLc, hkL, hAL, hLj⟩ := exists_closed_intermediateField_le_fieldRange b k A hAr
  set T : Subring ℂ_[l] := L.toSubalgebra.toSubring with hTdef
  have hT : IsClosed (T : Set ℂ_[l]) := hLc
  have hι : ∀ o, C.ι o ∈ T := by
    intro o
    rw [X.pl.2.1]
    exact hkL ((Subring.closure_le.2 (fun c hc => hc.1) : IntegerSubring₃ k ≤ k.1.toSubalgebra.toSubring) o.2)
  have hTj : ∀ s ∈ T, s ∈ b.j.fieldRange := hLj
  have hv0T : 1 + z' ∈ CoeffSubringSeries C T hT := by
    intro j i
    rw [map_add, Pi.add_apply, Pi.add_apply, co_one_apply_eq_ite C.toLr]
    refine T.add_mem ?_ (hAL _ (hAco j i))
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  have hv0U : U1 (1 + z') := by show ‖1 + z' - 1‖ < 1; rw [add_sub_cancel_left]; exact hz'1
  obtain ⟨x', hx'⟩ := oneUnit_class_mem_range hN1 hW1 X T hT hι hTj _ hv0T hv0U
  have hd : C.toCe.cl (1 + z) - C.toCe.cl (1 + z') ∈ C.toCe.G ε :=
    ((hG ε hε0.le).2 z z' hzh hz'h hz1 hz'1).2 hzz'
  set t := l ^ n • (C.toCe.cl (1 + z) - C.toCe.cl (1 + z')) with htdef
  have htG : t ∈ C.toCe.G ε := AddSubgroup.nsmul_mem _ hd _
  have htneg : t = -(l ^ n • C.toCe.cl (1 + z')) := by rw [htdef, smul_sub, hyn, zero_sub]
  obtain ⟨w, hwh, hw1, hwε, hwt⟩ := ((hG ε hε0.le).1 t).1 htG
  obtain ⟨hinvT, hmulT, hGT⟩ := hN1 _ (CoeffSubringSplitting C T hT hι)
  have unitT : ∀ u : CoeffSubringSeries C T hT, U1 u → IsUnit u := fun u hu => by
    obtain ⟨w', -, huw, -⟩ := hinvT u hu
    exact (Units.mkOfMulEqOne _ _ huw).isUnit
  let v0 : CoeffSubringSeries C T hT := ⟨1 + z', hv0T⟩
  have hv0U' : U1 v0 := hv0U
  obtain ⟨iT, hiT1, hv0i, -⟩ := hinvT v0 hv0U'
  have hiTU : U1 iT := lt_of_le_of_lt hiT1 hv0U'
  have hradiusOneUnit : U1 iT.1 := hiTU
  have clpowT : ∀ m : ℕ, (CoeffSubringSplitting C T hT hι).cl (iT ^ m) = m • (CoeffSubringSplitting C T hT hι).cl iT := by
    intro m
    induction m with
    | zero => rw [pow_zero, zero_smul]; exact cl_one_eq_zero hN1 _
    | succ m ih => rw [pow_succ, (hmulT _ _ ((unitT _ hiTU).pow m) (unitT _ hiTU)).1, ih, succ_nsmul]
  have clpowK : ∀ (u : K), IsUnit u → ∀ m : ℕ, C.toCe.cl (u ^ m) = m • C.toCe.cl u := by
    intro u hu m
    induction m with
    | zero => rw [pow_zero, zero_smul]; exact cl_one_eq_zero hN1 _
    | succ m ih => rw [pow_succ, (hmul _ _ (hu.pow m) hu).1, ih, succ_nsmul]
  have hvTG : (CoeffSubringSplitting C T hT hι).cl (iT ^ (l ^ n)) ∈ (CoeffSubringSplitting C T hT hι).G 1 := by
    have hmemi : (CoeffSubringSplitting C T hT hι).cl iT ∈ (CoeffSubringSplitting C T hT hι).G 1 :=
      AddSubgroup.subset_closure ⟨iT, ⟨hiTU, hiTU.le⟩, rfl⟩
    rw [clpowT]
    exact AddSubgroup.nsmul_mem _ hmemi _
  obtain ⟨wT, hwTh, hwT1, -, hwTe⟩ := ((hGT 1 zero_le_one).1 _).1 hvTG
  have hwT1' : U1 (1 + wT) := by show ‖1 + wT - 1‖ < 1; rw [add_sub_cancel_left]; exact hwT1
  obtain ⟨a, haA, c, hcB, haU, hcU, hac⟩ :=
    ((hmulT _ (1 + wT) ((unitT _ hiTU).pow _) (unitT _ hwT1')).2).1 hwTe
  have hvKu : IsUnit ((iT ^ (l ^ n) : CoeffSubringSeries C T hT) : K) := by
    rw [SubmonoidClass.coe_pow]; exact (unitK _ hradiusOneUnit).pow _
  have hwT1K : U1 (1 + wT.1) := hwT1'
  have hclv : C.toCe.cl ((iT ^ (l ^ n) : CoeffSubringSeries C T hT) : K) = C.toCe.cl (1 + wT.1) :=
    ((hmul _ (1 + wT.1) hvKu (unitK _ hwT1K)).2).2 ⟨a.1, haA, c.1, hcB, haU, hcU, congrArg Subtype.val hac⟩
  have hclinv : C.toCe.cl iT.1 = -C.toCe.cl (1 + z') := by
    have h1 := (hmul (1 + z') iT.1 (unitK _ hv0U) (unitK _ hradiusOneUnit)).1
    have e1 : (1 + z') * iT.1 = 1 := congrArg Subtype.val hv0i
    rw [e1, cl_one_eq_zero hN1] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hclt : C.toCe.cl ((iT ^ (l ^ n) : CoeffSubringSeries C T hT) : K) = t := by
    rw [SubmonoidClass.coe_pow, clpowK _ (unitK _ hradiusOneUnit), hclinv, smul_neg, htneg]
  have hwTh' : C.toCe.h wT.1 = wT.1 := congrArg Subtype.val hwTh
  have hweq : w = wT.1 := by
    have h0 : C.toCe.cl (1 + w) - C.toCe.cl (1 + wT.1) ∈ C.toCe.G 0 := by
      rw [← hwt, ← hclv, hclt, sub_self]; exact zero_mem _
    have := ((hG 0 le_rfl).2 w wT.1 hwh hwTh' hw1 hwT1).1 h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hwK : w ∈ CoeffSubringSeries C T hT := hweq ▸ wT.2
  have hp0 : (l : ℂ_[l]) ≠ 0 := by
    intro h0; have h := norm_prime_eq_inv_padicComplex l; rw [h0, norm_zero] at h; exact (inv_pos.2 hl0).ne' h.symm
  have heT : C.c ((l : ℂ_[l])⁻¹) ∈ CoeffSubringSeries C T hT := by
    intro j' i
    rw [C.cs]
    split_ifs
    · exact L.inv_mem (natCast_mem L l)
    · exact T.zero_mem
  have hpe : (l : K) * C.c ((l : ℂ_[l])⁻¹) = 1 := by
    rw [← map_natCast C.c l, ← map_mul, mul_inv_cancel₀ hp0, map_one]
  have hen : ∀ x, ‖C.c ((l : ℂ_[l])⁻¹) * x‖ ≤ l * ‖x‖ := by
    intro x
    refine (C.nr _ _ (mul_nonneg hl0.le (norm_nonneg x))).2 fun j' i => ?_
    rw [coeff_const_mul_logDeriv C.toLr, norm_mul, norm_inv, norm_prime_eq_inv_padicComplex, inv_inv]
    exact mul_le_mul_of_nonneg_left (norm_co_le_norm C.toLr x j' i) hl0.le
  have hu1T : 1 + w ∈ CoeffSubringSeries C T hT := by
    intro j i
    rw [map_add, Pi.add_apply, Pi.add_apply, co_one_apply_eq_ite C.toLr]
    refine T.add_mem ?_ (hwK j i)
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  have hcond : (l : ℝ) ^ (n + 1) * ‖1 + w - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwε (pow_nonneg hl0.le _)) hi
  obtain ⟨r', hr'T, hr'1, hr'p⟩ := exists_iterated_root_norm_sub_one_le C.toCe.um.2.2.1 (CoeffSubringSeries C T hT) (isClosed_coeffSubringSeries C T hT) l _
    heT hpe l hl1.le hen n (1 + w) hu1T hcond
  rw [add_sub_cancel_left] at hr'1
  have hr'1' : ‖r' - 1‖ ≤ (l : ℝ) ^ n * ε := hr'1.trans (mul_le_mul_of_nonneg_left hwε (pow_nonneg hl0.le _))
  have hr'U : U1 r' := lt_of_le_of_lt hr'1' hiii
  obtain ⟨x'', hx''⟩ := oneUnit_class_mem_range hN1 hW1 X T hT hι hTj r' hr'T hr'U
  have hmono : C.toCe.G ε ≤ C.toCe.G ((l : ℝ) ^ n * ε) :=
    AddSubgroup.closure_mono (Set.image_mono fun u hu => ⟨hu.1, hu.2.trans hiv⟩)
  have hgG : (C.toCe.cl (1 + z) - C.toCe.cl (1 + z')) - C.toCe.cl r' ∈ C.toCe.G ((l : ℝ) ^ n * ε) :=
    sub_mem (hmono hd) (AddSubgroup.subset_closure ⟨r', ⟨hr'U, hr'1'⟩, rfl⟩)
  have hg0 : l ^ n • ((C.toCe.cl (1 + z) - C.toCe.cl (1 + z')) - C.toCe.cl r') = 0 := by
    rw [smul_sub, ← clpowK _ (unitK _ hr'U), hr'p, ← hwt, sub_self]
  have hg := smallRadius_eq_zero_of_prime_pow_nsmul_eq_zero hN1 C (mul_nonneg (pow_nonneg hl0.le _) hε0.le) hii n _ hgG hg0
  have hsplit : C.toCe.cl (1 + z) = C.toCe.cl (1 + z') + C.toCe.cl r' := by
    rw [sub_eq_zero] at hg
    rw [← hg]; abel
  rw [hsplit]
  exact add_mem ⟨x', hx'⟩ ⟨x'', hx''⟩

end PadicSections.G.LocalCurveModels
