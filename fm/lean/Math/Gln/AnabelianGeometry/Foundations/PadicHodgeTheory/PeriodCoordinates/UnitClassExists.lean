import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.CoefficientTwist
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.DiscPointProducts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ApproximateEquivariance
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section V
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem exists_class_eq_one_add_discMonomial (hN1 : N1) (hW1 : W1) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (q : PolarIndex r) (hq : q ∈ S.D.Γ) (d : ℂ_[l])
    (hd : IsAlgebraic ℚ_[l] d) (hd1 : ‖d‖ < 1) :
    U1 (1 + S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) ∧ ∃ x, ∃ hx : x ∈ M.SameDiscClasses,
      X.io ⟨x, hx⟩ = S.C.toCe.cl (1 + S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) := by
  have hA : IsAlgClosed Ω := X.pl.1.1.ff.1
  obtain ⟨w0, hw0⟩ := (b.ok.2.2.2 d).2 hd
  have hzh : S.C.h (S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) = S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)) := by
    rw [splitting_h_const_mul, projection_discMonomial S q hq]
  have hco : ∀ j i, S.C.co (S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) j i =
      if j = q.1 ∧ i = -(q.2 + 1 : ℤ) then d else 0 := fun j i => by
    rw [coeff_const_mul_expansion, coeff_discMonomial_apply]; split_ifs <;> simp
  have hzn : ‖S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))‖ < 1 := by
    refine lt_of_le_of_lt ((S.C.nr _ ‖d‖ (norm_nonneg _)).2 fun j i => ?_) hd1
    rw [hco]; split_ifs <;> simp
  have hU : U1 (1 + S.C.c d * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) := by
    unfold U1; rwa [add_sub_cancel_left]
  refine ⟨hU, ?_⟩
  let F' : Subfield ℂ_[l] := b.j.fieldRange
  have hF' : IsAlgClosed F' := by
    have e : Ω ≃+* F' := RingEquiv.ofBijective b.j.rangeRestrictField
      ⟨fun x y h => b.j.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
        exact ⟨x, rfl⟩⟩
    exact IsAlgClosed.of_ringEquiv Ω F' e
  obtain ⟨Nw, hNw, hW⟩ := hW1 r (IntegerSubring₃ k) S.D
  obtain ⟨y, hy, hprod⟩ := hW ℂ_[l] S.K S.C F' _ hF' hzh hzn (fun j i => by
    rw [hco]; split_ifs
    · exact RingHom.mem_fieldRange.2 ⟨w0, hw0⟩
    · exact zero_mem _)
  rw [← Fintype.prod_prod_type'] at hprod
  obtain ⟨-, x, hx, ex⟩ := isUnit_prod_pt_and_exists_io_eq_cl hN1 X Finset.univ Prod.fst (fun p => y p.1 p.2) (fun p _ => by
    obtain ⟨h1, h2⟩ := hy p.1 p.2
    refine ⟨?_, RingHom.mem_fieldRange.1 h1⟩
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.pos_iff_ne_zero.1 hNw)).1 (h2.trans_lt hzn))
  refine ⟨x, hx, ?_⟩
  rw [ex, show (∏ p ∈ Finset.univ, S.C.pt (Prod.fst p) ((fun p => y p.1 p.2) p)) = _ from hprod.symm]
end V
end PadicSections.G.LocalCurveModels
