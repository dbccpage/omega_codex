import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.DivisionOnDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section Dt
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
theorem sum_smul_eq_zero_of_fiber_sum_eq_zero {ι : Type} (T : Finset ι) (jf : ι → Fin (r + 1)) (E : ι → ℤ) {A : Type} [AddCommGroup A] (x : Fin (r + 1) → A)
    (hM : ∀ j, ∑ P ∈ T.filter (fun P => jf P = j), E P = 0) : ∑ P ∈ T, E P • x (jf P) = 0 := by
  rw [← Finset.sum_fiberwise T jf]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.1 hP).2]), ← Finset.sum_smul, hM j, zero_smul]
theorem discPart_deg_zero_and_image_eq_sum_class (X : ModelInDiscsAtInfinity M τ C) (E : HDiv Ω F) (p : HPlace Ω F → Prop) (jf : HPlace Ω F → Fin (r + 1)) (zf : HPlace Ω F → Ω)
    (hs : ∀ P ∈ (E.filter p).support, ‖b.j (zf P)‖ < 1 ∧ P = X.Q (jf P) (zf P))
    (hM : ∀ j, ∑ P ∈ (E.filter p).support.filter (fun P => jf P = j), E P = 0) (hdeg : ∀ P : HPlace Ω F, P.deg = 1) :
    HDiv.deg (E.filter p) = 0 ∧ ∃ h, X.io ⟨QuotientAddGroup.mk (E.filter p), h⟩ =
      ∑ P ∈ (E.filter p).support, E P • C.toCe.cl (C.pt (jf P) (b.j (zf P))) := by
  set T := (E.filter p).support with hTdef
  have hEd : ∀ P ∈ T, (E.filter p) P = E P := fun P hP => by
    rw [hTdef, Finsupp.support_filter, Finset.mem_filter] at hP
    exact Finsupp.filter_apply_pos p E hP.2
  have hsum : E.filter p = ∑ P ∈ T, E P • Finsupp.single P (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single (E.filter p)]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro P hP
    rw [hEd P hP, Finsupp.smul_single_one]
  have h0 : ‖b.j (0 : Ω)‖ < 1 := by rw [map_zero, norm_zero]; exact zero_lt_one
  have hd : ∀ P ∈ T, df (X.Q (jf P) (zf P)) (X.Q (jf P) 0) ∈ M.SameDiscClasses := fun P hP =>
    AddSubgroup.subset_closure ⟨_, _, X.w (jf P), (X.pl.2.2.2.2 (jf P)).1, (((X.pt _ _ (hs P hP).1).1 _).1 rfl).1,
      (((X.pt _ _ h0).1 _).1 rfl).1, rfl⟩
  refine ⟨?_, ?_⟩
  · unfold HDiv.deg Finsupp.sum
    have hc : ∀ P ∈ T, (E.filter p) P * ((P.deg : ℕ) : ℤ) = E P := fun P hP => by rw [hEd P hP, hdeg P, Nat.cast_one, mul_one]
    rw [Finset.sum_congr rfl hc]
    have h := sum_smul_eq_zero_of_fiber_sum_eq_zero T jf (fun P => E P) (fun _ => (1 : ℤ)) hM
    simp only [smul_eq_mul, mul_one] at h
    exact h
  · let d : HPlace Ω F → M.SameDiscClasses := fun P => if hP : P ∈ T then ⟨_, hd P hP⟩ else 0
    have hmk : (QuotientAddGroup.mk (E.filter p) : Pic Ω F) = ((∑ P ∈ T, E P • d P : M.SameDiscClasses) : Pic Ω F) := by
      rw [AddSubgroup.val_finsetSum]
      rw [Finset.sum_congr rfl (fun P hP => by rw [AddSubgroup.coe_zsmul, show ((d P : M.SameDiscClasses) : Pic Ω F) =
          df (X.Q (jf P) (zf P)) (X.Q (jf P) 0) from by simp only [d, dif_pos hP]])]
      have e1 : ∀ P ∈ T, E P • df (X.Q (jf P) (zf P)) (X.Q (jf P) 0) =
          E P • (QuotientAddGroup.mk (Finsupp.single P 1) : Pic Ω F) - E P • (QuotientAddGroup.mk (Finsupp.single (X.Q (jf P) 0) 1) : Pic Ω F) := by
        intro P hP
        rw [← smul_sub, df, QuotientAddGroup.mk_sub, ← (hs P hP).2]
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib,
        sum_smul_eq_zero_of_fiber_sum_eq_zero T jf (fun P => E P) (fun j => (QuotientAddGroup.mk (Finsupp.single (X.Q j 0) 1) : Pic Ω F)) hM, sub_zero, hsum]
      rw [← QuotientAddGroup.mk'_apply, map_sum]
      simp only [map_zsmul, QuotientAddGroup.mk'_apply]
    refine ⟨by rw [hmk]; exact (∑ P ∈ T, E P • d P).2, ?_⟩
    have hsub : (⟨QuotientAddGroup.mk (E.filter p), by rw [hmk]; exact (∑ P ∈ T, E P • d P).2⟩ : M.SameDiscClasses) = ∑ P ∈ T, E P • d P :=
      Subtype.ext hmk
    rw [hsub, map_sum]
    apply Finset.sum_congr rfl
    intro P hP
    rw [map_zsmul]
    simp only [d, dif_pos hP]
    rw [(X.pt _ _ (hs P hP).1).2.2.2]
end Dt
end PadicSections.G.LocalCurveModels.Q
