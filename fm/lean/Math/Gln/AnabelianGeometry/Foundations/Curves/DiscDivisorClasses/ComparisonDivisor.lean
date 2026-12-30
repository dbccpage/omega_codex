import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.DivisorFormula
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DiscDivisorDegreeZero
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section Y
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r' : ℕ} {Ω κ F' : Type} [Field Ω] [Field κ] [Field F'] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r' (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
theorem io_comparisonDivisor_eq_cl_prod (X' : ModelInDiscsAtInfinity M' τ' C) {N : ℕ} (z : Fin (r' + 1) → Fin N → Ω) (hz : ∀ j i, ‖b.j (z j i)‖ < 1) :
    ∃ h : (QuotientAddGroup.mk (∑ j, ∑ i, (Finsupp.single (X'.Q j (z j i)) 1 - Finsupp.single (X'.Q j 0) 1) : HDiv Ω F') : Pic Ω F') ∈ M'.SameDiscClasses,
      X'.io ⟨_, h⟩ = C.toCe.cl (∏ j, ∏ i, C.pt j (b.j (z j i))) ∧ U1 (∏ j, ∏ i, C.pt j (b.j (z j i))) := by
  have hm : ∀ j (w : Ω), ‖b.j w‖ < 1 → df (X'.Q j w) (X'.Q j 0) ∈ M'.SameDiscClasses := fun j w hw => by
    rw [X'.cls.2]; exact AddSubgroup.subset_closure ⟨j, w, hw, rfl⟩
  have hu : IsUltrametricDist K := C.um.1
  have hpt : ∀ j i, U1 (C.pt j (b.j (z j i))) := fun j i => pt_u1 C.toLr hu j (hz j i)
  set a : M'.SameDiscClasses := ∑ j, ∑ i, ⟨df (X'.Q j (z j i)) (X'.Q j 0), hm j _ (hz j i)⟩ with ha0
  have ha : (a : Pic Ω F') = QuotientAddGroup.mk' _ (∑ j, ∑ i, (Finsupp.single (X'.Q j (z j i)) 1 - Finsupp.single (X'.Q j 0) 1) : HDiv Ω F') := by
    rw [ha0, AddSubgroup.val_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AddSubgroup.val_finsetSum, map_sum]
    rfl
  have hmem : (QuotientAddGroup.mk (∑ j, ∑ i, (Finsupp.single (X'.Q j (z j i)) 1 - Finsupp.single (X'.Q j 0) 1) : HDiv Ω F') : Pic Ω F') ∈ M'.SameDiscClasses := by
    have := a.2; rw [ha] at this; exact this
  have hin := fun j => cl_prod C.toCe Finset.univ (fun i => C.pt j (b.j (z j i))) (hpt j)
  have hout := cl_prod C.toCe Finset.univ (fun j => ∏ i, C.pt j (b.j (z j i))) (fun j => (hin j).1)
  refine ⟨hmem, ?_, hout.1⟩
  have e : (⟨_, hmem⟩ : M'.SameDiscClasses) = a := Subtype.ext ha.symm
  rw [e, hout.2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hin j).2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (X'.pt j (z j i) (hz j i)).2.2.2 _
end Y
section Z
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r' : ℕ} {Ω κ F' : Type} [Field Ω] [Field κ] [Field F'] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r' (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
theorem deg_comparisonDivisor_eq_zero [IsAlgClosed Ω] (hF : IsFunField Ω F') (X' : ModelInDiscsAtInfinity M' τ' C) {N : ℕ} (z : Fin (r' + 1) → Fin N → Ω) :
    HDiv.deg (∑ j, ∑ i, (Finsupp.single (X'.Q j (z j i)) 1 - Finsupp.single (X'.Q j 0) 1) : HDiv Ω F') = 0 := by
  obtain ⟨-, -, -, -, -, hd, -⟩ := PadicSections.V.CBaseT_base Ω F' hF
  let dh : HDiv Ω F' →+ ℤ := AddMonoidHom.mk' HDiv.deg deg_add_divisor
  show dh _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  show HDiv.deg (_ - _) = 0
  rw [divisor_deg_sub₄, divisor_deg_single₃, divisor_deg_single₃, hd, hd, sub_self]
end Z
end PadicSections.G.LocalCurveModels.Q.DiscDivisorDegreeZero
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DiscDivisorDegreeZero
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem discPartsDifferByDegreeZero_holds : DiscPartsDifferByDegreeZero := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t t' u u' ν Δ Δ' hL hL' hB hB'
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨N, z, hz, hp, hΔ⟩ := bd_eq X' hB
  obtain ⟨N', z', hz', hp', hΔ'⟩ := bd_eq X' hB'
  obtain ⟨h1, hio1, hU1⟩ := io_comparisonDivisor_eq_cl_prod X' z hz
  obtain ⟨h2, hio2, hU2⟩ := io_comparisonDivisor_eq_cl_prod X' z' hz'
  obtain ⟨-, v, -, -, hvρ, huv, -⟩ := hL
  obtain ⟨-, v', -, -, hvρ', huv', -⟩ := hL'
  have hmm : mo S'.C ν * mo S'.C (fun j => -ν j) = 1 := mono_mul S'.C.toLr ν
  have e1 : u * (v * mo S'.C (fun j => -ν j)) = 1 := by rw [← mul_assoc, huv, hmm]
  have e2 : u' * (v' * mo S'.C (fun j => -ν j)) = 1 := by rw [← mul_assoc, huv', hmm]
  have hun : IsUnit u := ⟨⟨u, _, e1, by rw [mul_comm]; exact e1⟩, rfl⟩
  have hun' : IsUnit u' := ⟨⟨u', _, e2, by rw [mul_comm]; exact e2⟩, rfl⟩
  have hpv := hun.mul_left_cancel (hp.trans huv.symm)
  have hpv' := hun'.mul_left_cancel (hp'.trans huv'.symm)
  rw [hpv] at hio1 hU1
  rw [hpv'] at hio2 hU2
  have hdiff : Δ' - Δ = (∑ j, ∑ i, (Finsupp.single (X'.Q j (z j i)) 1 - Finsupp.single (X'.Q j 0) 1) : HDiv Ω F') -
      ∑ j, ∑ i, (Finsupp.single (X'.Q j (z' j i)) 1 - Finsupp.single (X'.Q j 0) 1) := by
    rw [hΔ, hΔ']; abel
  refine ⟨?_, ?_⟩
  · rw [hdiff, divisor_deg_sub₄, deg_comparisonDivisor_eq_zero M'.ff.1 X' z, deg_comparisonDivisor_eq_zero M'.ff.1 X' z', sub_self]
  · have hmem : (QuotientAddGroup.mk (Δ' - Δ) : Pic Ω F') ∈ M'.SameDiscClasses := by
      rw [hdiff, QuotientAddGroup.mk_sub]; exact sub_mem h1 h2
    refine ⟨hmem, ?_⟩
    have e : (⟨_, hmem⟩ : M'.SameDiscClasses) = ⟨_, h1⟩ - ⟨_, h2⟩ :=
      Subtype.ext (by rw [AddSubgroup.coe_sub]; simp only [hdiff, QuotientAddGroup.mk_sub])
    rw [e, map_sub, hio1, hio2]
    exact sub_mem (AddSubgroup.subset_closure ⟨v, ⟨hU1, hvρ⟩, rfl⟩) (AddSubgroup.subset_closure ⟨v', ⟨hU2, hvρ'⟩, rfl⟩)
end PadicSections.G.LocalCurveModels.Q
