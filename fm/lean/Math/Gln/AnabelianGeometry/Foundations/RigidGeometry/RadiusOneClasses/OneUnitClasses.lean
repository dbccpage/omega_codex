import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.ImageStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section E
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem oneUnit_class_mem_range (hN1 : N1) (hW1 : W1) (X : ModelInDiscsAtInfinity M τ C) (T : Subring ℂ_[l]) (hT : IsClosed (T : Set ℂ_[l]))
    (hι : ∀ o, C.ι o ∈ T) (hTj : ∀ s ∈ T, s ∈ b.j.fieldRange) (v : K) (hv : v ∈ CoeffSubringSeries C T hT) (hU : U1 v) :
    C.toCe.cl v ∈ X.io.range := by
  obtain ⟨hinvT, hmulT, hGT⟩ := hN1 _ (CoeffSubringSplitting C T hT hι)
  obtain ⟨hinv, hmul, -⟩ := hN1 K C.toCe
  have unitT : ∀ u : CoeffSubringSeries C T hT, U1 u → IsUnit u := fun u hu => by
    obtain ⟨w, -, huw, -⟩ := hinvT u hu
    exact (Units.mkOfMulEqOne _ _ huw).isUnit
  have unitK : ∀ u : K, U1 u → IsUnit u := fun u hu => by
    obtain ⟨w, -, huw, -⟩ := hinv u hu
    exact (Units.mkOfMulEqOne _ _ huw).isUnit
  let v' : CoeffSubringSeries C T hT := ⟨v, hv⟩
  have hU' : U1 v' := hU
  have hmem : (CoeffSubringSplitting C T hT hι).cl v' ∈ (CoeffSubringSplitting C T hT hι).G 1 :=
    AddSubgroup.subset_closure ⟨v', ⟨hU', hU'.le⟩, rfl⟩
  obtain ⟨z, hzh, hz1, -, hzg⟩ := ((hGT 1 zero_le_one).1 _).1 hmem
  have hz1' : U1 (1 + z) := by
    show ‖1 + z - 1‖ < 1
    rw [add_sub_cancel_left]; exact hz1
  obtain ⟨x, hxA, y, hyB, hxU, hyU, hxy⟩ := ((hmulT v' (1 + z) (unitT _ hU') (unitT _ hz1')).2).1 hzg
  have hcl : C.toCe.cl v = C.toCe.cl (1 + z.1) := by
    have hz1K : U1 (1 + z.1) := hz1'
    refine ((hmul v (1 + z.1) (unitK _ hU) (unitK _ hz1K)).2).2 ⟨x.1, hxA, y.1, hyB, hxU, hyU, ?_⟩
    exact congrArg Subtype.val hxy
  have hzh' : C.toCe.h z.1 = z.1 := congrArg Subtype.val hzh
  have hzn : ‖z.1‖ < 1 := hz1
  have hco : ∀ j i, C.co z.1 j i ∈ b.j.fieldRange := fun j i => hTj _ (z.2 j i)
  obtain ⟨N, hN0, hWN⟩ := hW1 r (IntegerSubring₃ k) D
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hAC : IsAlgClosed b.j.fieldRange := IsAlgClosed.of_ringEquiv Ω _ b.j.rangeRestrictFieldEquiv
  obtain ⟨y, hy, hprod⟩ := hWN ℂ_[l] K C b.j.fieldRange z.1 hAC hzh' hzn hco
  have hyl : ∀ j i, ‖y j i‖ < 1 := fun j i => by
    have h := lt_of_le_of_lt (hy j i).2 hzn
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h
  rw [hcl, hprod, cl_prod_eq_sum hN1 C.toCe _ _ (fun j => Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2)
    isUnit_one (fun i _ => unitK _ (principalUnit_pt C j (hyl j i))))]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  rw [cl_prod_eq_sum hN1 C.toCe _ _ (fun i => unitK _ (principalUnit_pt C j (hyl j i)))]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨ω, hω⟩ := RingHom.mem_fieldRange.1 (hy j i).1
  have hωn : ‖b.j ω‖ < 1 := hω ▸ hyl j i
  have hPf : df (X.Q j ω) (X.Q j 0) ∈ M.SameDiscClasses := by
    rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨j, ω, hωn, rfl⟩
  refine ⟨⟨_, hPf⟩, ?_⟩
  rw [(X.pt j ω hωn).2.2.2 hPf, hω]

end E
end PadicSections.G.LocalCurveModels
