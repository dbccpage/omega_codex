import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Pushforward
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.InducedMap
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Main
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6eI
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

def PicPushRestrict (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) : M.SameDiscClasses →+ M.SameDiscClasses :=
  ((Pic.push s).comp M.SameDiscClasses.subtype).codRestrict M.SameDiscClasses (fun x => semilinearAutPreservesPicSubgroup_holds l Ω κ F b M s he.1 he.2.2 x.1 x.2)

theorem placeDifference_eq_sub (Q1 Q2 Q0 : HPlace Ω F) : df Q1 Q2 = df Q1 Q0 - df Q2 Q0 := by
  simp only [df, ← QuotientAddGroup.mk_sub]
  congr 1
  abel

theorem picPushRestrict_gen (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (hU : IsSubstitutionDatum (C := C) ζ π U)
    (ψ : C.toCe.Q →+ C.toCe.Q) (h1 : ∀ u, IsUnit u → ψ (C.toCe.cl u) = C.toCe.cl (ζ u))
    (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) (h : df (X.Q j z) (X.Q j 0) ∈ M.SameDiscClasses)
    (h' : Pic.push s (df (X.Q j z) (X.Q j 0)) ∈ M.SameDiscClasses) :
    ψ (X.io ⟨_, h⟩) = X.io ⟨_, h'⟩ := by
  have h00 : ‖b.j 0‖ < 1 := by rw [map_zero, norm_zero]; exact one_pos
  obtain ⟨z1, hz1, hP1, he1⟩ := substitutionPlace_push X s hs ht ζ hex π U hU j z hz
  obtain ⟨z0, hz0, hP0, he0⟩ := substitutionPlace_push X s hs ht ζ hex π U hU j 0 h00
  have hpi := substitutionPerm_pi X s hs ht ζ hex π U hU j
  have hg1 : df (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) z1) (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) 0) ∈ M.SameDiscClasses := by
    rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨_, z1, hz1, rfl⟩
  have hg0 : df (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) z0) (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) 0) ∈ M.SameDiscClasses := by
    rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨_, z0, hz0, rfl⟩
  have hsub : (⟨_, h'⟩ : M.SameDiscClasses) = ⟨_, hg1⟩ - ⟨_, hg0⟩ := by
    apply Subtype.ext
    rw [AddSubgroup.coe_sub]
    show Pic.push s (df (X.Q j z) (X.Q j 0)) = _
    rw [push_df, hP1, hP0, placeDifference_eq_sub _ _ (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) 0)]
  have hunit : IsUnit (C.pt j (b.j z)) := principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr j hz)
  rw [hsub, map_sub, (X.pt _ z1 hz1).2.2.2 hg1, (X.pt _ z0 hz0).2.2.2 hg0, (X.pt j z hz).2.2.2 h, h1 _ hunit, ← he1]
  exact unitClass_substitution_point C ζ π U hU.2.2.2 hpi (hU.2.2.1 _) (hU.1 _) (hU.2.1 _).1 (hU.2.1 _).2 hz1 hz0
    (he0.trans (map_zero _))

theorem substitution_on_classes_of_isSubstitutionDatum (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (hU : IsSubstitutionDatum (C := C) ζ π U)
    (ψ : C.toCe.Q →+ C.toCe.Q) (h1 : ∀ u, IsUnit u → ψ (C.toCe.cl u) = C.toCe.cl (ζ u)) (x : M.SameDiscClasses) :
    ψ (X.io x) = X.io (PicPushRestrict s (preservesIntegralConstants_of_OnK_one hs ht) x) := by
  obtain ⟨x, hx⟩ := x
  have hx' := hx
  rw [X.cls.2] at hx'
  refine AddSubgroup.closure_induction
    (p := fun y _ => ∀ hy : y ∈ M.SameDiscClasses, ψ (X.io ⟨y, hy⟩) = X.io (PicPushRestrict s (preservesIntegralConstants_of_OnK_one hs ht) ⟨y, hy⟩))
    ?_ ?_ ?_ ?_ hx' hx
  · rintro _ ⟨j, z, hz, rfl⟩ hy
    exact picPushRestrict_gen X s hs ht ζ hex π U hU ψ h1 j z hz hy _
  · intro hy
    rw [show (⟨0, hy⟩ : M.SameDiscClasses) = 0 from rfl]
    simp only [map_zero]
  · intro a c ha hc iha ihc hy
    have haP : a ∈ M.SameDiscClasses := by rw [X.cls.2]; exact ha
    have hcP : c ∈ M.SameDiscClasses := by rw [X.cls.2]; exact hc
    rw [show (⟨a + c, hy⟩ : M.SameDiscClasses) = ⟨a, haP⟩ + ⟨c, hcP⟩ from rfl]
    simp only [map_add]
    rw [iha haP, ihc hcP]
  · intro a ha iha hy
    have haP : a ∈ M.SameDiscClasses := by rw [X.cls.2]; exact ha
    rw [show (⟨-a, hy⟩ : M.SameDiscClasses) = -⟨a, haP⟩ from rfl]
    simp only [map_neg]
    rw [iha haP]

end O6eI

theorem substitution_on_classes_of (hN4 : N4) : O6e := by
  intro l r f _ k ρ R Ω κ F _ _ _ _ _ P b M τ S X s ζ hs ht _ hzh hmo _
  obtain ⟨π, U, hU⟩ := hzh.2.2.2.2.2.1
  obtain ⟨ψ, s', h1, _, h3⟩ := exists_induced_map_on_classes hN4 S ζ hmo
  refine ⟨s', levelComponent_eq_unitClass_map S ζ ψ s' h1 h3, ?_⟩
  intro y z hyz n
  obtain ⟨h, hzn⟩ := hyz n
  refine ⟨semilinearAutPreservesPicSubgroup_holds l Ω κ F b M s (preservesIntegralConstants_of_OnK_one hs ht).1 ht _ h, ?_⟩
  rw [h3 z n, hzn]
  exact substitution_on_classes_of_isSubstitutionDatum X s hs ht ζ.toRingHom hzh.1 π U hU ψ h1 ⟨y n, h⟩

end PadicSections.G.LocalCurveModels
