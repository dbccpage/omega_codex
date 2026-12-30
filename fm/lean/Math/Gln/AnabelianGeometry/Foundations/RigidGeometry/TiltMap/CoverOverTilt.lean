import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.NearParameters
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.InverseRelation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.ReadingInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U0Bw
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)
  {a : O} {a' : S} {γ : C.toCe.Q → Pt a'}

theorem parameter_class_point_eq (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) (e : C.ι a = a') (hGa : ReadsClassesAsPointsNearZero C a' γ) {w : S} (hw : ‖w‖ < 1) :
    tc (γ (C.toCe.cl (C.pt 0 w))) = w := by
  subst e; exact tc_gamma_cl_pt₂ C hG1 hW hS h2 ha ha1 hGa hw

theorem eq_class_point_parameter_over_tilt (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) (e : C.ι a = a') (hGa : ReadsClassesAsPointsNearZero C a' γ) {g : C.toCe.Q} (hg : g ∈ C.toCe.G 1) :
    ‖tc (γ g)‖ < 1 ∧ g = C.toCe.cl (C.pt 0 (tc (γ g))) := by
  subst e; exact eq_class_point_parameter C hG1 hW hS h2 ha ha1 hGa hg

theorem sub_mem_nearOriginSubgroup_iff_parameter (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) (e : C.ι a = a') (hGa : ReadsClassesAsPointsNearZero C a' γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    {P P' : Pt a'} (hP : P ∈ NearOriginSubgroup a' 1) (hP' : P' ∈ NearOriginSubgroup a' 1) :
    P - P' ∈ NearOriginSubgroup a' δ ↔ ‖tc P - tc P'‖ ≤ δ := by
  subst e; exact near_points_iff_near_parameters C hG1 hW hS h2 ha ha1 hGa hδ0 hδ hP hP'

theorem sub_mem_nearOriginSubgroup_iff_coords (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) (e : C.ι a = a') : (∃ γ : C.toCe.Q → Pt a', ReadsClassesAsPointsNearZero C a' γ) ∧
    ∀ δ < (1 : ℝ), ∀ (p p' : Pt a') x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup a' δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ) := by
  subst e; exact hG1 O S K D C a hW hS h2 ha ha1
end U0Bw

section U0B
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B]

theorem norm_residue_tilt_eq_one (Y : TiltedEllipticCover E B) (c : b.O) (hc : ‖b.j c‖ = 1) : ‖algebraMap κ B (b.r c)‖ = 1 := by
  have hT := Y.tt.1
  have : IsUltrametricDist ℂ_[l] := inferInstance
  have h1 := (hT.ul.2.2.2.2 c).1
  rw [← (hT.iv.1 _).1]
  have e : Y.sh (algebraMap κ B (b.r c)) = (Y.sh (algebraMap κ B (b.r c)) - b.j c) + b.j c := by ring
  rw [e]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hc]; exact h1.ne) |>.trans (by rw [hc]; exact max_eq_right h1.le)

theorem exists_cover_of_lift_over_tilt (hL0 : L0) (hL2 : L2) {X : ModelInDiscsAtInfinity M τ S.C} (Y : TiltedEllipticCover E B) (U : TiltedModelCover X Y) :
    ∃ (KB : Type) (_ : NormedCommRing KB) (CB : PolarGapLaurentChart E.D B KB), CB.ι = U.C.ι ∧ CB.ι E.la = algebraMap κ B a ∧
      ‖(2 : B)‖ = 1 ∧ ‖CB.ι E.la‖ = 1 ∧ ‖CB.ι E.la - 1‖ = 1 := by
  have hT := Y.tt.1
  obtain ⟨KB, iKB, ⟨L⟩⟩ := hL0 0 B hT.ul.1
  obtain ⟨CB, -, hCι⟩ := hL2 0 (IntegerSubring₃ k) B KB E.D L U.C.ι U.C.io
  obtain ⟨c₀, hc₀j, hc₀r⟩ := E.ok.2.2.2.2.1
  have hla : CB.ι E.la = algebraMap κ B a := by
    rw [hCι, U.xt.2.2.1 E.la, ← hc₀j, U.xt.2.1 c₀, hc₀r]
  obtain ⟨hn1, hn2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E
  have hOk : IsLegendreParameter a := E.ok.2.1.1
  refine ⟨KB, iKB, CB, hCι, hla, ?_, ?_, ?_⟩
  · have e1 : ((2 : b.O) : Ω) = 2 := by norm_cast
    have e2 : b.r (2 : b.O) = 2 := map_ofNat b.r 2
    have h := norm_residue_tilt_eq_one Y 2 (by rw [e1, map_ofNat]; exact h2n)
    rwa [e2, map_ofNat] at h
  · rw [hla, ← hc₀r]; exact norm_residue_tilt_eq_one Y c₀ (by rw [hc₀j]; exact hn1)
  · rw [hla, ← hc₀r]
    have h := norm_residue_tilt_eq_one Y (c₀ - 1) (by simpa [hc₀j] using hn2)
    simpa using h
end U0B
end PadicSections.G.LocalCurveModels
