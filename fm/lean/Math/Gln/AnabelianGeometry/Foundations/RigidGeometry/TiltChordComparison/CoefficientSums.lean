import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.Reduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.ConstantCoefficients
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LineLeadingTerm
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem mem_integerSubring_iff {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {c : ℂ_[l]} : c ∈ IntegerSubring₃ k ↔ c ∈ k.1 ∧ ‖c‖ ≤ 1 :=
  ⟨fun h => ⟨mem_field_of_mem_integerSubring h, norm_le_one_of_mem_integerSubring h⟩, fun h => Subring.subset_closure h⟩

theorem isClosed_integerSubring {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : IsClosed (IntegerSubring₃ k : Set ℂ_[l]) := by
  have hk : IsClosed (k.1 : Set ℂ_[l]) := by
    haveI : FiniteDimensional ℚ_[l] k.1.toSubalgebra.toSubmodule := k.2
    exact Submodule.closed_of_finiteDimensional k.1.toSubalgebra.toSubmodule
  have e : (IntegerSubring₃ k : Set ℂ_[l]) = (k.1 : Set ℂ_[l]) ∩ Metric.closedBall 0 1 := by
    ext c
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact mem_integerSubring_iff
  rw [e]
  exact hk.inter Metric.isClosed_closedBall

theorem toIntegerSubring_of_mem {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {c : ℂ_[l]} (h : c ∈ IntegerSubring₃ k) : (ToIntegerSubring c : IntegerSubring₃ k) = ⟨c, h⟩ := by
  unfold ToIntegerSubring; rw [dif_pos h]

theorem continuous_cover_coeffMap {l r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {D : PolarGapData r (IntegerSubring₃ k)} {B K' : Type} [NormedField B] [NormedCommRing K']
    (C' : PolarGapLaurentChart D B K') : Continuous C'.ι :=
  AddMonoidHomClass.continuous_of_bound C'.ι 1 fun c => by rw [one_mul]; exact C'.io c

theorem hasSum_coeffMap_toIntegerSubring {l r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {D : PolarGapData r (IntegerSubring₃ k)} {B K' : Type} [NormedField B] [NormedCommRing K']
    (C' : PolarGapLaurentChart D B K') {α : Type} {g : α → ℂ_[l]} {s : ℂ_[l]} (hg : ∀ a, g a ∈ IntegerSubring₃ k) (h : HasSum g s) :
    s ∈ IntegerSubring₃ k ∧ HasSum (fun a => C'.ι (ToIntegerSubring (g a))) (C'.ι (ToIntegerSubring s)) := by
  have hs : s ∈ IntegerSubring₃ k := (isClosed_integerSubring k).mem_of_tendsto h (Eventually.of_forall fun t => Subring.sum_mem _ fun a _ => hg a)
  refine ⟨hs, ?_⟩
  have h2 : HasSum (fun a => (⟨g a, hg a⟩ : IntegerSubring₃ k)) ⟨s, hs⟩ := by
    have hi : Topology.IsInducing ((IntegerSubring₃ k).subtype : IntegerSubring₃ k →+* ℂ_[l]) := Topology.IsInducing.subtypeVal
    exact (hi.hasSum_iff (fun a => (⟨g a, hg a⟩ : IntegerSubring₃ k)) ⟨s, hs⟩).1 (by exact h)
  have h3 := h2.map C'.ι.toAddMonoidHom (continuous_cover_coeffMap C')
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at h3
  rw [toIntegerSubring_of_mem hs]
  convert h3 using 2 with a
  rw [toIntegerSubring_of_mem (hg a)]
  rfl

end PadicSections.G.LocalCurveModels
