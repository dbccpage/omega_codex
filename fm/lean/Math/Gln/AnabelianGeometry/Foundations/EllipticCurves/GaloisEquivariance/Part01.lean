import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GaloisEquivariance.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOnPoints
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Uniqueness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.NearParameters
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.TiltSum
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Existence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.ReadingInjective
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.DifferenceParameter
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.TranslateLifts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.NearPointDifferences
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnPicard.ResidueAutomorphism
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalFormUniqueness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.CompatibleSystemsLimit
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarParts.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U4EA
variable {l : ℕ} [Fact l.Prime]

def GaloisFieldAut (σ : Au l) : ConstantPreservingAut₃ ℂ_[l] ℂ_[l] where
  σ := σ
  keep := fun c => ⟨σ c, rfl⟩
  keep_symm := fun c => ⟨σ.symm c, rfl⟩

def GaloisPointMap (σ : Au l) {la : ℂ_[l]} (h : σ la = la) : Pt la →+ Pt la :=
  AutomorphismOnPoints (GaloisFieldAut σ) la h

theorem coords_galoisPointMap (σ : Au l) {la : ℂ_[l]} (h : σ la = la) {p : Pt la} {x y : ℂ_[l]} (hp : HasAffineCoordinates₂ p x y) :
    HasAffineCoordinates₂ (GaloisPointMap σ h p) (σ x) (σ y) := co_automorphismOnPoints (GaloisFieldAut σ) la h hp

theorem co_symm_of_co_conj (σ : Au l) {la : ℂ_[l]} (h : σ la = la) {p : Pt la} {x y : ℂ_[l]}
    (hp : HasAffineCoordinates₂ (GaloisPointMap σ h p) x y) : HasAffineCoordinates₂ p (σ.symm x) (σ.symm y) := by
  rcases PadicSections.G.LtL_TR_A.co_cases p with rfl | ⟨x0, y0, h0⟩
  · rw [map_zero] at hp
    obtain ⟨_, hh⟩ := hp
    cases hh
  · have h1 := coords_galoisPointMap σ h h0
    obtain ⟨e1, e2⟩ := PadicSections.G.LtL_TR_A.co_eq h1 hp
    rw [← e1, ← e2, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    exact h0

theorem galoisPointMap_mem_nearOriginSubgroup (σ : Au l) (hn : ∀ z, ‖σ z‖ = ‖z‖) {la : ℂ_[l]} (h : σ la = la) {δ : ℝ} {p : Pt la}
    (hp : p ∈ NearOriginSubgroup la δ) : GaloisPointMap σ h p ∈ NearOriginSubgroup la δ := by
  have key : NearOriginSubgroup la δ ≤ (NearOriginSubgroup la δ).comap (GaloisPointMap σ h) := by
    refine (AddSubgroup.closure_le _).2 fun q hq => ?_
    refine AddSubgroup.subset_closure fun x y hc => ?_
    have h1 := hq _ _ (co_symm_of_co_conj σ h hc)
    have ex : ‖σ.symm x‖ = ‖x‖ := by rw [← hn (σ.symm x), RingEquiv.apply_symm_apply]
    have ey : ‖σ.symm y‖ = ‖y‖ := by rw [← hn (σ.symm y), RingEquiv.apply_symm_apply]
    rw [ex, ey] at h1
    exact h1
  exact key hp

theorem tc_galoisPointMap (σ : Au l) {la : ℂ_[l]} (h : σ la = la) (p : Pt la) :
    tc (GaloisPointMap σ h p) = σ (tc p) := by
  rcases PadicSections.G.LtL_TR_A.co_cases p with rfl | ⟨x0, y0, h0⟩
  · rw [map_zero, pointParameter_zero, map_zero]
  · obtain ⟨hn0, rfl⟩ := h0
    obtain ⟨hn1, he⟩ := coords_galoisPointMap σ h ⟨hn0, rfl⟩
    rw [he, pointParameter_some, pointParameter_some, map_div₀, map_neg]

theorem continuous_aut_of_norm_eq (σ : Au l) (hn : ∀ z, ‖σ z‖ = ‖z‖) : Continuous σ :=
  AddMonoidHomClass.continuous_of_bound σ 1 fun x => by rw [hn, one_mul]

theorem aut_map_tsum_of_norm_eq (σ : Au l) (hn : ∀ z, ‖σ z‖ = ‖z‖) (f : ℕ → ℂ_[l]) :
    σ (∑' n, f n) = ∑' n, σ (f n) := by
  have hc := continuous_aut_of_norm_eq σ hn
  have hn' : ∀ z, ‖σ.symm z‖ = ‖z‖ := fun z => by rw [← hn (σ.symm z), RingEquiv.apply_symm_apply]
  have hc' : Continuous σ.symm := AddMonoidHomClass.continuous_of_bound σ.symm 1 fun x => by rw [hn', one_mul]
  by_cases hs : Summable f
  · exact hs.map_tsum σ hc
  · have hs' : ¬ Summable fun n => σ (f n) := by
      intro h2
      apply hs
      have := h2.map σ.symm hc'
      have e : (⇑(RingEquiv.symm σ) ∘ fun n => σ (f n)) = f := funext fun n => RingEquiv.symm_apply_apply σ (f n)
      rwa [e] at this
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

theorem mem_field_of_mem_integerSubring₂ {k : FinitePadicSubfield l} {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) : c ∈ k.1 := by
  have : IntegerSubring₃ k ≤ k.1.toSubalgebra.toSubring := Subring.closure_le.2 fun c hc => hc.1
  exact this hc

theorem cover_transfer_hypotheses_of_galois {r : ℕ} {k : FinitePadicSubfield l} {ρ : ℝ} {K : Type} [NormedCommRing K] {D : PolarGapData r (IntegerSubring₃ k)} (C : PolarGapLaurentChart D ℂ_[l] K)
    (hι : C.ι = (IntegerSubring₃ k).subtype) {σ : Au l} (hσ : IsIsometryFixingField k σ) (h0 : 0 < ρ) (h1 : ρ < 1) : IsCompatibleApproximateHom C C σ ρ := by
  refine ⟨h0, h1, ⟨?_, fun x y _ _ => ⟨?_, ?_, ?_⟩⟩, fun c _ => ?_⟩
  · simp [h0.le]
  · rw [hσ.1]; exact le_max_left _ _
  · simp [h0.le]
  · simp [h0.le]
  · rw [hι]
    have : σ (c : ℂ_[l]) = c := hσ.2 _ (mem_field_of_mem_integerSubring₂ c.2)
    simp [this, h0.le]

theorem at_lift_sub_mem_filtration {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)
    {s : ℂ_[l] → ℂ_[l]} {ρ : ℝ} (hy : IsCompatibleApproximateHom C C s ρ) {ψ : C.toCe.Z l →+ C.toCe.Z l} (hf : C.LiftsCoefficientMap C s ρ ψ)
    (x : C.toCe.Z l) (n : ℕ) {g' : C.toCe.Q} (hr : IsClassLift C C s ρ (C.toCe.at x n) g') :
    C.toCe.at (ψ x) n - g' ∈ C.toCe.G ρ := by
  obtain ⟨u, hu, hcu⟩ := exists_oneUnit_class_eq oneUnitNormalForm_holds C.toCe ((x.1 n).2)
  obtain ⟨u', hap, -⟩ := existsCoeffLift_holds r O ℂ_[l] K ℂ_[l] K D C C s ρ hy u (oneUnit_norm_le_one C.toCe hu)
  have h1 := hf x n u u' hu hcu.symm hap
  have h2 := hr u u' hu hcu hap
  have := add_mem h1 h2
  rwa [sub_add_sub_cancel] at this
end U4EA
end PadicSections.G.LocalCurveModels
