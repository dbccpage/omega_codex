import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.NormalForms
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.GaloisAction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.FrobeniusIterates
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section H
variable {K : Type} [NormedCommRing K]

theorem at_nsmul_tower (C : Ce K) {l : ℕ} (y : C.Z l) (c n : ℕ) : C.at (c • y) n = c • C.at y n := rfl

theorem at_eq_pow_smul_at_add (C : Ce K) {l : ℕ} (y : C.Z l) (n m : ℕ) : C.at y n = (l ^ m) • C.at y (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, ← prime_nsmul_component_succ C y (n + m), pow_succ, mul_nsmul, smul_comm]
    rfl

theorem eq_zero_of_prime_pow_smul_tower (C : Ce K) {l : ℕ} (y : C.Z l) (c : ℕ) (h : (l ^ c) • y = 0) : y = 0 := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  show C.at y n = 0
  have h2 : C.at ((l ^ c) • y) (n + c) = 0 := by rw [h]; rfl
  rw [at_nsmul_tower] at h2
  rw [at_eq_pow_smul_at_add C y n c, h2]

theorem ce_filtration_mono (C : Ce K) {a b : ℝ} (h : a ≤ b) : C.G a ≤ C.G b :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem iterate_apply_iterate_symm {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] [Module ℚ_[l] M] (e : M ≃ₗ[ℚ_[l]] M) (r : ℕ) (y : M) :
    (⇑e)^[r] ((⇑e.symm)^[r] y) = y := by
  induction r generalizing y with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', LinearEquiv.apply_symm_apply, ih]

end H

section T
variable {r : ℕ} {O S S2 K K2 : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing S2] [NormedCommRing K]
  [NormedCommRing K2] {D : PolarGapData r O}

theorem h_map_eq_of_h_eq (C : PolarGapLaurentChart D S K) (C2 : PolarGapLaurentChart D S2 K2) (T : S → S2) (hT0 : T 0 = 0) (Ψ : K → K2)
    (hup : C.Up C2.toLr T Ψ) (z : K) (hz : C.h z = z) : C2.h (Ψ z) = Ψ z := by
  have hup' : ∀ x j i, C2.co (Ψ x) j i = T (C.co x j i) := hup
  rw [(C.ft z).2.2.2] at hz
  rw [(C2.ft (Ψ z)).2.2.2]
  obtain ⟨h1, h2⟩ := hz
  refine ⟨fun j i hi => by rw [hup', h1 j i hi, hT0], fun p hp => ?_⟩
  have h3 := h2 p hp
  simp only [po] at h3 ⊢
  rw [hup', h3, hT0]

theorem at_lift_eq_cl_map {l : ℕ} (C : PolarGapLaurentChart D S K) (C2 : PolarGapLaurentChart D S2 K2) (T : S → S2) (Ψ : K → K2) (hup : C.Up C2.toLr T Ψ)
    (τ : C.toCe.Z l →+ C2.toCe.Z l) (hτ : C.LiftsCoefficientMap C2 T 0 τ) (y : C.toCe.Z l) (n : ℕ) (u : K) (hu : U1 u)
    (hy : C.toCe.at y n = C.toCe.cl u) : C2.toCe.at (τ y) n = C2.toCe.cl (Ψ u) := by
  have hup' : ∀ x j i, C2.co (Ψ x) j i = T (C.co x j i) := hup
  exact sub_eq_zero.mp (eq_zero_of_mem_level_zero _ _ (hτ y n u (Ψ u) hu hy fun j i => by rw [hup', sub_self, norm_zero]))

end T

end PadicSections.G.LocalCurveModels
