import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.Linearity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.Separatedness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem exists_tower_at_eq_map {K : Type} [NormedCommRing K] (C : Ce K) {l : ℕ} (ψQ : C.Q →+ C.Q)
    (hG : ∀ g ∈ C.G 1, ψQ g ∈ C.G 1) (x : C.Z l) :
    ∃ y : C.Z l, ∀ n, C.at y n = ψQ (C.at x n) := by
  refine ⟨⟨fun n => ⟨ψQ (x.1 n).1, hG _ (x.1 n).2⟩, ?_⟩, fun n => rfl⟩
  refine AddMonoidHom.mem_ker.mpr (funext fun n => ?_)
  have h := prime_nsmul_component_succ C x n
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, sub_eq_zero]
  apply Subtype.ext
  simp only [Ce.at] at h
  simp [LinearMap.funLeft, ← h, map_nsmul]

variable {l : ℕ} [Fact l.Prime] {r : ℕ} {k : FinitePadicSubfield l} {K : Type} [NormedCommRing K] {D : PolarGapData r (IntegerSubring₃ k)}

theorem coe_integerSubring_mem (c : IntegerSubring₃ k) : (c : ℂ_[l]) ∈ k.1 := by
  have : IntegerSubring₃ k ≤ k.1.toSubring := by
    rw [IntegerSubring₃, Subring.closure_le]
    intro c hc
    exact hc.1
  exact this c.2

theorem continuous_of_gk {σ : Au l} (hσ : IsIsometryFixingField k σ) : Continuous σ :=
  (AddMonoidHomClass.isometry_of_norm σ hσ.1).continuous

theorem exists_ringHom_co_eq_galois (C : PolarGapLaurentChart D ℂ_[l] K) {σ : Au l} (hσ : IsIsometryFixingField k σ) :
    ∃ ψ : K →+* K, ∀ x j i, C.co (ψ x) j i = σ (C.co x j i) := by
  obtain ⟨ψ, hψ⟩ := (L1_holds r ℂ_[l] K C.toLr).2.2.2 ℂ_[l] K C.toLr σ.toRingHom fun s => (hσ.1 s).le
  exact ⟨ψ, fun x j i => hψ x j i⟩

theorem galois_twist_isometry_and_compat (C : PolarGapLaurentChart D ℂ_[l] K) (hι : C.ι = (IntegerSubring₃ k).subtype) {σ : Au l} (hσ : IsIsometryFixingField k σ) (ψ : K →+* K)
    (hψ : ∀ x j i, C.co (ψ x) j i = σ (C.co x j i)) :
    (∀ x, ‖ψ x‖ = ‖x‖) ∧ C.toCe.IsContractingMorphism C.toCe ψ ∧ (∀ x, C.h x = x → C.h (ψ x) = ψ x) := by
  have hn : ∀ x, ‖ψ x‖ ≤ ‖x‖ := fun x => (C.nr (ψ x) ‖x‖ (norm_nonneg _)).2 fun j i => by
    rw [hψ, hσ.1]; exact norm_co_le_norm C.toLr x j i
  have hn' : ∀ x, ‖x‖ ≤ ‖ψ x‖ := fun x => (C.nr x ‖ψ x‖ (norm_nonneg _)).2 fun j i => by
    rw [← hσ.1, ← hψ]; exact norm_co_le_norm C.toLr (ψ x) j i
  have hpo : ∀ x, po (C.co (ψ x)) = fun p => σ (po (C.co x) p) := fun x => funext fun p => hψ x _ _
  have hc := continuous_of_gk hσ
  have hfix : ∀ o, σ (C.ι o) = C.ι o := by
    intro o; rw [hι]; exact hσ.2 _ (coe_integerSubring_mem o)
  refine ⟨fun x => le_antisymm (hn x) (hn' x), fun x => ⟨hn x, fun hx => ?_, fun hx => ?_⟩, fun x hx => ?_⟩
  · rw [(C.ft x).1] at hx
    rw [(C.ft (ψ x)).1]
    intro j n
    convert (hx j n).map σ hc using 1
    · funext p
      simp only [Function.comp, map_mul, hfix, hpo]
    · rw [map_sub, hψ]
      split_ifs <;> simp [hψ]
  · rw [(C.ft x).2.1] at hx
    rw [(C.ft (ψ x)).2.1, hpo, hx]
    funext p
    simp
  · rw [(C.ft x).2.2.2] at hx
    rw [(C.ft (ψ x)).2.2.2]
    obtain ⟨h1, h2⟩ := hx
    refine ⟨fun j i hi => by rw [hψ, h1 j i hi, map_zero], fun p hp => ?_⟩
    rw [hpo]
    show σ (po (C.co x) p) = 0
    rw [h2 p hp, map_zero]

end PadicSections.G.LocalCurveModels
