import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.ConjugationContinuous

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

section Gen

variable {k L LN T T' : Type} [Field k] [Field L] [Field LN] [Field T] [Field T'] [Algebra k L] [Algebra k LN]
  [Algebra L T] [Algebra LN T']

theorem comap_ne_top_and_constants_mem (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y))
    (hk : ∀ x : k, ∃ y : k, thL (algebraMap k L x) = algebraMap k LN y) (W : ValuationSubring T')
    (hW : W ≠ ⊤) (hc : ∀ c : k, algebraMap LN T' (algebraMap k LN c) ∈ W) :
    W.comap Th.toRingHom ≠ ⊤ ∧ ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W.comap Th.toRingHom := by
  refine ⟨fun htop => hW ?_, fun c => ?_⟩
  · ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have h : Th.symm x ∈ W.comap Th.toRingHom := htop ▸ trivial
    rw [ValuationSubring.mem_comap] at h
    simpa using h
  · obtain ⟨y, hy⟩ := hk c
    rw [ValuationSubring.mem_comap]
    change Th (algebraMap L T (algebraMap k L c)) ∈ W
    rw [hTh, hy]
    exact hc y

theorem comap_comap_algebraMap_of_semilinear (thL : L ≃+* LN) (Th : T ≃+* T')
    (hTh : ∀ y, Th (algebraMap L T y) = algebraMap LN T' (thL y)) (W : ValuationSubring T') :
    (W.comap Th.toRingHom).comap (algebraMap L T) = (W.comap (algebraMap LN T')).comap thL.toRingHom := by
  ext x
  simp only [ValuationSubring.mem_comap]
  change Th (algebraMap L T x) ∈ W ↔ _
  rw [hTh]
  rfl

end Gen

theorem map_sigmaPlaceStabilizer_galConjMulEquiv {K : Type} [Field K] {Si : Set ℕ} {L A LN AN : Type} [Field L] [Field A]
    [Algebra (HE.Cl K) L] [Algebra L A] [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN]
    {S0 : Set (HPlace (HE.Cl K) L)} {S0' : Set (HPlace (HE.Cl K) LN)} (thL : L ≃+* LN)
    (Th : sgT (HE.Cl K) L A Si S0 ≃+* sgT (HE.Cl K) LN AN Si S0')
    (hTh : ∀ y, Th (algebraMap L _ y) = algebraMap LN _ (thL y))
    (W : sigmaTowerPlace (HE.Cl K) L A Si S0) (W' : sigmaTowerPlace (HE.Cl K) LN AN Si S0')
    (hW : W'.1 = W.1.comap Th.symm.toRingHom) :
    (sigmaPlaceStabilizer W).map (galConjMulEquiv thL Th hTh).toMonoidHom = sigmaPlaceStabilizer W' := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩ b
    change Th (σ (Th.symm b)) ∈ W'.1 ↔ b ∈ W'.1
    rw [hW, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change Th.symm (Th (σ (Th.symm b))) ∈ W.1 ↔ Th.symm b ∈ W.1
    rw [RingEquiv.symm_apply_apply]
    exact hσ (Th.symm b)
  · intro hτ
    refine ⟨(galConjMulEquiv thL Th hTh).symm τ, ?_, by simp⟩
    intro a
    have h := hτ (Th a)
    rw [hW, ValuationSubring.mem_comap, ValuationSubring.mem_comap] at h
    change Th.symm (τ (Th a)) ∈ W.1 ↔ Th.symm (Th a) ∈ W.1 at h
    rw [RingEquiv.symm_apply_apply] at h
    exact h

end ProSigmaTower
end G
end PadicSections
