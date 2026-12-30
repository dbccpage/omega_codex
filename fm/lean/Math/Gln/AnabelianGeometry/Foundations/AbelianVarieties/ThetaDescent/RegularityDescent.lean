import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational

noncomputable section

open Classical

namespace PadicSections.G.SeparableSplittingDescent

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaMultiplierRationality

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem isSeparable_mono_intermediateField {E1 E2 : IntermediateField K Ω} (hle : E1 ≤ E2) {a : Ω}
    (ha : IsSeparable E1 a) : IsSeparable E2 a := by
  let _ : Algebra E1 E2 := RingHom.toAlgebra (IntermediateField.inclusion hle)
  have : IsScalarTower E1 E2 Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.tower_top (L := E2)

theorem exists_eq_nsmul_add_lattice {m : ℕ} (hs : ∀ Y : T.M, ∃ X : T.M, m • X - Y ∈ T.Λ) (Y : T.M) :
    ∃ X y, y ∈ T.Λ ∧ Y = m • X + y := by
  obtain ⟨X, hX⟩ := hs Y
  refine ⟨X, Y - m • X, ?_, by abel⟩
  rw [show Y - m • X = -(m • X - Y) by abel]
  exact T.Λ.neg_mem hX

theorem regular_descend_nsmul (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (hC0 : C0)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (m : ℕ) (hm : ¬ p ∣ m)
    (hs : ∀ Y : T.M, ∃ X : T.M, m • X - Y ∈ T.Λ) (D G F : T.M → Ω)
    (hGF : ∀ X, ∀ y ∈ T.Λ, G (m • X + y) = F X)
    (hD : ∀ X, ∀ y ∈ T.Λ, D (m • X + y) ≠ 0 → D (m • X) ≠ 0)
    (hF : T.IsRationalPeriodicFunction L (fun X => D (m • X)) F) : T.IsRationalPeriodicFunction L D G := by
  have hC4 := (hC0 p K k Ω hp hU).2.2.2
  refine ⟨fun Y hY => ?_, fun s Y hsL hd => ?_⟩
  · obtain ⟨X, y, hy, rfl⟩ := exists_eq_nsmul_add_lattice hs Y
    have hDX := hD X y hy hY
    obtain ⟨h1, -, h3⟩ := hF.1 X hDX
    rw [hGF X y hy]
    refine ⟨?_, fun y' hy' => ?_, fun σ hσ => ?_⟩
    · set L' : IntermediateField K Ω := L ⊔ T.fl (m • X) with hL'
      have hle : T.fl (m • X) ≤ T.fl (m • X + y) := by
        have e := hT.o5d (m • X + y) y
        rw [add_sub_cancel_right, hT.o5c y hy, sup_bot_eq] at e
        exact e
      have hmem : F X ∈ L' := by
        apply hC4 L' (F X)
        · intro σ hσ
          have hσL : ∀ c ∈ L, σ c = c := fun c hc => hσ c ((le_sup_left : L ≤ L') hc)
          have hσf : ∀ a ∈ T.fl (m • X), σ a = a := fun a ha => hσ a ((le_sup_right : T.fl (m • X) ≤ L') ha)
          have hla := hT.o5e (m • X) σ hσf
          rw [← h3 σ hσL, ← hGF (σ • X) 0 T.Λ.zero_mem, ← hGF X _ hla]
          congr 1
          rw [add_zero, add_sub_cancel, smul_comm]
        · have hsub : L ⊔ T.fl X ≤ (separableClosure L' Ω).restrictScalars K := by
            refine sup_le (fun c hc => ?_) (fun a ha => ?_)
            · rw [IntermediateField.mem_restrictScalars]
              exact (separableClosure L' Ω).algebraMap_mem ⟨c, (le_sup_left : L ≤ L') hc⟩
            · rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
              exact isSeparable_mono_intermediateField (le_sup_right : T.fl (m • X) ≤ L') (hT.o12 m hm X a ha)
          have := hsub h1
          rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff] at this
          exact this
      exact (sup_le_sup_left hle L) hmem
    · rw [add_assoc, hGF X _ (T.Λ.add_mem hy hy')]
    · have hσy : σ • y ∈ T.Λ := (hT.o4 σ).1 y hy
      have e : σ • (m • X + y) = m • (σ • X) + σ • y := by rw [smul_add, smul_comm]
      rw [e, hGF _ _ hσy, h3 σ hσ]
  · obtain ⟨X, y, hy, rfl⟩ := exists_eq_nsmul_add_lattice hs Y
    have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (k0_le hU L hL hc)
    have hry : T.red s y ∈ T.Λ := (hT.o8 s hsk).1 y hy
    have e : T.red s (m • X + y) = m • T.red s X + T.red s y := by rw [map_add, map_nsmul]
    rw [e] at hd ⊢
    rw [hGF X y hy, hGF _ _ hry]
    exact hF.2 s X hsL (hD _ _ hry hd)

end PadicSections.G.SeparableSplittingDescent
