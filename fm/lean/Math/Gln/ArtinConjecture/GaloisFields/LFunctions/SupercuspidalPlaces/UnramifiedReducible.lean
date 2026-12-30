import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.GammaEqualsEpsilon
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValuesSupercuspidal
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open LocalCorrespondence LocalCorrespondence.LF MeasureTheory
open scoped Classical
namespace ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces
variable {x : LocalCorrespondence.LF}

theorem isDual_symm {N : ℕ} {σ τ : Irr x N} (h : σ.IsDual τ) : τ.IsDual σ := by
  obtain ⟨B, hB, hinv⟩ := h
  refine ⟨B.flip, fun h0 => hB ?_, fun g a b => ?_⟩
  · ext a b
    have := congrArg (fun F => F b a) h0
    simpa using this
  · simp [hinv]

theorem deg_mul (w w' : x.W) : deg (w * w') = deg w + deg w' := by
  simp [deg]

theorem deg_zpow (w : x.W) (k : ℤ) : deg (w ^ k) = k * deg w := by
  simp [deg]

theorem unr_irr_false {N : ℕ} (V : WD x N) (hU : V.Unr) (hI : V.Irr) (h2 : 2 ≤ N) : False := by
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob x
  have hinv0 : ∀ w : x.W, deg w = 0 → V.ρ w = 1 := by
    intro w hw
    have hmem : ∀ a, a ∈ V.inv := fun a => by rw [hU.2]; trivial
    have key : ∀ a : Fin N → ℂ, Matrix.mulVec (V.ρ w - 1) a = 0 := by
      intro a
      have := hmem a
      simp only [WD.inv, Submodule.mem_iInf] at this
      exact this w hw
    ext i j
    have := congrFun (key (Pi.single j 1)) i
    simpa [Matrix.sub_mulVec, Matrix.mulVec_single, sub_eq_zero] using this
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin (V.ρ Φ))
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hvΦ : Matrix.mulVec (V.ρ Φ) v = lam • v := by
    have := hv.apply_eq_smul
    simpa using this
  let H : Subgroup x.W :=
    { carrier := {w | ∃ c : ℂ, Matrix.mulVec (V.ρ w) v = c • v}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro w w' ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨c' * c, ?_⟩
        rw [map_mul, ← Matrix.mulVec_mulVec, hc', Matrix.mulVec_smul, hc, smul_smul]
      inv_mem' := by
        rintro w ⟨c, hc⟩
        have h1 : Matrix.mulVec (V.ρ w⁻¹) (Matrix.mulVec (V.ρ w) v) = v := by
          rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
        rw [hc, Matrix.mulVec_smul] at h1
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_smul] at h1
          exact hv0 h1.symm
        refine ⟨c⁻¹, ?_⟩
        rw [eq_inv_smul_iff₀ hc0]; exact h1 }
  have hΦH : Φ ∈ H := ⟨lam, hvΦ⟩
  have hall : ∀ w : x.W, w ∈ H := by
    intro w
    have e : w = (w * Φ ^ (deg w)) * Φ ^ (-deg w) := by group
    rw [e]
    refine H.mul_mem ?_ (H.zpow_mem hΦH _)
    refine ⟨1, ?_⟩
    rw [hinv0 _ (by rw [deg_mul, deg_zpow, hΦ]; ring), Matrix.one_mulVec, one_smul]
  have hS := hI.2 (Submodule.span ℂ {v}) (by
    intro w a ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨c, hc⟩ := hall w
    rw [Matrix.mulVec_smul, hc, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  rcases hS with hS | hS
  · exact hv0 (by simpa using (Submodule.span_singleton_eq_bot.1 hS))
  · have h1 := finrank_span_singleton (K := ℂ) hv0
    rw [hS, finrank_top, Module.finrank_fin_fun] at h1
    omega

end ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces
