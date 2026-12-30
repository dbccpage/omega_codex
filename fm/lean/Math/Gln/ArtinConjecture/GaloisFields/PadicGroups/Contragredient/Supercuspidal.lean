import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.EllipticSupercuspidal
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.EllipticSupercuspidalDual

theorem wd_irr_of_dual {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : V.IsDual U) (hV : V.Irr) : U.Irr := by
  obtain ⟨B, -, hB⟩ := h
  refine ⟨hV.1, fun S hS => ?_⟩
  have key : ∀ w : x.W, (V.ρ w)ᵀ * (B : LocalCorrespondence.Mat n) = (B : LocalCorrespondence.Mat n) * U.ρ w⁻¹ := by
    intro w
    calc (V.ρ w)ᵀ * (B : LocalCorrespondence.Mat n) = (V.ρ w)ᵀ * (B : LocalCorrespondence.Mat n) * (U.ρ w * U.ρ w⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
      _ = (B : LocalCorrespondence.Mat n) * U.ρ w⁻¹ := by rw [← Matrix.mul_assoc, hB w]
  let S' : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {a | ∀ b ∈ S, a ⬝ᵥ ((B : LocalCorrespondence.Mat n) *ᵥ b) = 0}
      add_mem' := fun {a c} ha hc b hb => by
        simp only [Set.mem_ofPred_eq] at ha hc ⊢
        rw [add_dotProduct, ha b hb, hc b hb, add_zero]
      zero_mem' := fun b _ => zero_dotProduct _
      smul_mem' := fun r a ha b hb => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [smul_dotProduct, ha b hb, smul_zero] }
  have hmem : ∀ a, a ∈ S' ↔ ∀ b ∈ S, a ⬝ᵥ ((B : LocalCorrespondence.Mat n) *ᵥ b) = 0 := fun a => Iff.rfl
  have hinv : ∀ (w : x.W), ∀ a ∈ S', (V.ρ w) *ᵥ a ∈ S' := by
    intro w a ha
    rw [hmem] at ha ⊢
    intro b hb
    have e1 : ((V.ρ w) *ᵥ a) ⬝ᵥ ((B : LocalCorrespondence.Mat n) *ᵥ b) = a ⬝ᵥ (((V.ρ w)ᵀ * (B : LocalCorrespondence.Mat n)) *ᵥ b) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    rw [e1, key, ← Matrix.mulVec_mulVec]
    exact ha _ (hS w⁻¹ b hb)
  have hBinj : ∀ b c : Fin n → ℂ, (B : LocalCorrespondence.Mat n) *ᵥ b = (B : LocalCorrespondence.Mat n) *ᵥ c → b = c := by
    intro b c hbc
    have := congrArg (fun y => ((B⁻¹ : GL (Fin n) ℂ) : LocalCorrespondence.Mat n) *ᵥ y) hbc
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using this
  rcases hV.2 S' hinv with h0 | h1
  ·
    right
    by_contra hne
    let T := S.map (Matrix.mulVecLin (B : LocalCorrespondence.Mat n))
    have hT : T < ⊤ := by
      refine lt_top_iff_ne_top.2 fun hT => hne ?_
      refine eq_top_iff.2 fun z _ => ?_
      have hz : (B : LocalCorrespondence.Mat n) *ᵥ z ∈ T := hT ▸ Submodule.mem_top
      obtain ⟨b, hb, hbz⟩ := Submodule.mem_map.1 hz
      rw [hBinj b z hbz] at hb
      exact hb
    obtain ⟨f, hf0, hfT⟩ := Submodule.exists_le_ker_of_lt_top T hT
    let a : Fin n → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have ha : ∀ y, a ⬝ᵥ y = f y := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ f y, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm]
    have haS : a ∈ S' := by
      rw [hmem]
      intro b hb
      rw [ha]
      exact hfT (Submodule.mem_map_of_mem hb)
    rw [h0, Submodule.mem_bot] at haS
    apply hf0
    refine LinearMap.ext fun y => ?_
    rw [← ha, haS, zero_dotProduct, LinearMap.zero_apply]
  ·
    left
    refine eq_bot_iff.2 fun b hb => ?_
    rw [Submodule.mem_bot]
    have hBb : (B : LocalCorrespondence.Mat n) *ᵥ b = 0 := by
      funext i
      have := (hmem (Pi.single i 1)).1 (h1 ▸ Submodule.mem_top) b hb
      rw [single_one_dotProduct] at this
      exact this
    exact hBinj b 0 (by rw [hBb, Matrix.mulVec_zero])

theorem sc_of_dual {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} {n : ℕ}
    {σ τ : LocalCorrespondence.Irr x n} (hn : 0 < n) (hs : σ.SC) (hd : σ.IsDual τ) : τ.SC :=
  (hL.2.2.sc x n τ hn).2 (wd_irr_of_dual (hL.2.2.dual x n σ τ hd) ((hL.2.2.sc x n σ hn).1 hs))

end ArtinGaloisProofs.EllipticSupercuspidalDual
