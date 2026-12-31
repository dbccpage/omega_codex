import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.RepresentationAction

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]

def identityFramePoint (r : ℕ) : Fin (r * r) → ℕ := fun i =>
  if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then 1 else 0

section Rho

variable {H : Subgroup (padicInertiaSubgroup p)} {r : ℕ} (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])))

theorem repBlockMatrix_cont (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hρ : ∀ v, Continuous fun σ : H => ρ σ v) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → ∀ i j,
      (p : ℤ_[p]) ^ k ∣ repBlockMatrix ρ σ i j - (1 : Matrix (Fin (r * r)) (Fin (r * r)) ℤ_[p]) i j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [(repCongrSubgroup_open ρ hH hρ k).mem_nhds (repCongrSubgroup ρ k).one_mem] with σ hσ hσH i j
  obtain ⟨h, hv⟩ := (mem_rlS ρ).mp hσ
  rw [repBlockMatrix_of ρ hσH, ← blockMatrixFirstCoord_one, rho_dvd]
  simp only [blockMatrixFirstCoord]
  split_ifs with ht
  · have e := hv (Pi.single (finProdFinEquiv.symm i).1 1) (finProdFinEquiv.symm j).1
    simp only [Pi.sub_apply] at e
    have e2 : (1 : Matrix (Fin r) (Fin r) ℤ_[p]) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
        = (Pi.single (finProdFinEquiv.symm i).1 (1 : ℤ_[p]) : Fin r → ℤ_[p])
            (finProdFinEquiv.symm j).1 := by
      rw [Matrix.one_apply, Pi.single_apply]
      by_cases hs : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · rw [if_pos hs, if_pos hs.symm]
      · rw [if_neg hs, if_neg (Ne.symm hs)]
    rw [e2]
    exact e
  · rw [sub_zero, norm_zero]; positivity

theorem rho_actB {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) (ν : ℕ) (j : Fin (r * r)) :
    matrixActZMod p ν (repBlockMatrix ρ σ) (fun i => ((identityFramePoint r i : ℕ) : ZMod (p ^ ν))) j =
      PadicInt.toZModPow ν (repMatrixRows ρ ⟨σ, hσ⟩ (finProdFinEquiv.symm j).2
        (finProdFinEquiv.symm j).1) := by
  unfold matrixActZMod
  rw [repBlockMatrix_of ρ hσ, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [identityFramePoint, blockMatrixFirstCoord, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm j).2]
  · rw [Finset.sum_eq_single (finProdFinEquiv.symm j).2]
    · simp
    · intro t _ ht
      rw [if_neg ht, map_zero, mul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · intro s _ hs
    refine Finset.sum_eq_zero (fun t _ => ?_)
    by_cases hst : s = t
    · subst hst
      rw [if_neg hs, map_zero, mul_zero]
    · rw [if_neg hst, Nat.cast_zero, zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem rho_stab {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) (ν : ℕ) :
    matrixActZMod p ν (repBlockMatrix ρ σ) (fun i => ((identityFramePoint r i : ℕ) : ZMod (p ^ ν))) =
      (fun i => ((identityFramePoint r i : ℕ) : ZMod (p ^ ν))) ↔ repCongrOne p ρ ν σ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hent : ∀ t s : Fin r, (repMatrixRows ρ ⟨σ, hσ⟩ t s -
      (Pi.single t (1 : ℤ_[p]) : Fin r → ℤ_[p]) s) = (((ρ ⟨σ, hσ⟩) (Pi.single t 1) - Pi.single t 1 : Fin r → ℤ_[p]) s) :=
    fun t s => rfl
  have hcast : ∀ t s : Fin r, PadicInt.toZModPow ν ((Pi.single t (1 : ℤ_[p]) : Fin r → ℤ_[p]) s) =
      ((if s = t then 1 else 0 : ℕ) : ZMod (p ^ ν)) := by
    intro t s
    rw [Pi.single_apply]
    split_ifs <;> simp
  constructor
  · intro heq
    have hb : ∀ t s : Fin r, ‖(((ρ ⟨σ, hσ⟩) (Pi.single t 1) - Pi.single t 1 : Fin r → ℤ_[p]) s)‖ ≤
        (p : ℝ) ^ (-(ν : ℤ)) := by
      intro t s
      rw [← hent, ← rho_zmod, map_sub, hcast]
      have := congrFun heq (finProdFinEquiv (s, t))
      rw [rho_actB ρ hσ ν, Equiv.symm_apply_apply] at this
      simp only [identityFramePoint, Equiv.symm_apply_apply] at this
      rw [this, sub_self]
    refine ⟨hσ, fun v i => ?_⟩
    have e : (ρ ⟨σ, hσ⟩) v - v =
        ((ρ ⟨σ, hσ⟩).toLinearMap - LinearMap.id : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) v := rfl
    rw [e, linearMap_apply_eq_sum_mul_single]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos hp0 _).le fun t _ => ?_
    rw [norm_mul]
    calc ‖v t‖ * ‖((ρ ⟨σ, hσ⟩).toLinearMap - LinearMap.id :
          (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (Pi.single t 1) i‖
        ≤ 1 * (p : ℝ) ^ (-(ν : ℤ)) :=
          mul_le_mul (PadicInt.norm_le_one _) (hb t i) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rintro ⟨h, hv⟩
    funext j
    rw [rho_actB ρ hσ ν]
    have e := hv (Pi.single (finProdFinEquiv.symm j).2 1) (finProdFinEquiv.symm j).1
    rw [← rho_zmod] at e
    have e' : PadicInt.toZModPow ν (repMatrixRows ρ ⟨σ, hσ⟩ (finProdFinEquiv.symm j).2
        (finProdFinEquiv.symm j).1 - (Pi.single (finProdFinEquiv.symm j).2 (1 : ℤ_[p]) :
          Fin r → ℤ_[p]) (finProdFinEquiv.symm j).1) = 0 := e
    rw [map_sub, sub_eq_zero, hcast] at e'
    rw [e']
    simp only [identityFramePoint]

end Rho

theorem indicatorSumIdentity_of_integralMatrix (hA : integralMatrixIndicatorIdentity p) : indicatorSumIdentity p := by
  intro H hH r ρ hρ
  obtain ⟨H', c, C, hH'o, hH'H, hmain⟩ := hA (r * r) H hH (repBlockMatrix ρ) (repBlockMatrix_mul ρ)
    (repBlockMatrix_one ρ) (repBlockMatrix_cont ρ hH hρ) (identityFramePoint r)
  refine ⟨H', c, C, hH'o, hH'H, fun ν => ?_⟩
  obtain ⟨lam, x, h1, h2, h3, h4, h5⟩ := hmain ν
  refine ⟨lam, x, h1, h2, h3, fun k σ hσ hcl hrl =>
    h4 k σ hσ hcl ((rho_stab ρ (hH'H hσ) ν).mpr hrl), fun τ hτ hcl => ?_⟩
  rw [h5 τ hτ hcl]
  by_cases hr : repCongrOne p ρ ν τ
  · rw [if_pos ((rho_stab ρ (hH'H hτ) ν).mpr hr), if_pos hr]
  · rw [if_neg (fun h => hr ((rho_stab ρ (hH'H hτ) ν).mp h)), if_neg hr]

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
