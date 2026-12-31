import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IsometricExtension.IsometricSubrings

namespace AbsoluteGrothendieck.WittFrames.IsometricExtension
noncomputable section

variable {E₁ K : Type} [NormedField E₁] [NormedField K]

theorem point [IsUltrametricDist E₁] [IsUltrametricDist K] (D : Subfield E₁) (ψ : D →+* K)
    (hψ : ∀ d : D, ‖ψ d‖ = ‖(d : E₁)‖) (hsph : IsSphericallyCompleteSeq K) (hfull : Full K)
    (hres : ∀ y : E₁, ‖y‖ ≤ 1 → ∃ x : E₁, x ∈ D ∧ ‖y - x‖ < 1) (z : E₁) (hz : z ∉ D) :
    ∃ y' : K, ∀ d : D, ‖z - d‖ = ‖y' - ψ d‖ := by
  by_cases hatt : ∃ x0 : D, ∀ d : D, ‖z - x0‖ ≤ ‖z - d‖
  · obtain ⟨x0, hx0⟩ := hatt
    have hδ : 0 < ‖z - (x0 : E₁)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ x0.2))
    have hw : ∀ w : D, ‖(w : E₁)‖ ≠ ‖z - (x0 : E₁)‖ := by
      intro w hwδ
      have hw0 : (w : E₁) ≠ 0 := by
        intro h; rw [h, norm_zero] at hwδ; linarith
      obtain ⟨u, hu, hlt⟩ := hres ((z - x0) / w) (by rw [norm_div, hwδ, div_self hδ.ne'])
      have h1 := hx0 (x0 + w * ⟨u, hu⟩)
      have e : z - ((x0 + w * ⟨u, hu⟩ : D) : E₁) = (w : E₁) * ((z - x0) / w - u) := by
        push_cast; field_simp; ring
      rw [e, norm_mul, hwδ] at h1
      linarith [mul_lt_of_lt_one_right hδ hlt]
    obtain ⟨c, hc⟩ := hfull _ hδ
    refine ⟨ψ x0 + c, fun d => ?_⟩
    have e1 : z - (d : E₁) = (z - x0) - ((d - x0 : D) : E₁) := by push_cast; ring
    have e2 : ψ x0 + c - ψ d = c - ψ (d - x0) := by rw [map_sub]; ring
    have hw' := hw (d - x0)
    rw [e1, e2, n_sub_max (a := z - (x0 : E₁)) (b := ((d - x0 : D) : E₁)) hw'.symm,
      n_sub_max (a := c) (b := ψ (d - x0)) (by rw [hc, hψ]; exact hw'.symm), hc, hψ]
  · push Not at hatt
    obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf (Set.range_nonempty fun d : D => ‖z - d‖)
      ⟨0, by rintro _ ⟨d, rfl⟩; exact norm_nonneg _⟩
    have hmem' : ∀ n : ℕ, ∃ d : D, ‖z - d‖ = u n := hmem
    choose x hx using hmem'
    have hgt : ∀ d : D, ∃ n : ℕ, u n < ‖z - d‖ := by
      intro d
      obtain ⟨d', hd'⟩ := hatt d
      have h2 : sInf (Set.range fun d : D => ‖z - d‖) < ‖z - d‖ :=
        lt_of_le_of_lt (csInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact norm_nonneg _⟩ ⟨d', rfl⟩) hd'
      exact (hlim.eventually (gt_mem_nhds h2)).exists
    obtain ⟨y', hy'⟩ := hsph (fun n => ψ (x n)) u hanti (fun n => by
      show ‖ψ (x (n + 1)) - ψ (x n)‖ ≤ u n
      rw [← map_sub, hψ]; push_cast
      refine (n_sub_le _ _ z).trans ?_
      rw [hx, hx]; exact max_le le_rfl (hanti (Nat.le_succ n)))
    refine ⟨y', fun d => ?_⟩
    obtain ⟨n, hn⟩ := hgt d
    have h1 : ‖(x n : E₁) - d‖ = ‖z - d‖ := by
      have e : (x n : E₁) - d = (z - d) - (z - x n) := by ring
      rw [e, n_sub_of_lt (by rw [hx]; exact hn)]
    have h2 : y' - ψ d = (ψ (x n) - ψ d) - (ψ (x n) - y') := by ring
    have hside : ‖ψ (x n) - y'‖ < ‖ψ (x n) - ψ d‖ := by
      rw [norm_sub_rev, ← map_sub, hψ]; push_cast; rw [h1]; exact lt_of_le_of_lt (hy' n) hn
    rw [h2, n_sub_of_lt hside, ← map_sub, hψ]; push_cast; exact h1.symm

end
end AbsoluteGrothendieck.WittFrames.IsometricExtension
