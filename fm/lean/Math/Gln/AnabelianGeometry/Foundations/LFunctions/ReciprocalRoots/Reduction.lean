import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.Statement

noncomputable section

namespace PadicSections
namespace G
namespace WittIntegralReciprocalRoots

open KummerReductionSourceData HE

theorem coreM_of_wittVectorsIntegral_of_roots (hW : WittVectorsIntegral) (hR : RootsLeaf) (hE : ReciprocalRootsStatement) : CoreM := by
  classical
  intro p _ K _ X hX hF hN om hA hY Md h1 h3 W0 Mv hWR h2 h4 h5 hK
  obtain ⟨r, b₀, hY⟩ := hY
  let Ex : ∀ n : ℕ, Finset (Fin 3 → ZMod (qq X ^ n - 1)) := fun n =>
    if h : 1 ≤ n then (hY n h).choose else ∅
  have hEx : ∀ n, (Ex n).card ≤ b₀ := by
    intro n
    by_cases h : 1 ≤ n
    · simp only [Ex, dif_pos h]; exact (hY n h).choose_spec.1
    · simp [Ex, dif_neg h]
  obtain ⟨n, hn, a, ha, κ, s, b, μ, ρ, γ, hQ, hρ1, hργ, hb1, hbγ, hμ, hε, hVs, hUs⟩ :=
    hE p K X hX hF hN om hA Md h1 h3 W0 Mv hWR h2 h4 h5 hK r b₀ Ex hEx
  have ha' : a ∉ (hY n hn).choose := by simpa [Ex, dif_pos hn] using ha
  obtain ⟨LV, LU, hdV, hBV, hdU, hBU, hlink⟩ := (hY n hn).choose_spec.2 a ha'
  obtain ⟨aV, haV1, haVp, -, haVr⟩ := hR p 2 LV _ hdV hBV.2.1
    (fun i => hW p X.k om _ _ (hBV.1 i)) hBV.2.2
  obtain ⟨aU, haU1, haUp, haUr, -⟩ := hR p r LU _ hdU hBU.2.1
    (fun i => hW p X.k om _ _ (hBU.1 i)) hBU.2.2
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hQ.le
  refine NewtonIdentityNorm.endN_holds (PadicAlgCl p) r s (max (max r s) 2) aU aV μ b γ ρ
    ‖(p : PadicAlgCl p) ^ κ‖ (by omega) (by omega) (by omega) hρ1.le hργ haU1 haV1 hb1 hbγ ?_ hμ ?_ ?_ hε
  · intro j hj
    have hne : aV j ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hj; rw [← hj] at hQ; exact absurd hQ (not_lt.mpr (norm_nonneg _))
    have hL := hlink (aV j) (by rw [hj]; exact hQ) (by rw [hj]; exact hρ1) (haVr j hne)
    obtain ⟨i, hi⟩ := haUr (aV j) hne hL
    exact ⟨i, by rw [hi, hj]⟩
  · intro m hm1 hm2
    rw [haVp m hm1]; exact hVs m hm1 hm2
  · intro m hm1 hm2
    rw [haUp m hm1]; exact hUs m hm1 hm2

end WittIntegralReciprocalRoots
end G
end PadicSections
