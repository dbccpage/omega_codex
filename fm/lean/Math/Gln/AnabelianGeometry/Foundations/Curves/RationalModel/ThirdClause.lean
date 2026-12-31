import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Uniformizers

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.SpanGeneration PadicSections.G.SecondOrderCongruence

theorem noFunctionOfDegreeOne_holds : NoFunctionOfDegreeOne := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, hg, hg1, -⟩ := hmd
  intro V W hP
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := hP
  have hWV : ¬ W = V := fun h => hne h.symm
  obtain ⟨tW, htW⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 W
  have hvW : W.1.valuation f = W.1.valuation tW ^ (-1 : ℤ) := by
    rw [hf W tW htW, Cv.pnt, Cv.pnt, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hWV]
    norm_num
  have hmem : ∀ i : ℕ, f ^ i ∈ B.LSp ((i : ℤ) • Finsupp.single W (1 : ℤ)) := by
    intro i
    rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
    intro U t ht
    rw [map_pow, hf U t ht, ← zpow_natCast, ← zpow_mul]
    apply (PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht).2
    simp only [Cv.pnt, Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h1 : V = U <;> by_cases h2 : W = U
    · exact absurd (h1.trans h2.symm) hne
    · rw [Finsupp.single_apply, Finsupp.single_apply, if_pos h1, if_neg h2]; omega
    · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg h1, if_pos h2]; omega
    · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg h1, if_neg h2]; omega
  have hnot : ∀ k : ℕ, f ^ (k + 1) ∉ B.LSp ((k : ℤ) • Finsupp.single W (1 : ℤ)) := by
    intro k hc
    have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp hc) W tW htW
    rw [map_pow, hvW, ← zpow_natCast, ← zpow_mul, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ htW] at this
    push_cast at this
    omega
  have hchain : ∀ k : ℕ, k + 1 ≤ Module.finrank Ω (B.LSp ((k : ℤ) • Finsupp.single W (1 : ℤ))) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_smul, (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.1]
    | succ k ih =>
      have hs : (((k + 1 : ℕ)) : ℤ) • Finsupp.single W (1 : ℤ) =
          (k : ℤ) • Finsupp.single W (1 : ℤ) + Finsupp.single W 1 := by
        push_cast; rw [add_smul, one_smul]
      have hle : B.LSp ((k : ℤ) • Finsupp.single W (1 : ℤ)) ≤
          B.LSp ((((k + 1 : ℕ)) : ℤ) • Finsupp.single W (1 : ℤ)) := by
        rw [hs]; exact mono (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one))
      have hlt : B.LSp ((k : ℤ) • Finsupp.single W (1 : ℤ)) <
          B.LSp ((((k + 1 : ℕ)) : ℤ) • Finsupp.single W (1 : ℤ)) :=
        lt_of_le_of_ne hle (fun h => hnot k (h ▸ hmem (k + 1)))
      have := (hg.1 ((((k + 1 : ℕ)) : ℤ) • Finsupp.single W (1 : ℤ))).1
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have e := PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := (((2 * C.g : ℕ)) : ℤ) • Finsupp.single W (1 : ℤ))
    (by rw [deg_zsmul_single_one hF]; push_cast; linarith)
  rw [deg_zsmul_single_one hF] at e
  have h2 := hchain (2 * C.g)
  have e' : (Module.finrank Ω (B.LSp ((((2 * C.g : ℕ)) : ℤ) • Finsupp.single W (1 : ℤ))) : ℤ) =
      2 * (C.g : ℤ) + 1 - C.g := by rw [e]; push_cast; ring
  omega

end PadicSections.G.ThetaVarieties
