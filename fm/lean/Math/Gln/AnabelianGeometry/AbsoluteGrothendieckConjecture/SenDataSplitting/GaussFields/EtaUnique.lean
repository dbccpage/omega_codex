import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.KummerData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Main

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem FinAlg_union {T1 T2 : Finset G.CC} [DecidableEq G.CC] (h1 : finsetAlgebraicOver G.FF T1)
    (h2 : finsetAlgebraicOver G.FF T2) : finsetAlgebraicOver G.FF (T1 ∪ T2) := fun s hs => by
  rcases Finset.mem_union.1 hs with hs | hs
  · exact h1 s hs
  · exact h2 s hs

theorem gaussField_theta_mem_FF₂ (k : Fin g) : G.θ k ∈ G.FF := by
  change _ ∈ (G.FF : Set G.CC); rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))

theorem isEtaFormOf_unique (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : GaussFieldAbelConverse.IntegralGeneratorDifferentBound) {h : ℕ} (P : G.De → Fin h → ℤ_[p])
    (ζ ζ' : Fin h → Fin g → G.CC) (h1 : G.IsEtaFormOf P ζ) (h2 : G.IsEtaFormOf P ζ') : ζ = ζ' := by
  classical
  obtain ⟨u, T1, hT1, hu⟩ := h1
  obtain ⟨u', T2, hT2, hu'⟩ := h2
  obtain ⟨L, x, F, hL, hfix⟩ := exists_genOver_fixes_iff_fixes_finset G hE hD (T1 ∪ T2) (FinAlg_union G hT1 hT2)
  have hFL := FF_le_of_genOver G hL
  have hσT : ∀ σ : isometricAutFixing L, (∀ s ∈ T1, σ.1 s = s) ∧ ∀ s ∈ T2, σ.1 s = s := fun σ => by
    have := (hfix (isometricAutFixingInclusion G hFL σ)).1 (fun a ha => σ.2.2 a ha)
    exact ⟨fun s hs => this s (Finset.mem_union_left _ hs),
      fun s hs => this s (Finset.mem_union_right _ hs)⟩
  obtain ⟨c, hc⟩ := hyodoKummerIndependenceUniform_thm p F.natDegree ‖(G.ext hL).de‖
  have hB := hc G.CC (G.ext hL) rfl rfl _ _ _ (isKummerData_ext_of_genOver G hL)
  funext i k
  suffices hβ : ∀ j, (ζ i j - ζ' i j) * G.θ j = 0 by
    have := hβ k
    rw [mul_eq_zero, sub_eq_zero] at this
    exact this.resolve_right (gaussField_theta_ne_zero₃ G k)
  intro j
  refine eq_zero_of_forall_norm_le_rpow_sub G c fun kk => ?_
  refine hB (fun j => (ζ i j - ζ' i j) * G.θ j) (u' i - u i) kk (fun j => ?_) (fun σ => ?_) j
  · refine mem_of_fixed_by_isometricAutFixing G hL _ fun σ => ?_
    have e1 : σ.1 (ζ i j) = ζ i j := (hu (isometricAutFixingInclusion G hFL σ) (hσT σ).1).1 i j
    have e2 : σ.1 (ζ' i j) = ζ' i j := (hu' (isometricAutFixingInclusion G hFL σ) (hσT σ).2).1 i j
    have e3 : σ.1 (G.θ j) = G.θ j := σ.2.2 _ (hFL (gaussField_theta_mem_FF₂ G j))
    rw [map_mul, map_sub, e1, e2, e3]
  · have e1 := (hu (isometricAutFixingInclusion G hFL σ) (hσT σ).1).2 i
    have e2 := (hu' (isometricAutFixingInclusion G hFL σ) (hσT σ).2).2 i
    have e : ∑ j, (ζ i j - ζ' i j) * G.θ j * (G.ext hL).zp (G.κ j (isometricAutFixingInclusion G hFL σ)) -
        (σ.1 (u' i - u i) - (u' i - u i)) = 0 := by
      change ∑ j, (ζ i j - ζ' i j) * G.θ j * G.zp (G.κ j (isometricAutFixingInclusion G hFL σ)) -
        ((isometricAutFixingInclusion G hFL σ).1 (u' i - u i) - (u' i - u i)) = 0
      rw [map_sub]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination e2 - e1
    change ‖∑ j, (ζ i j - ζ' i j) * G.θ j * (G.ext hL).zp (G.κ j (isometricAutFixingInclusion G hFL σ)) -
        (σ.1 (u' i - u i) - (u' i - u i))‖ ≤ _
    rw [e, norm_zero]; positivity

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
