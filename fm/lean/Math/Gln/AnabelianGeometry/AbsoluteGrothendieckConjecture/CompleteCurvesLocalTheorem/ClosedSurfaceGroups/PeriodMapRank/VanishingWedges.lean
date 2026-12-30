import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypotheses

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.OneFormCoordinates AbsoluteGrothendieck.GaussFields.LogDerivativeLimits
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem closedFormVanishingWedge_of_wedges_eq_zero (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) (hD : isLogDerivations S D) {h : ℕ}
    (w : Fin S.g → Fin h → CC) (la : Fin h → Fin S.g → CC) (hw : ∀ a i, w a i ∈ S.C')
    (hmem : ∀ i j, la i j ∈ S.FF) (h1 : ∀ i j l, D l (la i j) = D j (la i l))
    (h2 : ∀ j, ∑ i, gaussLinearCombination S w i * la i j = 0)
    (hWW : ∀ a b k l, weightedLimitMatrix S w la a k * weightedLimitMatrix S w la b l = weightedLimitMatrix S w la a l * weightedLimitMatrix S w la b k)
    (d : ℕ) (hg : S.g = d + 1) :
    closedFormVanishingWedge S D w la d hg := by
  have hW : ∀ a k, weightedLimitMatrix S w la a k ∈ S.FF := fun a k =>
    S.FF.sum_mem fun i _ => S.FF.mul_mem (constants_mem_FF S _ (hw a i)) (hmem i k)
  have hy : ∀ j, S.y j ∈ S.FF := gaussVariable_mem_FF S
  have hy0 := gaussField_variable_ne_zero S
  have hcs : ∀ a b : Fin (d + 1), Fin.cast hg.symm a = Fin.cast hg.symm b → a = b :=
    fun a b h => Fin.cast_injective hg.symm h
  have hDW : ∀ a k l, D l (weightedLimitMatrix S w la a k) = ∑ i, w a i * D l (la i k) := by
    intro a k l
    rw [weightedLimitMatrix, isLogDerivations_sum hD l _ _ fun i _ => S.FF.mul_mem (constants_mem_FF S _ (hw a i)) (hmem i k)]
    exact Finset.sum_congr rfl fun i _ => D_C'mul hD l (hw a i) (hmem i k)
  let D' : Fin (d + 1) → Derivation ℤ S.FF S.FF := fun k => partialDerivationOfLog S D hD (Fin.cast hg.symm k)
  let θ : Fin (d + 1) → S.FF := fun j => ⟨S.y (Fin.cast hg.symm j), hy _⟩
  let E : Fin (d + 1) → Fin (d + 1) → S.FF := fun a k =>
    ⟨weightedLimitMatrix S w la (Fin.cast hg.symm a) (Fin.cast hg.symm k) / S.y (Fin.cast hg.symm k),
      S.FF.div_mem (hW _ _) (hy _)⟩
  have hδ : ∀ j k, D' k (θ j) = if j = k then 1 else 0 := by
    intro j k
    apply Subtype.ext
    show (S.y (Fin.cast hg.symm k))⁻¹ * D (Fin.cast hg.symm k) (S.y (Fin.cast hg.symm j)) = _
    rw [(hD _).2.2.2.2.1]
    by_cases hjk : j = k
    · subst hjk
      simp [hy0]
    · have hne : Fin.cast hg.symm k ≠ Fin.cast hg.symm j := fun e => hjk (hcs _ _ e).symm
      simp [hjk, hne]
  have hcl : ∀ a k l, D' l (E a k) = D' k (E a l) := by
    intro a k l
    by_cases hkl : k = l
    · subst hkl; rfl
    apply Subtype.ext
    show (S.y (Fin.cast hg.symm l))⁻¹ * D (Fin.cast hg.symm l)
        (weightedLimitMatrix S w la (Fin.cast hg.symm a) (Fin.cast hg.symm k) / S.y (Fin.cast hg.symm k)) =
      (S.y (Fin.cast hg.symm k))⁻¹ * D (Fin.cast hg.symm k)
        (weightedLimitMatrix S w la (Fin.cast hg.symm a) (Fin.cast hg.symm l) / S.y (Fin.cast hg.symm l))
    have hne : Fin.cast hg.symm l ≠ Fin.cast hg.symm k := fun e => hkl (hcs _ _ e).symm
    rw [isLogDerivations_div hD _ (hW _ _) (hy _) (hy0 _), isLogDerivations_div hD _ (hW _ _) (hy _) (hy0 _),
      (hD _).2.2.2.2.1, (hD _).2.2.2.2.1, if_neg hne, if_neg (Ne.symm hne), hDW, hDW]
    have hs : ∑ i, w (Fin.cast hg.symm a) i * D (Fin.cast hg.symm l) (la i (Fin.cast hg.symm k)) =
        ∑ i, w (Fin.cast hg.symm a) i * D (Fin.cast hg.symm k) (la i (Fin.cast hg.symm l)) :=
      Finset.sum_congr rfl fun i _ => by rw [h1]
    rw [hs]
    ring
  have hwe' : ∀ a b k l, E a k * E b l = E a l * E b k := by
    intro a b k l
    apply Subtype.ext
    show weightedLimitMatrix S w la (Fin.cast hg.symm a) (Fin.cast hg.symm k) / S.y (Fin.cast hg.symm k) *
        (weightedLimitMatrix S w la (Fin.cast hg.symm b) (Fin.cast hg.symm l) / S.y (Fin.cast hg.symm l)) =
      weightedLimitMatrix S w la (Fin.cast hg.symm a) (Fin.cast hg.symm l) / S.y (Fin.cast hg.symm l) *
        (weightedLimitMatrix S w la (Fin.cast hg.symm b) (Fin.cast hg.symm k) / S.y (Fin.cast hg.symm k))
    rw [div_mul_div_comm, div_mul_div_comm, hWW, mul_comm (S.y (Fin.cast hg.symm k))]
  have hsum : ∀ k, ∑ a, θ a * E a k = 0 := by
    intro k
    apply Subtype.ext
    have hc : ((∑ a, θ a * E a k : S.FF) : CC) =
        ∑ a, S.y (Fin.cast hg.symm a) * (weightedLimitMatrix S w la (Fin.cast hg.symm a) (Fin.cast hg.symm k) /
          S.y (Fin.cast hg.symm k)) := by
      rw [← S.FF.coe_subtype, map_sum]
      rfl
    rw [hc, Fintype.sum_equiv (finCongr hg.symm)
      (fun a => S.y (Fin.cast hg.symm a) *
        (weightedLimitMatrix S w la (Fin.cast hg.symm a) (Fin.cast hg.symm k) / S.y (Fin.cast hg.symm k)))
      (fun a => S.y a * (weightedLimitMatrix S w la a (Fin.cast hg.symm k) / S.y (Fin.cast hg.symm k)))
      (fun a => rfl)]
    have h3 : ∑ a, S.y a * (weightedLimitMatrix S w la a (Fin.cast hg.symm k) / S.y (Fin.cast hg.symm k)) =
        (∑ i, gaussLinearCombination S w i * la i (Fin.cast hg.symm k)) / S.y (Fin.cast hg.symm k) := by
      simp only [weightedLimitMatrix, gaussLinearCombination, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [h3, h2, zero_div]
    rfl
  have hor : (∀ a k, E a k = 0) ∨ closedFormMatrixHypotheses D' θ E := by
    by_cases h0 : ∀ a k, E a k = 0
    · exact Or.inl h0
    · push Not at h0
      exact Or.inr ⟨hcl, hsum, hwe', h0⟩
  refine ⟨D', θ, E, fun k a => rfl, fun j => rfl, fun a k => rfl, hδ, hcl, hsum, hwe', hor, ?_⟩
  intro hne
  exact closedFormRankOneTheorem_thm S.FF d D' θ E hδ ⟨hcl, hsum, hwe', hne⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
