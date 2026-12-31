import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Limits.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Limits.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.OneFormCoordinates.Main

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.OneFormCoordinates

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem isLogDerivations_zero {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC} (hD : isLogDerivations S D)
    (j : Fin S.g) : D j 0 = 0 := by
  have h := (hD j).2.1 0 S.FF.zero_mem 0 S.FF.zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem isLogDerivations_sum {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC} (hD : isLogDerivations S D)
    (j : Fin S.g) {ι : Type*} (s : Finset ι) (g : ι → CC) (hg : ∀ i ∈ s, g i ∈ S.FF) :
    D j (∑ i ∈ s, g i) = ∑ i ∈ s, D j (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLogDerivations_zero hD j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hD j).2.1 _ (hg a (Finset.mem_insert_self a s)) _
        (S.FF.sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

def partialDerivationOfLog (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) (hD : isLogDerivations S D) (k : Fin S.g) :
    Derivation ℤ S.FF S.FF :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => ⟨(S.y k)⁻¹ * D k a,
        S.FF.mul_mem (S.FF.inv_mem (gaussVariable_mem_FF S k)) (isLogDerivations_mem hD k a.2)⟩
      map_zero' := by
        apply Subtype.ext
        show (S.y k)⁻¹ * D k 0 = 0
        rw [isLogDerivations_zero hD k, mul_zero]
      map_add' := fun a b => by
        apply Subtype.ext
        show (S.y k)⁻¹ * D k (a + b) = (S.y k)⁻¹ * D k a + (S.y k)⁻¹ * D k b
        rw [(hD k).2.1 a a.2 b b.2]
        ring })
    (fun a b => by
      apply Subtype.ext
      show (S.y k)⁻¹ * D k (a * b) = a * ((S.y k)⁻¹ * D k b) + b * ((S.y k)⁻¹ * D k a)
      rw [isLogDerivations_mul hD k a.2 b.2]
      ring)

theorem partialDerivationOfLog_apply (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) (hD : isLogDerivations S D)
    (k : Fin S.g) (a : S.FF) : ((partialDerivationOfLog S D hD k a : S.FF) : CC) = (S.y k)⁻¹ * D k a := rfl

def weightedLimitMatrix (S : gaussFieldSetting p CC) {h : ℕ} (w : Fin S.g → Fin h → CC)
    (la : Fin h → Fin S.g → CC) (a k : Fin S.g) : CC :=
  ∑ i, w a i * la i k

theorem gaussField_variable_ne_zero (S : gaussFieldSetting p CC) (j : Fin S.g) : S.y j ≠ 0 := by
  intro h0
  have := norm_gaussVariable S j
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem logDerivLimitClosedForm_of (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) (hD : isLogDerivations S D) {h : ℕ}
    (w : Fin S.g → Fin h → CC) (la : Fin h → Fin S.g → CC) (hw : ∀ a i, w a i ∈ S.C')
    (hmem : ∀ i j, la i j ∈ S.FF) (h1 : ∀ i j l, D l (la i j) = D j (la i l))
    (h2 : ∀ j, ∑ i, gaussLinearCombination S w i * la i j = 0)
    (hwe : ∀ i i' k l, la i k * la i' l = la i l * la i' k) (d : ℕ) (hg : S.g = d + 1) :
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
  have hWW : ∀ a b k l, weightedLimitMatrix S w la a k * weightedLimitMatrix S w la b l =
      weightedLimitMatrix S w la a l * weightedLimitMatrix S w la b k := by
    intro a b k l
    simp only [weightedLimitMatrix, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    linear_combination (w a i * w b i') * hwe i i' k l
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

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
