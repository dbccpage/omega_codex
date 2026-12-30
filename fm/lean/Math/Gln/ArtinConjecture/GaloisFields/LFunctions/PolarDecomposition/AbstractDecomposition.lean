import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.Cases
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound

variable {Fm : Type} {DD : Fm → Fm → ℂ → ℂ} {Ω St Zr : Set ℂ} {Fs : Set Fm} {β ρ : ℝ} {l m : List (Fm × ℂ)}

theorem core (H : Hyp DD Ω St Zr Fs β ρ l m) : Concl DD Ω l m β ρ := by
  have hβ := H.β1
  have hρ := H.ρ0
  have hK : 0 ≤ 4 * β ^ 4 * ρ := by positivity
  have hE : ∀ a ∈ l, ∀ b ∈ m, AnalyticOnNhd ℂ (fun w => DD a.1 b.1 (w + a.2 + b.2)) Ω :=
    fun a ha b hb => H.hol a ha b hb _ (H.fl a ha) _ (H.fm b hb)
  have hV : ∀ a ∈ l, ∀ a' ∈ l, ∀ b ∈ m, ∀ b' ∈ m, ‖DD a'.1 b'.1 (-(a.2 + b.2) + a'.2 + b'.2)‖ ≤ β := by
    intro a ha a' ha' b hb b' hb'
    rw [show -(a.2 + b.2) + a'.2 + b'.2 = (a'.2 - a.2) + (b'.2 - b.2) by ring]
    exact H.L0 _ (H.fl a' ha') _ (H.fm b' hb') _ (H.st a ha a' ha' b hb b' hb')
  have h0 : ∀ a ∈ l, ∀ b ∈ m, ‖DD a.1 a.1 0‖ ≤ β := by
    intro a ha b hb
    have := H.st a ha a ha b hb b hb
    simp only [sub_self, add_zero] at this
    exact H.L0 _ (H.fl a ha) _ (H.fl a ha) _ this
  have dne : ∀ p q : Fm, p ≠ q → ∀ z, DLx DD p q z = DD p q z := fun p q h z => by simp [DLx, h]
  have an2 : ∀ f g : ℂ → ℂ, AnalyticOnNhd ℂ f Ω → AnalyticOnNhd ℂ g Ω → AnalyticOnNhd ℂ (fun w => f w * g w) Ω :=
    fun f g hf hg => hf.mul hg
  rcases H.shm with ⟨b, rfl, hbρ⟩ | ⟨b, b', rfl, hbb, hz, hre⟩
  ·
    have hb : b ∈ [b] := by simp
    rcases H.auxiliaryItem₄ with ⟨a, rfl⟩ | ⟨a, a', rfl, haa⟩
    · have ha : a ∈ [a] := by simp
      by_cases e : a.1 = b.1
      · refine polarDecomposition_of_one_factor H ha hb e (R := fun _ => 1) analyticOnNhd_const (fun w => by simp [PP]) ?_
        rw [e]; simpa using bd1 (x := 1) hβ hρ hbρ (by simpa using hβ)
      · exact polarDecomposition_of_analyticOnNhd (hE a ha b hb) (fun w => by simp [PP, dne _ _ e]) hK
    · have ha : a ∈ [a, a'] := by simp
      have ha' : a' ∈ [a, a'] := by simp
      by_cases e1 : a.1 = b.1
      · have e2 : a'.1 ≠ b.1 := fun h => haa (e1.trans h.symm)
        refine polarDecomposition_of_one_factor H ha hb e1 (hE a' ha' b hb) (fun w => by simp [PP, dne _ _ e2]) ?_
        rw [e1]; exact bd1 hβ hρ hbρ (hV a ha a' ha' b hb b hb)
      · by_cases e2 : a'.1 = b.1
        · refine polarDecomposition_of_one_factor H ha' hb e2 (hE a ha b hb) (fun w => by simp [PP, dne _ _ e1]; ring) ?_
          rw [e2]; exact bd1 hβ hρ hbρ (hV a' ha' a ha b hb b hb)
        · exact polarDecomposition_of_analyticOnNhd (an2 _ _ (hE a ha b hb) (hE a' ha' b hb)) (fun w => by simp [PP, dne _ _ e1, dne _ _ e2]) hK
  ·
    have hb : b ∈ [b, b'] := by simp
    have hb' : b' ∈ [b, b'] := by simp
    have smA : ∀ a ∈ l, a.1 = b.1 → ‖DD a.1 b'.1 (-(a.2 + b.2) + a.2 + b'.2)‖ ≤ 2 * β * ρ := by
      intro a ha e
      rw [show -(a.2 + b.2) + a.2 + b'.2 = b'.2 - b.2 by ring, e]
      refine small_bd H (H.fm b hb) (H.fm b' hb') ?_ ?_ hre
      · have := H.st a ha a ha b hb b' hb'
        simpa using this
      · rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by rw [neg_sub]; exact h, by rw [neg_sub]; exact H.zr b' hb' b hb⟩
    have smB : ∀ a ∈ l, a.1 = b'.1 → ‖DD a.1 b.1 (-(a.2 + b'.2) + a.2 + b.2)‖ ≤ 2 * β * ρ := by
      intro a ha e
      rw [show -(a.2 + b'.2) + a.2 + b.2 = b.2 - b'.2 by ring, e]
      refine small_bd H (H.fm b' hb') (H.fm b hb) ?_ ?_ ?_
      · have := H.st a ha a ha b' hb' b hb
        simpa using this
      · rcases hz with h | h
        · exact Or.inr ⟨by rw [neg_sub]; exact h, by rw [neg_sub]; exact H.zr b hb b' hb'⟩
        · exact Or.inl h
      · rw [show b.2 - b'.2 = -(b'.2 - b.2) by ring, Complex.neg_re, abs_neg]; exact hre
    rcases H.auxiliaryItem₄ with ⟨a, rfl⟩ | ⟨a, a', rfl, haa⟩
    · have ha : a ∈ [a] := by simp
      by_cases e1 : a.1 = b.1
      · have e2 : a.1 ≠ b'.1 := fun h => hbb (e1.symm.trans h)
        refine polarDecomposition_of_one_factor H ha hb e1 (hE a ha b' hb') (fun w => by simp [PP, dne _ _ e2]) ?_
        exact bd2 hβ hρ (h0 a ha b hb) (smA a ha e1)
      · by_cases e2 : a.1 = b'.1
        · refine polarDecomposition_of_one_factor H ha hb' e2 (hE a ha b hb) (fun w => by simp [PP, dne _ _ e1]; ring) ?_
          exact bd2 hβ hρ (h0 a ha b hb) (smB a ha e2)
        · exact polarDecomposition_of_analyticOnNhd (an2 _ _ (hE a ha b hb) (hE a ha b' hb')) (fun w => by simp [PP, dne _ _ e1, dne _ _ e2]) hK
    · have ha : a ∈ [a, a'] := by simp
      have ha' : a' ∈ [a, a'] := by simp
      have hP : ∀ w, PP DD [a, a'] [b, b'] w = DLx DD a.1 b.1 (w + a.2 + b.2) * DLx DD a.1 b'.1 (w + a.2 + b'.2) *
          (DLx DD a'.1 b.1 (w + a'.2 + b.2) * DLx DD a'.1 b'.1 (w + a'.2 + b'.2)) := fun w => by simp [PP]
      by_cases e1 : a.1 = b.1
      · have n2 : a.1 ≠ b'.1 := fun h => hbb (e1.symm.trans h)
        have n3 : a'.1 ≠ b.1 := fun h => haa (e1.trans h.symm)
        by_cases e4 : a'.1 = b'.1
        · rcases hz with hz | hz
          · refine polarDecomposition_of_vanishing_factor H ha' ha hb' hb e4 e1 (fun w => ?_) hz (smB a' ha' e4)
            rw [hP w, dne _ _ n2, dne _ _ n3]; ring
          · refine polarDecomposition_of_vanishing_factor H ha ha' hb hb' e1 e4 (fun w => ?_) hz (smA a ha e1)
            rw [hP w, dne _ _ n2, dne _ _ n3]; ring
        · refine polarDecomposition_of_one_factor H ha hb e1 (R := fun w => DD a.1 b'.1 (w + a.2 + b'.2) * DD a'.1 b.1 (w + a'.2 + b.2) *
              DD a'.1 b'.1 (w + a'.2 + b'.2))
            (an2 _ _ (an2 _ _ (hE a ha b' hb') (hE a' ha' b hb)) (hE a' ha' b' hb')) (fun w => ?_) ?_
          · rw [hP w, dne _ _ n2, dne _ _ n3, dne _ _ e4]; ring
          · exact bd4 hβ hρ (h0 a ha b hb) (smA a ha e1) (hV a ha a' ha' b hb b hb) (hV a ha a' ha' b hb b' hb')
      · by_cases e2 : a.1 = b'.1
        · have n4 : a'.1 ≠ b'.1 := fun h => haa (e2.trans h.symm)
          by_cases e3 : a'.1 = b.1
          · rcases hz with hz | hz
            · refine polarDecomposition_of_vanishing_factor H ha ha' hb' hb e2 e3 (fun w => ?_) hz (smB a ha e2)
              rw [hP w, dne _ _ e1, dne _ _ n4]; ring
            · refine polarDecomposition_of_vanishing_factor H ha' ha hb hb' e3 e2 (fun w => ?_) hz (smA a' ha' e3)
              rw [hP w, dne _ _ e1, dne _ _ n4]; ring
          · refine polarDecomposition_of_one_factor H ha hb' e2 (R := fun w => DD a.1 b.1 (w + a.2 + b.2) * DD a'.1 b.1 (w + a'.2 + b.2) *
                DD a'.1 b'.1 (w + a'.2 + b'.2))
              (an2 _ _ (an2 _ _ (hE a ha b hb) (hE a' ha' b hb)) (hE a' ha' b' hb')) (fun w => ?_) ?_
            · rw [hP w, dne _ _ e1, dne _ _ e3, dne _ _ n4]; ring
            · exact bd4 hβ hρ (h0 a ha b hb) (smB a ha e2) (hV a ha a' ha' b' hb' b hb) (hV a ha a' ha' b' hb' b' hb')
        · by_cases e3 : a'.1 = b.1
          · have n4 : a'.1 ≠ b'.1 := fun h => hbb (e3.symm.trans h)
            refine polarDecomposition_of_one_factor H ha' hb e3 (R := fun w => DD a'.1 b'.1 (w + a'.2 + b'.2) * DD a.1 b.1 (w + a.2 + b.2) *
                DD a.1 b'.1 (w + a.2 + b'.2))
              (an2 _ _ (an2 _ _ (hE a' ha' b' hb') (hE a ha b hb)) (hE a ha b' hb')) (fun w => ?_) ?_
            · rw [hP w, dne _ _ e1, dne _ _ e2, dne _ _ n4]; ring
            · exact bd4 hβ hρ (h0 a' ha' b hb) (smA a' ha' e3) (hV a' ha' a ha b hb b hb) (hV a' ha' a ha b hb b' hb')
          · by_cases e4 : a'.1 = b'.1
            · refine polarDecomposition_of_one_factor H ha' hb' e4 (R := fun w => DD a'.1 b.1 (w + a'.2 + b.2) * DD a.1 b.1 (w + a.2 + b.2) *
                  DD a.1 b'.1 (w + a.2 + b'.2))
                (an2 _ _ (an2 _ _ (hE a' ha' b hb) (hE a ha b hb)) (hE a ha b' hb')) (fun w => ?_) ?_
              · rw [hP w, dne _ _ e1, dne _ _ e2, dne _ _ e3]; ring
              · exact bd4 hβ hρ (h0 a' ha' b hb) (smB a' ha' e4) (hV a' ha' a ha b' hb' b hb) (hV a' ha' a ha b' hb' b' hb')
            · exact polarDecomposition_of_analyticOnNhd (N := fun w => DD a.1 b.1 (w + a.2 + b.2) * DD a.1 b'.1 (w + a.2 + b'.2) *
                  (DD a'.1 b.1 (w + a'.2 + b.2) * DD a'.1 b'.1 (w + a'.2 + b'.2)))
                (an2 _ _ (an2 _ _ (hE a ha b hb) (hE a ha b' hb')) (an2 _ _ (hE a' ha' b hb) (hE a' ha' b' hb')))
                (fun w => by rw [hP w, dne _ _ e1, dne _ _ e2, dne _ _ e3, dne _ _ e4]) hK

end ArtinGaloisProofs.ContourPairFactorBound
