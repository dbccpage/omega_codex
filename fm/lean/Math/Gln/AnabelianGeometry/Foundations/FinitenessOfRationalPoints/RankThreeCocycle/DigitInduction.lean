import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.FirstLetterCorrection

namespace PadicSections
namespace B

theorem digitInductionStep_of_digitLengthWeightRaising (hcs : DigitLengthWeightRaising) (hl : WordLengthWeightBound) : NormalFormDigitStep := by
  intro p _ w₁ r v j i i₁ wmax Λ hn hw F _ Φ δ hδ G _ α s c hc N k hN hk hF
  have hw1 : 1 ≤ w₁ := by have := hn.hw; omega
  let Q : ℕ → Prop := fun d => ∃ f, IsCocycleNormalForm Φ s i N k (tw α c f) ∧
    ∀ g, HighIn p Λ.wt d (N + k + 1) (Φ.sg N (tw α c f g))
  have hQ0 : Q (N + k + 1) := by
    refine ⟨1, by rw [tw_one_eq_self]; exact hF, fun g d' hd' => ?_⟩
    exact hl p w₁ Λ (N + k + 1) d' (le_trans hd' (Nat.le_mul_of_pos_right d' hw1)) _
  have hstep : ∀ d, 2 ≤ d → Q (d + 1) → Q d := by
    rintro d hd ⟨f, hf1, hf2⟩
    obtain ⟨f', h1, h2⟩ := hcs p w₁ r v j i i₁ wmax Λ hn hw F Φ δ hδ G α s (tw α c f)
      (isCocycle_tw α c hc f) N k d hN hk hd hf1 hf2
    refine ⟨f * f', ?_, ?_⟩
    · rw [← tw_tw_eq_tw_mul]; exact h1
    · rw [← tw_tw_eq_tw_mul]; exact h2
  have hall : ∀ t, t + 2 ≤ N + k + 1 → Q (N + k + 1 - t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hQ0
    | succ t ih =>
      intro ht
      have := hstep (N + k + 1 - (t + 1)) (by omega)
        (by rw [show N + k + 1 - (t + 1) + 1 = N + k + 1 - t by omega]; exact ih (by omega))
      exact this
  obtain ⟨f, hf1, hf2⟩ : Q 2 := by
    have := hall (N + k - 1) (by omega)
    rwa [show N + k + 1 - (N + k - 1) = 2 by omega] at this
  exact ⟨f, hf1.1, hf1.2.1, fun g d hd => hf2 g d hd⟩


theorem DigitInduction.comb_key {E : Type} {p : ℕ} {wt : E → ℕ} {n : ℕ} (X Cg DSf DW DSW : WordCombination₃ E)
    (hD : DSW = DSf + DW) (e : ℕ) (h1 : X - (Cg + DSf) ∈ Fil p wt n) (h2 : DSW ∈ Fil p wt n) :
    prj e X - (prj e Cg - prj e DW) ∈ Fil p wt n := by
  have := AddSubgroup.add_mem _ (DigitInduction.prj_fil e h1) (DigitInduction.prj_fil e h2)
  rw [hD, DigitInduction.prj_sub, DigitInduction.prj_add, DigitInduction.prj_add] at this
  convert this using 1
  abel

theorem digitLengthWeightRaising_of_oneDigitBracket (hdig : OneDigitBracketLinear) (hl : LeadingClassProperties) (hsm : PrimePowSmulWeightShift) (had : BracketRaisesWeight)
    (hst : BracketWeightStrict) (hgh : CG_hom) : DigitLengthWeightRaising := by
  intro p _ w₁ r v j i i₁ wmax Λ hn hwm F _ Φ δ hδ G _ α s c hc N k d hN hk hd hF hH
  have hv := hn.hv
  have hnw := hn.hw
  have hni := hn.hi
  have hw1 := DigitInduction.wt_le Λ wmax hwm
  have hr1 : 1 ≤ r := by omega
  have hmw : w₁ ≤ N - v := by omega
  have key : ∀ g, ∃ (f' : F) (y : WordCombination₃ Λ.E), s.Test g → f' ∈ Φ.S (N - v + k) ∧
      (∀ e, 2 ≤ e → prj e (Φ.sg N (c g) - δ.D v j (s.u g) (s.a g) (Φ.sg (N - v) f')) ∈
        Fil p Λ.wt (N + k + 1)) ∧
      (∀ e, d ≤ e → prj e (Φ.sg (N - v) f') ∈ Fil p Λ.wt (N - v + k + 1)) ∧
      y ∈ Λ.P ∧ Homog (d - 1) y ∧
      lead p Λ.wt (N - v + k) (prj (d - 1) (Φ.sg (N - v) f')) = red p y := by
    intro g
    by_cases hg : s.Test g
    · obtain ⟨f', hf'S, T1, T2⟩ := DigitInduction.test hsm had hst hn hwm s c N k d hN hk hd hF hH g hg
      have hf'0 : f' ∈ Φ.S (N - v) := Φ.anti (by omega) hf'S
      have hy' : Φ.sg (N - v) f' ∈ Fil p Λ.wt (N - v + k) :=
        (Φ.auxiliary_compat (N - v) (N - v + k) hmw (by omega) (by omega) f' hf'0).2 hf'S
      obtain ⟨y, hyP, hyH, hyl⟩ := (hl p w₁ Λ (N - v + k)).2.2.2.2 (d - 1) _
        (Λ.P_deg _ (Φ.symbol_mem_P _ hmw f' hf'0) _) (DigitInduction.homog_prj _ _) (DigitInduction.prj_fil _ hy')
      exact ⟨f', y, fun _ => ⟨hf'S, T1, T2, hyP, hyH, hyl⟩⟩
    · exact ⟨1, 0, fun h => absurd h hg⟩
  choose Fp Y hFY using key
  let θ : G → WdP p Λ.E := fun g => lead p Λ.wt (N + k) (prj d (Φ.sg N (c g)))
  have hθ : ∀ g h, θ (g * h) = θ g + θ h := by
    intro g h
    have e := hgh p w₁ r v j Λ F Φ δ G α s (by omega) c hc N (by omega) hF.1 g h
    have hA := hF.2.2 (g * h) d hd
    have hB := hF.2.2 g d hd
    have hC := hF.2.2 h d hd
    show lead p Λ.wt (N + k) _ = lead p Λ.wt (N + k) _ + lead p Λ.wt (N + k) _
    rw [DigitInduction.lead_eq hl (N + k) hA (AddSubgroup.add_mem _ hB hC)
      (by rw [← DigitInduction.prj_add, ← DigitInduction.prj_sub]; exact DigitInduction.prj_fil d (DigitInduction.fil_anti (by omega) e)),
      DigitInduction.lead_add hl _ hB hC]
  have hθt : ∀ g, s.Test g → θ g = wordBracket₂ Λ.x (DigitInduction.vectorModP s g) (red p (Y g)) := by
    intro g hg
    obtain ⟨hf'S, T1, T2, _, _, hyl⟩ := hFY g hg
    have hy' : Φ.sg (N - v) (Fp g) ∈ Fil p Λ.wt (N - v + k) :=
      (Φ.auxiliary_compat (N - v) (N - v + k) hmw (by omega) (by omega) _ (Φ.anti (by omega) hf'S)).2 hf'S
    show lead p Λ.wt (N + k) _ = _
    rw [DigitInduction.D_lead hl hsm had δ v j hv (s.u g) (s.a g) (N - v + k) (N + k) d (by omega) hd _ hy'
      (T2 d le_rfl) _ (hF.2.2 g d hd) (by rw [← DigitInduction.prj_sub]; exact T1 d hd), hyl]
    rfl
  obtain ⟨g₁, hg₁, _, c0, hc0, hall⟩ := hdig p w₁ Λ G (DigitInduction.vectorModP s) s.Test θ Y d hd
    (DigitInduction.ubar_mul_eq_add s hr1) hθ (fun g hg => ((DigitInduction.test_of s g).1 hg).1)
    (fun u₀ hu₀ g₀ hg₀ => DigitInduction.exists_ubar_eq_and_test_mul hn hδ s u₀ hu₀ g₀ hg₀)
    (fun g hg => ⟨(hFY g hg).2.2.2.1, (hFY g hg).2.2.2.2.1, hθt g hg⟩)
  obtain ⟨hf₁S, _, T2₁, _, _, hyl₁⟩ := hFY g₁ hg₁
  obtain ⟨f₂, hf₂S, hf₂⟩ := Φ.pow (Pi.single 0 1) (N - v + k) (by omega)
    ((c0.val : ℤ) * (p : ℤ) ^ (N - v + k - w₁)) (dvd_mul_left _ _)
  have hf₀S : Fp g₁ * f₂ ∈ Φ.S (N - v + k) := Subgroup.mul_mem _ hf₁S hf₂S
  have hfS : (Fp g₁ * f₂)⁻¹ ∈ Φ.S (N - v + k) := Subgroup.inv_mem _ hf₀S
  have hfS' : (Fp g₁ * f₂)⁻¹ ∈ Φ.S (N - v) := Φ.anti (by omega) hfS
  have hy₁F : Φ.sg (N - v) (Fp g₁) ∈ Fil p Λ.wt (N - v + k) :=
    (Φ.auxiliary_compat (N - v) (N - v + k) hmw (by omega) (by omega) _ (Φ.anti (by omega) hf₁S)).2 hf₁S
  have hvF : ((c0.val : ℤ) * (p : ℤ) ^ (N - v + k - w₁)) • vec Λ.x (Pi.single 0 1) ∈
      Fil p Λ.wt (N - v + k) := DigitInduction.vec_fil _ _ _ (dvd_mul_left _ _)
  have hWF : Φ.sg (N - v) (Fp g₁) + ((c0.val : ℤ) * (p : ℤ) ^ (N - v + k - w₁)) •
      vec Λ.x (Pi.single 0 1) ∈ Fil p Λ.wt (N - v + k) := AddSubgroup.add_mem _ hy₁F hvF
  have hWd : ∀ e, d ≤ e → prj e (Φ.sg (N - v) (Fp g₁) + ((c0.val : ℤ) *
      (p : ℤ) ^ (N - v + k - w₁)) • vec Λ.x (Pi.single 0 1)) ∈ Fil p Λ.wt (N - v + k + 1) := by
    intro e he
    rw [DigitInduction.prj_add, DigitInduction.prj_smul, DigitInduction.prj_vec _ _ _ (by omega), smul_zero, add_zero]
    exact T2₁ e he
  have herr : Φ.sg (N - v) (Fp g₁ * f₂)⁻¹ + (Φ.sg (N - v) (Fp g₁) + ((c0.val : ℤ) *
      (p : ℤ) ^ (N - v + k - w₁)) • vec Λ.x (Pi.single 0 1)) ∈ Fil p Λ.wt (N - v + r) := by
    have e1 := DigitInduction.symbol_inv_add_symbol_mem_fil Φ (N - v) hmw _ (Φ.anti (by omega) hf₀S)
    have e2 := Φ.symbolMul (N - v) hmw _ (Φ.anti (by omega) hf₁S) _ (Φ.anti (by omega) hf₂S)
    have e3 := DigitInduction.sg_sub_sg_add_mem_Fil_of_le Φ (N - v) hmw k f₂ hf₂S
    have e4 := DigitInduction.fil_anti (show N - v + r ≤ N - v + k + r by omega) hf₂
    have := AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ e1 e2) e3) e4
    convert this using 1
    abel
  have hsgf : Φ.sg (N - v) (Fp g₁ * f₂)⁻¹ ∈ Fil p Λ.wt (N - v + k) :=
    (Φ.auxiliary_compat (N - v) (N - v + k) hmw (by omega) (by omega) _ hfS').2 hfS
  have hc' : ∀ g e, 2 ≤ e → prj e (Φ.sg N (tw α c (Fp g₁ * f₂)⁻¹ g)) ∈ Fil p Λ.wt (N + k) := by
    intro g e he
    have hconj := (DigitInduction.conj Φ s c g (N - v) N (by omega) hmw _ hfS' (hF.1 g)).2
    have hD := DigitInduction.D_fil hsm had δ v j hv (s.u g) (s.a g) _ _ hsgf
    rw [show N - v + k + v = N + k by omega] at hD
    have := AddSubgroup.add_mem _ (AddSubgroup.add_mem _
      (DigitInduction.prj_fil e (DigitInduction.fil_anti (show N + k ≤ N + r by omega) hconj)) (hF.2.2 g e he)) (DigitInduction.prj_fil e hD)
    rw [← DigitInduction.prj_add, ← DigitInduction.prj_add] at this
    convert this using 2
    abel
  refine ⟨(Fp g₁ * f₂)⁻¹,
    ⟨fun g => (DigitInduction.conj Φ s c g (N - v) N (by omega) hmw _ hfS' (hF.1 g)).1, ?_, hc'⟩, ?_⟩
  · intro g hg
    obtain ⟨μ, fg, hfg, hμ, hform⟩ := hF.2.1 g hg
    have hconj := (DigitInduction.conj Φ s c g (N - v) N (by omega) hmw _ hfS' (hF.1 g)).2
    refine ⟨μ, fg * (Fp g₁ * f₂)⁻¹, Subgroup.mul_mem _ hfg hfS', hμ, ?_⟩
    have e1 := AddSubgroup.neg_mem _ (Φ.symbolMul (N - v) hmw fg hfg _ hfS')
    rw [neg_sub] at e1
    have e2 := DigitInduction.D_fil hsm had δ v j hv (s.u g) (s.a g) _ _ e1
    rw [show N - v + r + v = N + r by omega] at e2
    have := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (DigitInduction.fil_anti (show N + (r - i) ≤ N + r by omega) hconj) hform)
      (DigitInduction.fil_anti (show N + (r - i) ≤ N + r by omega) e2)
    convert this using 1
    simp only [DigitInduction.D_add, DigitInduction.D_sub]
    abel
  · intro g e he
    have hconj := (DigitInduction.conj Φ s c g (N - v) N (by omega) hmw _ hfS' (hF.1 g)).2
    have hDerr := DigitInduction.D_fil hsm had δ v j hv (s.u g) (s.a g) _ _ herr
    rw [show N - v + r + v = N + r by omega] at hDerr
    have key : prj e (Φ.sg N (tw α c (Fp g₁ * f₂)⁻¹ g)) - (prj e (Φ.sg N (c g)) -
        prj e (δ.D v j (s.u g) (s.a g) (Φ.sg (N - v) (Fp g₁) + ((c0.val : ℤ) *
          (p : ℤ) ^ (N - v + k - w₁)) • vec Λ.x (Pi.single 0 1)))) ∈ Fil p Λ.wt (N + k + 1) := by
      exact DigitInduction.comb_key _ _ _ _ _ (DigitInduction.D_add v j _ _ _ _) e
        (DigitInduction.fil_anti (show N + k + 1 ≤ N + r by omega) hconj)
        (DigitInduction.fil_anti (show N + k + 1 ≤ N + r by omega) hDerr)
    rcases Nat.lt_or_ge d e with hde | hde
    · have h1 := hH g e hde
      have h2 := DigitInduction.pres_high hsm had δ v j hv (s.u g) (s.a g) (N - v + k) d _ hWd e hde
      rw [show N - v + k + 1 + v = N + k + 1 by omega] at h2
      have := AddSubgroup.add_mem _ key (AddSubgroup.sub_mem _ h1 h2)
      rwa [sub_add_cancel] at this
    · have hed : e = d := le_antisymm hde he
      rw [hed] at key ⊢
      have hA := hc' g d hd
      have hB : prj d (Φ.sg N (c g)) - prj d (Φ.sg N (tw α c (Fp g₁ * f₂)⁻¹ g)) ∈
          Fil p Λ.wt (N + k) := AddSubgroup.sub_mem _ (hF.2.2 g d hd) hA
      have hBD : (prj d (Φ.sg N (c g)) - prj d (Φ.sg N (tw α c (Fp g₁ * f₂)⁻¹ g))) -
          prj d (δ.D v j (s.u g) (s.a g) (Φ.sg (N - v) (Fp g₁) + ((c0.val : ℤ) *
            (p : ℤ) ^ (N - v + k - w₁)) • vec Λ.x (Pi.single 0 1))) ∈ Fil p Λ.wt (N + k + 1) := by
        have := AddSubgroup.neg_mem _ key
        convert this using 1
        abel
      have hlB := DigitInduction.D_lead hl hsm had δ v j hv (s.u g) (s.a g) (N - v + k) (N + k) d (by omega)
        hd _ hWF (hWd d le_rfl) _ hB hBD
      rw [DigitInduction.prj_add, DigitInduction.lead_add hl _ (DigitInduction.prj_fil _ hy₁F) (DigitInduction.prj_fil _ hvF), hyl₁,
        DigitInduction.lead_vec hl (N - v + k) d (by omega) hd c0 hc0] at hlB
      have hθg : lead p Λ.wt (N + k) (prj d (Φ.sg N (c g)) -
          prj d (Φ.sg N (tw α c (Fp g₁ * f₂)⁻¹ g))) = θ g := by
        rw [hlB]; exact (hall g).symm
      have h0 : lead p Λ.wt (N + k) (prj d (Φ.sg N (tw α c (Fp g₁ * f₂)⁻¹ g))) = 0 := by
        rw [DigitInduction.lead_sub hl _ (hF.2.2 g d hd) hA] at hθg
        have : θ g = lead p Λ.wt (N + k) (prj d (Φ.sg N (c g))) := rfl
        rw [this] at hθg
        have := congrArg (fun x => lead p Λ.wt (N + k) (prj d (Φ.sg N (c g))) - x) hθg
        simpa using this
      exact ((hl p w₁ Λ (N + k)).1 _ hA).1 h0

end B
end PadicSections
