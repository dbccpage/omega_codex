import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.LocalDivisibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble IsLocalRing ArtinAllFields.EisensteinContinuation₃

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S : F.Lev}

theorem ord_pow (h : Cyc Th n m) (σ : Site Th n A S) {v w : Place p} {g : 𝔾 p} {k : ℕ}
    (hv : FrobIs S v g) (hw : FrobIs S w (g ^ k)) : σ.t ^ m ∣ ev σ (heckeNewtonDefectPoly n v w k) := by
  rw [ev_heckeNewtonDefectPoly]; exact (h σ).pow v w g k hv hw

theorem ord_loc (h : Cyc Th n m) (σ : Site Th n A S) {v w : Place p} {g : 𝔾 p}
    (hv : v ∈ S) (hg : g ∈ v.D) (hw : FrobIs S w g) : σ.t ^ m ∣ ev σ (heckeLocalDefectPoly n v g w) := by
  rw [ev_heckeLocalDefectPoly]; exact (h σ).loc v hv w g hg hw

theorem not_mem_zero (H : Hyp Th n) (hm : 0 < m) (σ : Site Th n A S) : (m : σ.𝒜.A) ∉ σ.ideal 0 := fun h => by
  have h1 := (σ.dvd_c_iff 0).2 h
  obtain ⟨_, _⟩ := σ.domain_C
  rw [Nat.cast_zero, zero_dvd_iff, map_natCast, Nat.cast_eq_zero] at h1
  omega

theorem eq_zero_of_pow_dvd (H : Hyp Th n) (σ : Site Th n A S) {x : σ.Γ.C} (h : ∀ e : ℕ, (p : σ.Γ.C) ^ e ∣ x) : x = 0 := by
  obtain ⟨_, _⟩ := σ.domain_C
  have hp : ¬ IsUnit (p : σ.Γ.C) := fun hu => by
    have h1 : (p : σ.Γ.C) ∣ σ.Γ.c 1 := hu.dvd
    exact ne_top σ (.inl rfl) ((Ideal.eq_top_iff_one _).2 ((σ.dvd_c_iff p).1 h1))
  have := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {(p : σ.Γ.C)}) (fun e => hp (Ideal.span_singleton_eq_top.1 e))
  rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
  intro e
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h e

theorem succ_of (H : Hyp Th n) (h : Cyc Th n m) (hm : m = 1 ∨ 0 < m ∧ Laws Th n) : Cyc Th n (m + 1) := by
  suffices hz : ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S),
      (∀ (v w : Place p) (g : 𝔾 p) (k : ℕ), FrobIs S v g → FrobIs S w (g ^ k) → frm σ m (heckeNewtonDefectPoly n v w k) = 0) ∧
      ∀ (v w : Place p) (g : 𝔾 p), v ∈ S → g ∈ v.D → FrobIs S w g → frm σ m (heckeLocalDefectPoly n v g w) = 0 by
    intro F A S σ
    refine ⟨fun v w g k hv hw => ?_, fun v hv w g hg hw => ?_⟩
    · rw [← ev_heckeNewtonDefectPoly]; exact pow_dvd_of_frm σ H (ord_pow h σ hv hw) ((hz σ).1 v w g k hv hw)
    · rw [← ev_heckeLocalDefectPoly]; exact pow_dvd_of_frm σ H (ord_loc h σ hv hg hw) ((hz σ).2 v w g hv hg hw)
  rcases hm with rfl | ⟨hm, hL⟩
  · have hB : ∀ e, Below Th n 1 e := by
      intro e
      induction e with
      | zero => exact ⟨fun σ v w g k hv hw => ⟨ord_pow h σ hv hw, by simp⟩, fun σ v w g hv hg hw => ⟨ord_loc h σ hv hg hw, by simp⟩⟩
      | succ e ih =>
        have hmI : ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S), ((1 : ℕ) : σ.𝒜.A) ∉ σ.ideal p := fun σ h1 => by
          rw [Nat.cast_one] at h1
          exact ne_top σ (.inl rfl) ((Ideal.eq_top_iff_one _).2 h1)
        exact ⟨fun σ v w g k hv hw => ⟨ord_pow h σ hv hw, by
            rw [pow_succ]; exact pow_dvd H (.inl rfl) (.inl rfl) ih hmI σ hv hw⟩,
          fun σ v w g hv hg hw => ⟨ord_loc h σ hv hg hw, by
            rw [pow_succ]; exact loc_dvd H (.inl rfl) (.inl rfl) ih hmI σ hv hg hw⟩⟩
    intro F A S σ
    exact ⟨fun v w g k hv hw => eq_zero_of_pow_dvd H σ fun e => ((hB e).pow σ v w g k hv hw).2,
      fun v w g hv hg hw => eq_zero_of_pow_dvd H σ fun e => ((hB e).loc σ v w g hv hg hw).2⟩
  · intro F A S σ
    have hB : Below Th n m 0 :=
      ⟨fun σ v w g k hv hw => ⟨ord_pow h σ hv hw, by simp⟩, fun σ v w g hv hg hw => ⟨ord_loc h σ hv hg hw, by simp⟩⟩
    exact ⟨fun v w g k hv hw => by
        simpa using pow_dvd H (.inr ⟨rfl, hL⟩) (.inr rfl) hB (not_mem_zero H hm) σ hv hw,
      fun v w g hv hg hw => by
        simpa using loc_dvd H (.inr ⟨rfl, hL⟩) (.inr rfl) hB (not_mem_zero H hm) σ hv hg hw⟩

end ArtinAllFieldsProofs.CyclicColumnMatrices
