import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.Iteration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist

namespace AbsoluteGrothendieck.UniformSenBounds.Core.OrthogonalizationIteration

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

noncomputable section

section Mono

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem zero_le_vectorSpectralNorm₂ (S : W4Base p Cp G) {q : ℕ} (u : Fin q → S.Ainf) :
    0 ≤ vectorSpectralNorm S u :=
  Real.iSup_nonneg fun _ => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _

theorem orthogonalizationState_mono (S : W4Base p Cp G) {L : LeafData S} (Y : leafFunctionData S L) (n : ℕ)
    {q k : ℕ} (W : Set (Fin q → S.Ainf)) (naA : (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
    (XX : Finset Cp) (P : Cp → (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
    (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp) {K K' : ℝ} (hK : K ≤ K')
    (h : orthogonalizationState S Y n W naA XX P b cls K) : orthogonalizationState S Y n W naA XX P b cls K' := by
  obtain ⟨h1, h2, hAO, htri, hdet⟩ := h
  refine ⟨h1, h2, fun g hg j => (hAO g hg j).trans
    (mul_le_mul_of_nonneg_right hK (zero_le_vectorSpectralNorm₂ S _)), fun j => ?_, hdet⟩
  obtain ⟨dj, hdj, hdj0, ej, hej, hej0, cc, hcc, hcc0, heq, hb⟩ := htri j
  refine ⟨dj, hdj, hdj0, ej, hej, hej0, cc, hcc, hcc0, heq, fun i hi => (hb i hi).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hK (mul_nonneg (mul_nonneg
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _))
    (zero_le_vectorSpectralNorm₂ S _))

end Mono

theorem orthogonalizationTerminates_of_step (hstep : orthogonalizationStep) : orthogonalizationTerminates := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW la C0 cx c' q hla hC0 hcx hc'
  classical
  have hst := fun (K : ℝ) (hK : 1 ≤ K) =>
    hstep p Cp G S hW K la C0 (c' K) cx hK hla hC0 (hc' K) hcx
  let Knext : ℝ → ℝ := fun K => if h : 1 ≤ K then Classical.choose (hst K h) else 1
  have hKn : ∀ K (h : 1 ≤ K), Knext K = Classical.choose (hst K h) := fun K h => dif_pos h
  let Ks : ℕ → ℝ := fun i => Nat.rec (1 : ℝ) (fun _ K => Knext K) i
  have hKs0 : Ks 0 = 1 := rfl
  have hKsS : ∀ i, Ks (i + 1) = Knext (Ks i) := fun i => rfl
  have hKs1 : ∀ i, 1 ≤ Ks i := by
    intro i
    induction i with
    | zero => rw [hKs0]
    | succ i ih => rw [hKsS, hKn _ ih]; exact (Classical.choose_spec (hst _ ih)).1
  let Kf : ℝ := (Finset.range (q + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos q)⟩ Ks
  have hKf : ∀ i, i ≤ q → Ks i ≤ Kf := fun i hi =>
    Finset.le_sup' Ks (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨Kf, (hKs1 0).trans (hKf 0 (Nat.zero_le q)), ?_⟩
  intro L Y n hT W naA XX P m ws wcl hWA hWadd hWsmul hWna hleib hnab hdA hP1 hP2 hPsum hPidem
    hPorth hcx' hLB hgen
  have h10 : (1 : S.Ainf) ≠ 0 := by
    intro h
    have h1 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_one S L
    rw [h, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S] at h1
    exact zero_ne_one h1
  have main : ∀ i, i ≤ q + 1 →
      (∃ (b : Fin i → Fin q → S.Ainf) (cls : Fin i → Cp),
        orthogonalizationState S Y n W naA XX P b cls (Ks i)) ∨
      (∃ (k : ℕ) (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp),
        orthogonalizationState S Y n W naA XX P b cls Kf ∧
        ∀ l, ∀ R : Fin (k + 1) → Fin q, (Matrix.of fun (a c : Fin (k + 1)) =>
          (Fin.snoc (α := fun _ => Fin q → S.Ainf) b (ws l) c) (R a)).det = 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      left
      refine ⟨Fin.elim0, Fin.elim0, ⟨fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0,
        fun j => j.elim0, Fin.elim0, ?_⟩⟩
      rw [Matrix.det_isEmpty]
      exact h10
    | succ i ih =>
      intro hi
      rcases ih (by omega) with ⟨b, cls, hS⟩ | hstop
      · by_cases hex : ∃ l, ∃ R : Fin (i + 1) → Fin q, (Matrix.of fun (a c : Fin (i + 1)) =>
            (Fin.snoc (α := fun _ => Fin q → S.Ainf) b (ws l) c) (R a)).det ≠ 0
        · obtain ⟨l, R, hR⟩ := hex
          left
          have h1 := hKs1 i
          obtain ⟨hwl, hyp512, hPw, hPw0, hnaw⟩ := hgen l
          obtain ⟨b', hb'⟩ := (Classical.choose_spec (hst (Ks i) h1)).2 L Y n hT q i W naA XX P b
            cls (wcl l) (ws l) hWA hWadd hWsmul hWna hleib hnab hdA hP1 hP2 hPsum hPidem hPorth hS
            (fun x' hx' hne h hh hcl D hD =>
              hLB (Ks i) h1 i b cls hS (wcl l) hwl x' hx' hne h hh hcl D hD)
            hwl (hcx' _ hwl) hyp512 hPw hPw0 hnaw ⟨R, hR⟩
          rw [hKsS, hKn _ h1]
          exact ⟨_, _, hb'⟩
        · right
          push Not at hex
          exact ⟨i, b, cls, orthogonalizationState_mono S Y n W naA XX P b cls (hKf i (by omega)) hS, hex⟩
      · right; exact hstop
  rcases main (q + 1) le_rfl with ⟨b, cls, hS⟩ | ⟨k, b, cls, hS, hstop⟩
  · exfalso
    obtain ⟨-, -, -, -, R, hR⟩ := hS
    obtain ⟨a, a', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt R (by simp)
    apply hR
    exact Matrix.det_zero_of_row_eq hne (by funext c; simp [Matrix.of_apply, heq])
  · exact ⟨k, b, cls, hS, hstop⟩

end

end AbsoluteGrothendieck.UniformSenBounds.Core.OrthogonalizationIteration
