import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.MultiplicityStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem boundedMultiplicityOfDescent_holds : BoundedMultiplicityOfDescent := by
  intro hD hU p _ C k _ _ P W F hP hF
  let _ := UnitaryBaseChange.DefiniteFrameBoxes.dS (↥k) C.b
  let _ := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra (↥k) C.b
  obtain ⟨hUP, hDN, hInp, hHP, -, hIDA, hCnt⟩ := hU
  have hInp' := hInp
  obtain ⟨hSoft, hAM, hLM, -, -, -, -, -, -, -, -, hJL, -⟩ := hInp'
  have hn : 1 ≤ C.b := by have := C.two_le; omega
  have hSB : (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so).SB = ∅ := rfl
  obtain ⟨MH, I, m, s, hConeLatticeDataStatement, -, hTrH⟩ :=
    hHP k C.b (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) W.l P.unr hn
  have hcase : UnitaryBaseChange.Case (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) {P.w₁} :=
    Or.inl ⟨⟨UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeMatrixFrame P.unr P.so⟩, Finset.singleton_nonempty _⟩
  have hLand : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b).Land :=
    UnitaryBaseChange.landM k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k) (2 * C.b + 1) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) (by omega) P.unr ⟨UnitaryBaseChange.DefiniteFrameBoxes.αD k C.b⟩
  have hpw : UnitaryLift.cP P.w₁ ≠ P.w₁ := (hP.pw P.w₁ hP.pw₁).1
  have hc : ∀ w ∈ ({P.w₁} : Finset (AdelicSymplecticBasics.Pl k)), UnitaryLift.cP w ≠ w ∧ UnitaryLift.cP w ∉ ({P.w₁} : Finset (AdelicSymplecticBasics.Pl k)) ∧
      w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so).SB := by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨hpw, by simpa using hpw, by simp [hSB]⟩
  have hId := hIDA hCnt hAM hLM hSoft k C.b (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) W.l P.unr hn
    hLand {P.w₁} F.M MH I 1 (by norm_num) hc (hF.tr _ hcase) (hTrH _ hcase)
  set a₀ : ℂ := 1 * 2 ^ ((2 * C.b + 1) * Fintype.card (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b).I) /
    ∏ i, (((2 * C.b + 1).choose ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b).p i) : ℕ) : ℂ) with ha₀
  have ha₀0 : a₀ ≠ 0 := by
    rw [ha₀]
    refine div_ne_zero (by simp) ?_
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have hle : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b).p i ≤ 2 * C.b + 1 := by
      unfold UnitaryBaseChange.Arc.p
      exact (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hDN' := hDN hInp hUP k C.b (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) {P.w₁} W.l.a F.M MH I a₀
    m s P.unr hn hId hConeLatticeDataStatement
  refine ⟨⌈‖s.trace‖ / ‖a₀‖⌉₊, ?_⟩
  intro Pi r Ny σ hind hy
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp [hr]
  have hTyA : ∀ y, UnitaryBaseChange.TyA (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) F.M (Ny y) := fun y => by
    intro w hw
    simp [hSB] at hw
  have htr : s.trace ≠ 0 := hDN'.1 ⟨Ny ⟨0, hr⟩, (hy _).1.1, (hy _).2.2.1, hTyA _⟩
  have hb := hD hInp hUP k C.b (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ C.b k) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so) {P.w₁} W.l.a F.M MH I a₀
    m s P.unr hn hId hConeLatticeDataStatement hJL (by simp [hSB]) (by simp [hSB]) Pi r Ny (fun y => (hy y).1.1) hind
    (fun y => (hy y).2.2.1) hTyA (fun y => (hy y).2.1) (fun y => (hy y).2.2.2) htr
  have hpos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀0
  have hr' : (r : ℝ) ≤ ‖s.trace‖ / ‖a₀‖ := by
    rw [le_div_iff₀ hpos]
    linarith
  exact_mod_cast hr'.trans (Nat.le_ceil _)

end ArtinAllFieldsProofs.EligibleFormCount.Count
