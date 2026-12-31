import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerOutsideBadPlaces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

section places
variable {k : Fld} [NumberField k] [IsCMField k]

theorem v_unique {v v' : (places k).V} {w : RamanujanSelberg.Pl k} (h : w = v.1 ∨ w = conjOf v.1)
    (h' : w = v'.1 ∨ w = conjOf v'.1) : v = v' := by
  have c1 : Chosen v.1 := v.2
  have c2 : Chosen v'.1 := v'.2
  apply Subtype.ext
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact h'
  · exact h'.trans (ArtinGaloisProofs.g1true.conjOf_of_chosen c2 (h' ▸ c1))
  · exact (ArtinGaloisProofs.g1true.conjOf_of_chosen c1 (h' ▸ c2)).symm.trans h'
  · have := congrArg conjOf h'
    rwa [ArtinGaloisProofs.g1true.conjOf_conjOf, ArtinGaloisProofs.g1true.conjOf_conjOf] at this

theorem below (w : RamanujanSelberg.Pl k) : ∃ v : (places k).V, w = v.1 ∨ w = conjOf v.1 := by
  rcases ArtinGaloisProofs.g1true.chosen_or w with h | h
  · exact ⟨⟨w, h⟩, Or.inl rfl⟩
  · exact ⟨⟨conjOf w, h⟩, Or.inr (ArtinGaloisProofs.g1true.conjOf_conjOf w).symm⟩

theorem reducedSubspace_congr {N : ℕ} (w : RamanujanSelberg.Pl k) (F G : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ)
    (h : F (conjOf w) = G (conjOf w)) : ConjugateWhittakerFunction w F = ConjugateWhittakerFunction w G := by
  funext y
  unfold ConjugateWhittakerFunction
  rw [h]
end places

section sys
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem basePair_condition_of_massFormula (S : Sys T Tw n gc g κ O) (hY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) :
    ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) := by
  have h : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := hY.2
  have e1 : ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S = h.choose.1 := dif_pos h
  have e2 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = h.choose.2 := dif_pos h
  rw [e1, e2]
  exact h.choose_spec

theorem off_good (hn : 1 ≤ n) (S : Sys T Tw n gc g κ O) (hY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw) (w : RamanujanSelberg.Pl k)
    (hoff : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, w ≠ v.1 ∧ w ≠ conjOf v.1) :
    w ∉ Tw.S ∧ (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 → (g.Z (2 * n + 1)).ψl w y = 1) ∧
      ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧ (g.Z (2 * n + 1)).ψl w y ≠ 1 := by
  obtain ⟨v, hv⟩ := below w
  have hvE : v ∉ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S := fun h => by
    rcases hv with e | e
    · exact (hoff v h).1 e
    · exact (hoff v h).2 e
  obtain ⟨hSsub, -, -, -, hcpt, -, hstd⟩ := basePair_condition_of_massFormula S hY
  have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hSsub v h)
  refine ⟨fun hw => ?_, ?_⟩
  · apply hvS
    apply Finset.mem_subtype.mpr
    rcases hv with rfl | rfl
    · exact hw
    · exact (ArtinGaloisProofs.g1true.conjOf_mem_iff Tw v.1).mp hw
  · have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
    obtain ⟨D, -, hψ⟩ := hstd i 0 h0
    have hwv : w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)) := by
      rcases hv with rfl | rfl <;> simp
    have hc : cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) = 1 := by
      rcases hv with rfl | rfl
      · exact (hcpt v (Or.inl hvE)).1
      · exact (hcpt v (Or.inl hvE)).2
    obtain ⟨h1, y, hy1, hy2⟩ := hψ v hvS w hwv ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    rw [hc] at h1 hy2
    simp only [Units.val_one, Matrix.one_apply_eq, inv_one, one_mul] at h1 hy2
    exact ⟨h1, y, hy1, hy2⟩
end sys

section main
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem main (hSph : ArtinGalois.AutomorphicHeckeAnalysis.Uw.NormalisedSphericalWhittakerExists) (hLoc : ArtinGalois.AutomorphicHeckeAnalysis.Uw.LocExM) (hN : Tw.N = 2 * n + 1) (hn : 1 ≤ n)
    (S : Sys T Tw n gc g κ O) (hY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i)
    (hRS : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : (places k).split v,
      ∃ F : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
        ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
          ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ →
            IsSplitRepresentingWhittakerPair g v h ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) σ₁ σ₂ (F (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w F))
    (hRI : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : ¬ (places k).split v,
      ∃ W : GL (Fin (2 * n + 1)) ((g.Qi v h).w.adicCompletion k) → ℂ,
        ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ →
          ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → IsInertRepresentingWhittakerVector g v h ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h) σ W)
    (hD : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : (places k).split v, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
      (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ →
        ∃ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), σ₁.IsDual σ₂) :
    ∃ Wf, CarriesBesselWhittakerWitnesses g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) Wf ∧
      InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf := by
  obtain ⟨FS, hFSs, hFSi⟩ : ∃ FS : (places k).V → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
      (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : (places k).split v,
        ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
          ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ →
            IsSplitRepresentingWhittakerPair g v h ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) σ₁ σ₂ (FS v (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w (FS v))) ∧
      (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : ¬ (places k).split v,
        ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ →
          ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → IsInertRepresentingWhittakerVector g v h ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h) σ (FS v (g.Qi v h).w)) := by
    refine ⟨fun v => if hv : v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S then
      (if h : (places k).split v then (hRS v hv h).choose else
        fun w => if hw : (g.Qi v h).w = w then hw ▸ (hRI v hv h).choose else 0) else fun _ _ => 0, ?_, ?_⟩
    · intro v hv h
      simp only [dif_pos hv, dif_pos h]
      exact (hRS v hv h).choose_spec
    · intro v hv h
      simp only [dif_pos hv, dif_neg h]
      exact (hRI v hv h).choose_spec
  obtain ⟨Ws, hWs⟩ : ∃ Ws : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
      ∀ w, (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, w ≠ v.1 ∧ w ≠ conjOf v.1) →
        Ws w 1 = 1 ∧ (∀ x ∈ RamanujanSelberg.KO w (2 * n + 1), ∀ y, Ws w (y * x) = Ws w y) ∧
          ∀ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)), IsFormOfMember τ φ₀ → ArtinGalois.Aut.Loc w φ₀ σ →
            Ws w ∈ σ.Wh ((g.Z (2 * n + 1)).ψl w) := by
    refine ⟨fun w => if hw : w ∉ Tw.S ∧ (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 → (g.Z (2 * n + 1)).ψl w y = 1) ∧
        ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧ (g.Z (2 * n + 1)).ψl w y ≠ 1 then
      (hSph k Tw n i τ w ((g.Z (2 * n + 1)).ψl w) hN hw.1 hw.2.1 hw.2.2).choose else 0, ?_⟩
    intro w hoff
    have hw := off_good hn S hY i w hoff
    simp only [dif_pos hw]
    exact (hSph k Tw n i τ w ((g.Z (2 * n + 1)).ψl w) hN hw.1 hw.2.1 hw.2.2).choose_spec
  obtain ⟨Wf, hin, hout⟩ : ∃ Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
      (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ w, (w = v.1 ∨ w = conjOf v.1) → Wf w = FS v w) ∧
      (∀ w, (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, w ≠ v.1 ∧ w ≠ conjOf v.1) → Wf w = Ws w) := by
    refine ⟨fun w => if h1 : ∃ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, w = v.1 ∨ w = conjOf v.1 then FS h1.choose w else Ws w,
      ?_, ?_⟩
    · intro v hv w hw
      have h1 : ∃ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, w = v.1 ∨ w = conjOf v.1 := ⟨v, hv, hw⟩
      simp only [dif_pos h1]
      rw [v_unique h1.choose_spec.2 hw]
    · intro w hoff
      have h1 : ¬ ∃ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, w = v.1 ∨ w = conjOf v.1 := by
        rintro ⟨v, hv, e | e⟩
        · exact (hoff v hv).1 e
        · exact (hoff v hv).2 e
      simp only [dif_neg h1]
  have hws : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : (places k).split v, Wf (g.Qs v h).w = FS v (g.Qs v h).w :=
    fun v hv h => hin v hv _ (Or.inl (g.hs v h).1)
  have hwb : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : (places k).split v,
      ConjugateWhittakerFunction (g.Qs v h).w Wf = ConjugateWhittakerFunction (g.Qs v h).w (FS v) := fun v hv h =>
    reducedSubspace_congr _ _ _ (hin v hv _ (Or.inr (by rw [(g.hs v h).1])))
  have hwi : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : ¬ (places k).split v, Wf (g.Qi v h).w = FS v (g.Qi v h).w :=
    fun v hv h => hin v hv _ (Or.inl (g.hi v h).1)
  have hsph : SphOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) Wf := fun w hoff => by
    rw [hout w hoff]
    exact ⟨(hWs w hoff).1, (hWs w hoff).2.1⟩
  refine ⟨Wf, ⟨hsph, fun v hv => ⟨fun h => ?_, fun h => ?_⟩⟩, ⟨hsph, fun v hv => ⟨fun h φ σ₁ σ₂ hm hl hd => ?_,
    fun h φ σ hm hl => ?_⟩⟩, fun w hoff φ₀ σ hm hl => ?_⟩
  · obtain ⟨φ, σ₁, hm, hl⟩ := hLoc k Tw n i τ (g.Qs v h).w hN
    obtain ⟨σ₂, hd⟩ := hD v hv h φ σ₁ hm hl
    refine ⟨φ, σ₁, σ₂, hm, hl, hd, ?_⟩
    rw [hws v hv h, hwb v hv h]
    exact hFSs v hv h φ σ₁ σ₂ hm hl hd
  · obtain ⟨φ, σ, hm, hl⟩ := hLoc k Tw n i τ (g.Qi v h).w hN
    refine ⟨φ, σ, hm, hl, ?_⟩
    rw [hwi v hv h]
    exact hFSi v hv h φ σ hm hl
  · have := hFSs v hv h φ σ₁ σ₂ hm hl hd
    rw [hws v hv h, hwb v hv h]
    exact ⟨this.1, this.2.1⟩
  · rw [hwi v hv h]
    exact (hFSi v hv h φ σ hm hl).1
  · rw [hout w hoff]
    exact (hWs w hoff).2.2 φ₀ σ hm hl
end main
end ArtinGaloisProofs.WhittakerOutsideBadPlaces
