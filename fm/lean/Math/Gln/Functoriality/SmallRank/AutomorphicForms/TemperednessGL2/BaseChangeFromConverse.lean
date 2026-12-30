import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Main
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open TotallyRealFunctoriality.Ba (InducedArchimedeanData ArchimedeanDiscreteParameter ArchimedeanContinuousParameter qj pj)

section
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem baseChange_weight_add (h : k ≤ k') (d : InducedArchimedeanData k 2) (w : CP k') :
    upL h (fun w => d.e w 0 + d.e w 1, fun w => d.l w 0 + d.l w 1) w = upL h (qj d 0) w + upL h (qj d 1) w := by
  simp only [upL, qj]; split_ifs <;> simp <;> ring

theorem baseChangeComplexParameter_add (h : k ≤ k') (d : InducedArchimedeanData k 2) (w : CP k') :
    baseChangeComplexParameter h (fun w => d.u w 0 + d.u w 1, fun w => d.z w 0 + d.z w 1) w = baseChangeComplexParameter h (pj d 0) w + baseChangeComplexParameter h (pj d 1) w := by
  simp only [baseChangeComplexParameter, TotallyRealFunctoriality.Ba.pj]; split_ifs <;> rfl

theorem sum_of {h : k ≤ k'} {π : Cusp k (Fin 2)} {d : InducedArchimedeanData k 2} {L : CP k' → Fin 2 → ℤ} {Z : CP k' → Fin 2 → ℂ} {α : ℝ}
    (H : Up h π d L Z α) (w : CP k') :
    L w 0 + L w 1 = upL h (fun w => d.e w 0 + d.e w 1, fun w => d.l w 0 + d.l w 1) w ∧
    Z w 0 + Z w 1 = baseChangeComplexParameter h (fun w => d.u w 0 + d.u w 1, fun w => d.z w 0 + d.z w 1) w := by
  obtain ⟨hp, hq⟩ := H.2.2.2.2 w
  have h1 : ∑ i, (Z w i + (L w i : ℂ) / 2) = ∑ i, (baseChangeComplexParameter h (pj d i) w + (upL h (qj d i) w : ℂ) / 2) := congrArg Multiset.sum hp
  have h2 : ∑ i, (Z w i - (L w i : ℂ) / 2) = ∑ i, (baseChangeComplexParameter h (pj d i) w - (upL h (qj d i) w : ℂ) / 2) := congrArg Multiset.sum hq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
  rw [baseChange_weight_add, baseChangeComplexParameter_add]
  refine ⟨?_, by linear_combination (h1 + h2) / 2⟩
  have : ((L w 0 + L w 1 : ℤ) : ℂ) = ((upL h (qj d 0) w + upL h (qj d 1) w : ℤ) : ℂ) := by
    push_cast; linear_combination h1 - h2
  exact_mod_cast this
end

def Core : Prop := QuadraticExtensionWithCharacter fun k _ _ _ _ _ _ C => ∀ π : Cusp k (Fin 2), π.Unitary →
  (∀ v, ¬ SplitIn C.le v → (π.loc v).Sph) →
  ∀ v₀, SplitIn C.le v₀ → (π.loc v₀).Sph → ∃ A' : Isob _, AutomorphicTensorProduct.Unit A' ∧ WBC C.le {cf π two_pos} A' ∧
    ∀ v w e, v ≠ v₀ → IsSplitCompletionIso (incl C.le) v w e → isobaricSupport A' w = (isobaricSupport {cf π two_pos} v).map (pull e.symm.toRingHom)

theorem quadraticBaseChangeGL2Exists_of_core (hG : Glob) (hSM : UnitaryIsobaricStrongMultiplicityOne) (hSI : SplitInf) (hC : Core) : QuadraticBaseChangeGL2Exists := by
  intro k k' _ _ s σ η C tc π hu hns
  have hae : ∀ᶠ u in cofinite, (π.loc u).Sph := by
    by_cases hne : Nonempty (AutomorphicTensorProduct.Pl k)
    · obtain ⟨v⟩ := hne
      exact (hG _ 2 π v two_pos).2.2.2.2.2.2.2.2.2.2.2.2
    · exact Filter.Eventually.of_forall fun x => (hne ⟨x⟩).elim
  have hinf : ({v | SplitIn C.le v} \ {v | ¬ (π.loc v).Sph}).Infinite :=
    (hSI k k' s σ η C).diff (Filter.eventually_cofinite.1 hae)
  obtain ⟨v₀, h₀, v₁, h₁, hne⟩ := hinf.nontrivial
  have hs₀ : (π.loc v₀).Sph := by have := h₀.2; simpa using this
  have hs₁ : (π.loc v₁).Sph := by have := h₁.2; simpa using this
  obtain ⟨A₁, hu₁, hW₁, hX₁⟩ := hC k k' s σ η C tc π hu hns v₀ h₀.1 hs₀
  obtain ⟨A₂, hu₂, hW₂, hX₂⟩ := hC k k' s σ η C tc π hu hns v₁ h₁.1 hs₁
  have hA : A₁ = A₂ := hSM k' A₁ A₂ hu₁ hu₂ ((hW₁.and hW₂).mono fun w h => h.1.trans h.2.symm)
  subst hA
  refine ⟨A₁, hu₁, hW₁, fun v w e' he' => ?_⟩
  by_cases hv : v = v₀
  · subst hv; exact hX₂ _ w e' hne he'
  · exact hX₁ v w e' hv he'

variable [Fact AutomorphicRepresentationsGL.CharCusp]

theorem coreG (hCPS : CPS2) (hPSC : PSC) (hG : Glob) (hE : LocalExponentBounds) (hUW : WeakLiftUnitarity) (hTh : ThetaEx) (hDt : TwistedDatumWellFormed)
    (hNm : InfinityTypeNormComparison) (hDat : Dat) (hCen : Cen) (hNice : Nice) : Core := by
  intro k k' _ _ s σ η C tc π hu hns v₀ hv₀ hs₀
  obtain ⟨w₀, w₀', θ, hw₀, hw₀', hne, hθu, hθi, hθunr, hr₀, hr₀', hθσ⟩ := hTh k k' s σ η C v₀ hv₀
  obtain ⟨d, L, Z, α, hUp⟩ := hDat k k' C.le π hu
  obtain ⟨ωπ, hωu, hωloc, hωI⟩ := hCen k π d hu hUp.1
  have hωU : UH (datumCentralCharacter C.le ωπ θ) := fun a => by
    let _ := (incl C.le).toAlgebra
    show ‖(((ωπ.χ (nmI k a)) * (θ.χ a) ^ (2 : ℤ) : ℂˣ) : ℂ)‖ = 1
    have h1 := hωu (nmI k a)
    have h2 := hθu a
    simp [h1, h2]
  have hωco : ∀ (w : CP k') (z : ℂˣ), ((datumCentralCharacter C.le ωπ θ).co w z : ℂ) = chC (L w 0 + L w 1) (Z w 0 + Z w 1) z := fun w z => by
    have h1 : θ.χ (iC w z) = 1 := hθi w z
    have h3 : (datumCentralCharacter C.le ωπ θ).co w z = (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le ωπ).co w z := by
      rw [co_eq, co_eq]
      show (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le ωπ).χ (iC w z) * (θ.χ (iC w z)) ^ (2 : ℤ) = _
      rw [h1]; simp
    obtain ⟨e1, e2⟩ := sum_of hUp w
    rw [h3, hNm.2 k k' s σ η C tc ωπ _ _ hωI w z, e1, e2]
  set S : Finset (AutomorphicTensorProduct.Pl k') := {w₀, w₀'} with hS
  obtain ⟨φ, hφD, hφ⟩ := hDt k k' s σ η C π θ ωπ S hu hns hθu hωloc hθunr
  obtain ⟨x₀, hN⟩ := hNice k k' s σ η C tc π d L Z α hu hUp hns v₀ w₀ w₀' θ hv₀ hs₀ hw₀ hw₀' hne hθu hθi
    hr₀ hr₀' hθσ φ hφD
  have hrp : IsEmpty (RP k') := ⟨fun w => by
    have := tc.isComplex w.1; exact (InfinitePlace.not_isReal_iff_isComplex.2 this) w.2⟩
  have hW : ∀ w : CP k', ∃ 𝒲, LocW ((datumCentralCharacter C.le ωπ θ).co w) α 𝒲 ∧ ∀ (l : ℤ) (t : ℝ),
      FEk α 𝒲 (chC l (t * I)) (chC (-l) (-(t * I))) (archimedeanGammaGL2 L Z w l t) := fun w =>
    hPSC (L w 0) (L w 1) (Z w 0) (Z w 1) α ((datumCentralCharacter C.le ωπ θ).co w) (hUp.2.2.2.1 w 0) (hUp.2.2.2.1 w 1) hUp.2.2.1 (hωco w)
  choose 𝒲C h𝒲C using hW
  obtain ⟨A, -, hA⟩ := hCPS k' S φ (datumCentralCharacter C.le ωπ θ) α x₀ (fun _ => ∅) 𝒲C (fun _ _ _ _ => 1) (archimedeanGammaGL2 L Z)
    ⟨w₀, by simp [hS]⟩ hUp.2.1 hUp.2.2.1 hωU hφ (fun w => (hrp.false w).elim) h𝒲C hN
  obtain ⟨hA1, hA2, hA3⟩ := out_step hG hE hUW C (fun _ _ _ _ a b => isSplitCompletionIso_unique b a) (splFd k k' C.le) hu hns (θ := θ)
    (S := S) (A := A) fun w hw => by rw [(hA w hw).1, hφD]
  exact ⟨_, hA1, hA2, fun v w e' hv he' => hA3 v w e' (fun w' hw' => by
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl
    · rw [hw₀]; exact Ne.symm hv
    · rw [hw₀']; exact Ne.symm hv) he'⟩
end GT.H
