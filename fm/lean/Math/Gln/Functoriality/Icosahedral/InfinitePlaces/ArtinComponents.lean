import Gln.Functoriality.Icosahedral.InfinitePlaces.BrauerFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IcosahedralArtin.ArtinArchimedeanExactness.ArtinComponents
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open IcosahedralArtin.ArtinArchimedeanExactness.PairParameters IcosahedralArtin.ArtinArchimedeanExactness.BrauerFamily
theorem character_one_eq_dim {k : Fld} {N : ℕ} (ρ : Gal k →* Mat N ℂ) : WeilDeligneTheory.ch ρ 1 = N := by
  have := subgroupExtendByZero_of_mem₂ (fun g : Gal k => (ρ g).trace) (one_mem (Gal k))
  rw [WeilDeligneTheory.ch, this]
  have e : (⟨1, one_mem _⟩ : Gal k) = 1 := rfl
  rw [e, map_one, Matrix.trace_one]; simp
theorem character_mem_eq_trace {k : Fld} {N : ℕ} (ρ : Gal k →* Mat N ℂ) (c : Gal k) : WeilDeligneTheory.ch ρ c = (ρ c).trace :=
  subgroupExtendByZero_of_mem₂ (fun g : Gal k => (ρ g).trace) c.2
end IcosahedralArtin.ArtinArchimedeanExactness.ArtinComponents
namespace IcosahedralArtin.ArtinArchimedeanExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open IcosahedralArtin.ArtinArchimedeanExactness.PairParameters IcosahedralArtin.ArtinArchimedeanExactness.BrauerFamily IcosahedralArtin.ArtinArchimedeanExactness.ArtinComponents
theorem infArt (h : GammaFactorExactness) (h5 : W5) (hb : BrG) (hm : InducedCharacterValues) (he : ArtinEulerFactors) : ArtinInfiniteComponents := by
  intro k _ N ρ A hF hM
  obtain ⟨J, _, m, K, _, χ, hK, hch⟩ := hb k N ρ hF
  have le : ∀ i, k ≤ K i := fun i => (hK i).1
  have fl : ∀ i, SolubleTowers.HasFiniteLevel₅ (χ i) := fun i => (hK i).2
  have hc : ∀ i, Continuous (χ i) := fun i => by
    obtain ⟨L, hL, hl⟩ := fl i
    exact cont_fin hL hl
  choose η ha hfo using fun i => (SolubleTowers.art (K i)).1 (χ i) (fl i)
  have hr : ∀ i, ∃ r : ℕ, 0 < r ∧ ∀ x, (η i).χ x ^ r = 1 := fun i => by
    obtain ⟨r, r0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hfo i)
    exact ⟨r, r0, fun x => by simpa using DFunLike.congr_fun e x⟩
  choose r r0 hr using hr
  have u : ∀ i, (η i).cusp.Unitary := fun i => (Hecke.unitary_iff _).2 (SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity SolubleTowers.art (fl i) (ha i))
  have hp : ∀ i w, ∀ y : ℝˣ, 0 < (y : ℝ) → (η i).re w y = 1 := fun i w => ((ha i).re ClassFieldsTheory.classFieldTheory_of_reciprocity (hc i) w).2
  obtain ⟨G1, G2⟩ := parameters_of_brauer_family h h5 A hM.1 m K le η u
    (he k (WeilDeligneTheory.ch ρ) A hM J m K le χ η (fun i => ⟨fl i, ha i⟩) hch)
  have M := fun i => hm k (K i) (le i) (χ i)
  have hN : ∀ τ : k →+* ℂ, ∑ i, (m i : ℂ) * ((Finset.univ.filter fun t : K i →+* ℂ => t.comp (incl (le i)) = τ).card : ℂ) = N := fun τ => by
    rw [← character_one_eq_dim ρ, hch 1 (one_mem _)]
    exact Finset.sum_congr rfl fun i _ => by rw [(M i).1 τ]
  refine ⟨fun w c hcw => ?_, fun w => ?_⟩
  · choose a b hab hs hd using fun i => realParameterAt_heckePair h5 (le i) (η i) (u i) (r0 i) (hr i) (hp i) w
    obtain ⟨x, y, e, hx, hy⟩ := G1 w a b hab
    have cx : (x : ℂ) = ∑ i, (m i : ℂ) * (a i : ℂ) := by
      have := congrArg (Int.cast : ℤ → ℂ) hx
      push_cast at this; exact this
    have cy : (y : ℂ) = ∑ i, (m i : ℂ) * (b i : ℂ) := by
      have := congrArg (Int.cast : ℤ → ℂ) hy
      push_cast at this; exact this
    refine ⟨x, y, ?_, ?_, e⟩
    · have : ((x + y : ℕ) : ℂ) = N := by
        rw [← hN w.1.embedding]
        push_cast
        rw [cx, cy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(M i).2.1 w, ← hs i, ← mul_add]
        push_cast; rfl
      exact_mod_cast this
    · choose cw hcw' using fun i => (M i).2.2.1
      rw [← character_mem_eq_trace ρ c, hch c c.2, cx, cy, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, hd i, (M i).2.2.2 w c (cw i) hcw (hcw' i)]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [((ha i).re ClassFieldsTheory.classFieldTheory_of_reciprocity (hc i) v).1 (cw i v) (hcw' i v)]
  · have hd := fun i => complexParameterAt_heckePair (le i) (η i) (u i) (r0 i) (hr i) w
    obtain ⟨x, e, hx⟩ := G2 w _ hd
    have cx : (x : ℂ) = N := by
      rw [← hN w.1.embedding]
      have := congrArg (Int.cast : ℤ → ℂ) hx
      push_cast at this; exact this
    have : x = N := by exact_mod_cast cx
    rw [← this]; exact e
end IcosahedralArtin.ArtinArchimedeanExactness
end
