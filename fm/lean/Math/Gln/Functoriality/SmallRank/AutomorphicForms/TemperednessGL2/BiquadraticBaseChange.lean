import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.LocalMatching
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum TotallyRealFunctoriality CM TotallyRealFunctoriality.TemperednessDescent
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {F : Fld} [NumberField F]
theorem ram_ne {k k' : Fld} [NumberField k] [NumberField k'] {s σ η} (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k}
    (h : ¬ η.Unr v) (z : ℂ) : lch η v ≠ nu (ptV k v) z := fun e =>
  h ((TotallyRealFunctoriality.V4.unr_iff C v).2 ((BaseChangeAndInduction.CharacterPairLocalMatching.unr_eta_iff AutomorphicTensorProduct.places C v).1 ⟨z, e⟩))
theorem lift2 (I : AutomorphicTensorProduct.In) (hv : TotallyRealFunctoriality.V4) (hb : QuadraticBaseChangeGL2Exists) (tr : IsTotallyRealOrCM₂ F) (π : Cusp F (Fin 2)) (u : π.Unitary)
    (B : Finset (AutomorphicTensorProduct.Pl F)) (hB : ∀ v, ¬ (π.loc v).Sph → v ∈ B) :
    ∃ (Q : QuadraticTowerSquare F) (π₀ : Cusp Q.E (Fin 2)) (A' : Isob Q.k), Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂ ∧ π₀.Unitary ∧
      WBC Q.C₁.le {cf π two_pos} {cf π₀ two_pos} ∧ IsExactAtSplitPlaces Q.C₁.le {cf π two_pos} {cf π₀ two_pos} ∧
      AutomorphicTensorProduct.Unit A' ∧ WBC Q.C₂.le {cf π₀ two_pos} A' ∧ IsExactAtSplitPlaces Q.C₂.le {cf π₀ two_pos} A' := by
  obtain ⟨Q, sp, pr⟩ := hv F B tr
  obtain ⟨p₁, hp, -, -, h1, -⟩ := pr.2.2
  obtain ⟨A₀, U₀, W₀, X₀⟩ := hb F Q.E _ _ _ Q.C₁ inferInstance π u fun v hv => by
    by_contra c
    exact hv (sp v (hB v c)).1
  obtain ⟨π₀, rfl⟩ := baseChange_eq_singleton_of_ramified I.p1 I.glob I.exp I.wops Q.C₁ u U₀ W₀
    (by by_contra c; exact hp (hB _ c)) (ram_ne Q.C₁ h1)
  have hu₀ : π₀.Unitary := U₀ _ (Multiset.mem_singleton_self _)
  have hs₀ : ∀ w, ¬ SplitIn Q.C₂.le w → (π₀.loc w).Sph := fun w h =>
    sph_lift I.glob I.exp I.locN AutomorphicTensorProduct.places Q.C₁ u hu₀ W₀ X₀ w (by
      by_contra c
      exact h ((sp _ (hB _ c)).2.1 w rfl))
  obtain ⟨A', U', W', X'⟩ := hb Q.E Q.k _ _ _ Q.C₂ inferInstance π₀ hu₀ hs₀
  exact ⟨Q, π₀, A', sp, pr, hu₀, W₀, X₀, U', W', X'⟩
theorem top2 (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hv : TotallyRealFunctoriality.V4) (hb : QuadraticBaseChangeGL2Exists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hi : TotallyRealFunctoriality.InfinitesimalCharInSquare) (hf : TensorProductLocalParameters.T4f) (ht : TensorProductLocalParameters.T4i)
    (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (hd : TensorProductLocalParameters.Del 5) (tr : IsTotallyRealOrCM₂ F) (π : Cusp F (Fin 2)) (hn : 0 < 2) (u : π.Unitary) :
    TotallyRealAndCMFunctoriality.Tempered (⟨⟨2, π⟩, hn, u⟩ : UC F) := by
  have fr : {v | ¬ (π.loc v).Sph}.Finite := by
    refine (Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev I {cf π two_pos})).subset fun v hv c => hv ?_
    exact c _ (Multiset.mem_singleton_self _)
  have L : ∀ B : Finset (AutomorphicTensorProduct.Pl F), fr.toFinset ⊆ B → ∃ (Q : QuadraticTowerSquare F) (π₀ : Cusp Q.E (Fin 2)) (A' : Isob Q.k),
      Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂ ∧ WBC Q.le {cf π two_pos} A' ∧ AutomorphicTensorProduct.Unit A' ∧
      IsExactAtSplitPlaces Q.C₁.le {cf π two_pos} {cf π₀ two_pos} ∧ IsExactAtSplitPlaces Q.C₂.le {cf π₀ two_pos} A' ∧
      (∀ σ ∈ A', ∀ x, TensorProductLocalParameters.TpF σ x) ∧ ∀ σ ∈ A', ∀ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.2.re = 0 := fun B hB => by
    obtain ⟨Q, π₀, A', sp, pr, -, W₀, X₀, U', W', X'⟩ := lift2 I hv hb tr π u B fun v c => hB (fr.mem_toFinset.2 c)
    have d : ∀ σ ∈ A', ∀ᶠ x in cofinite, TensorProductLocalParameters.TpS σ x := fun σ hσ => hd Q.k Q.base σ (U' σ hσ) (.inl (by
      have r : σ.rk ≤ rank A' := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk hσ)
      rw [rank_eq_of_weakBaseChange I.glob W'] at r
      have e : rank ({cf π₀ two_pos} : Isob Q.E) = 2 := by simp [rank]
      omega))
    exact ⟨Q, π₀, A', sp, pr, weakBaseChange_trans₃ W₀ W', U', X₀, X', fun σ hσ => hf Q.k Q.base σ (U' σ hσ) (d σ hσ),
      fun σ hσ => ht Q.k Q.base σ (U' σ hσ) (d σ hσ)⟩
  obtain ⟨Q, π₀, A', -, pr, W, U', -, -, -, ti⟩ := L _ (Finset.Subset.refl _)
  have un : (cf π two_pos).f.Unitary := u
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · obtain ⟨Q, π₀, A', sp, -, -, -, X₀, X', tf, -⟩ := L (fr.toFinset ∪ {v}) Finset.subset_union_left
    obtain ⟨s1, s2, -⟩ := sp v (Finset.mem_union_right _ (Finset.mem_singleton_self v))
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C₁.le v
    obtain ⟨e1, he1⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₁ Nat.prime_two hw s1
    obtain ⟨x, hx⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C₂.le w
    obtain ⟨e2, he2⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₂ Nat.prime_two hx (s2 w hw)
    have t₀ := tempered_of_exactBaseChange I.glob AutomorphicTensorProduct.segment_first_statement_holds he2 (cf π₀ two_pos) X' fun σ hσ => tf σ hσ x
    have t := tempered_of_exactBaseChange I.glob AutomorphicTensorProduct.segment_first_statement_holds he1 (cf π two_pos) X₀ fun σ hσ => by
      rw [Multiset.mem_singleton.1 hσ]
      exact t₀
    exact ((hs S).2 F (cf π two_pos) v un).2.1.1 t
  · rcases tr with tr | tr
    · have := tr
      exact parR_snd_eq_zero_of_WBC hi hm Q (cf π two_pos) un U' W ti w
    · exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
  · rcases tr with tr | tr
    · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)
    · have := tr
      exact parC_snd_re_eq_zero_of_WBC I hm Q (unitary_of_sq_eq_one fun a => (pr.1 a).1) (unitary_of_sq_eq_one fun a => (pr.1 a).2) (cf π two_pos) un U' W ti w
theorem asmTop : AsmTop := by
  intro I S hv hb hs hi hf ht hm hd F _ π tr h
  obtain ⟨⟨n, π₂⟩, hn, u⟩ := π
  obtain rfl : n = 2 := h
  exact top2 I S hv hb hs hi hf ht hm hd tr π₂ hn u
end GT.H
