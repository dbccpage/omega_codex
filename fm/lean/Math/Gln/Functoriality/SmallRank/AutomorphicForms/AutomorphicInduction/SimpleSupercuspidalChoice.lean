import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplittingCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
open NumberField Filter
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
namespace SimpleSupercuspidalChoice
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem splitIn_cv' [IsCMField k] [IsCMField k'] (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : SplitIn h (cv v) ↔ SplitIn h v := by
  have e : {w | und h w = cv v} = cv '' {w | und h w = v} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hw; exact ⟨cv w, by rw [placeBelow_conjPlace, hw, conjPlace_conjPlace₂], conjPlace_conjPlace₂ w⟩
    · rintro ⟨w', hw', rfl⟩; rw [placeBelow_conjPlace, hw']
  unfold SplitIn
  rw [e, Set.ncard_image_of_injective _ (Function.LeftInverse.injective conjPlace_conjPlace₂)]
theorem exists_cuspidal_class_of_simpleSupercuspidalType (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (K : Fld) [NumberField K] (w : AutomorphicTensorProduct.Pl K) {N : ℕ} (hN : 0 < N) :
    ∃ (t : SimpleTraceFormula.SimpleSupercuspidalType w N) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)) (l : ℂ), ρ.Good ∧ t.In ρ l ∧
      Cu (cl (x := ptV K w) ρ) ∧ dm (cl (x := ptV K w) ρ) = N := by
  obtain ⟨⟨t⟩, h⟩ := hS K w N (SimpleTraceFormula.SpectralComparison.mv N w) hN
  obtain ⟨ρ, hg, hin, -⟩ := (h t).1 1 one_ne_zero
  obtain ⟨-, hsc, -⟩ := ((h t).2.2 ρ hg).2 1 hin
  exact ⟨t, ρ, 1, hg, hin, ⟨N, ρ, hsc, rfl⟩, (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K w) hg).trans (Fintype.card_fin N)⟩
end SimpleSupercuspidalChoice
open SimpleSupercuspidalChoice
theorem typeSelection_of_simpleSupercuspidalProperties (hG : Glob) (hSS : SimpleTraceFormula.SimpleSupercuspidalProperties) : TypeSelectionAvoidingSplit := by
  intro k k' _ _ d s σ η C hd _ _ _ _ _ _ b X hu hyp
  have P := AutomorphicTensorProduct.places
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := hG k' b.rk b.f (Classical.arbitrary _) b.2
  have hfin : {w | ¬ (b.f.loc w).Sph}.Finite := Filter.eventually_cofinite.1 hev
  set B : Finset (AutomorphicTensorProduct.Pl k) := (hfin.toFinset.image (und C.le)).filter fun u => ¬ SplitIn C.le u with hB
  have hBsp : ∀ u ∈ B, ¬ SplitIn C.le u ∧ Split u := by
    intro u hu'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
    refine ⟨h2, ?_⟩
    obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton P C hd _).1 h2
    have : w = w' := Finset.mem_singleton.1 (hw' ▸ mem_placesOver₆.2 rfl)
    subst this
    exact (hyp _ w hw').resolve_right (by simpa using hw)
  obtain ⟨u₁, ⟨hu₁s, hu₁c⟩, hu₁X⟩ := (splInf2 C).exists_notMem_finset (X ∪ X.image cv)
  have hu₁X' : u₁ ∉ X ∧ cv u₁ ∉ X := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hu₁X
    exact ⟨hu₁X.1, fun h => hu₁X.2 _ h (conjPlace_conjPlace₂ _)⟩
  set Sk : Finset (AutomorphicTensorProduct.Pl k) := insert u₁ (insert (cv u₁) (B ∪ B.image cv)) with hSk
  have memSk : ∀ u, u ∈ Sk ↔ u = u₁ ∨ u = cv u₁ ∨ u ∈ B ∨ cv u ∈ B := fun u => by
    simp only [hSk, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | h | h | ⟨v, hv, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (by rwa [conjPlace_conjPlace₂])))
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨cv u, h, conjPlace_conjPlace₂ u⟩))
  have hnc : ∀ v ∈ Sk, cv v ≠ v := by
    intro v hv
    rcases (memSk v).1 hv with rfl | rfl | h | h
    · exact hu₁c
    · rw [conjPlace_conjPlace₂]; exact fun e => hu₁c e.symm
    · exact (hBsp v h).2
    · have := (hBsp _ h).2
      intro e; rw [e] at this; exact this e
  obtain ⟨Y, hYS, hYp, hYc⟩ := pick_pairs cv conjPlace_conjPlace₂ Sk hnc
  have huOneMem : u₁ ∈ Sk := (memSk _).2 (Or.inl rfl)
  obtain ⟨u₀, hu₀Y, hu₀s, hu₀X, hu₀cX, hu₀01⟩ : ∃ u₀ ∈ Y, SplitIn C.le u₀ ∧ u₀ ∉ X ∧ cv u₀ ∉ X ∧ (u₀ = u₁ ∨ u₀ = cv u₁) := by
    rcases hYc u₁ huOneMem with h | h
    · exact ⟨u₁, h, hu₁s, hu₁X'.1, hu₁X'.2, Or.inl rfl⟩
    · exact ⟨cv u₁, h, (splitIn_cv' C.le _).2 hu₁s, hu₁X'.2, by rw [conjPlace_conjPlace₂]; exact hu₁X'.1, Or.inr rfl⟩
  obtain ⟨pr, hpr, hprime⟩ := Nat.exists_infinite_primes (2 * (d * b.rk) + 3)
  obtain ⟨m, hm⟩ : ∃ m, pr = 2 * m + 1 := by
    rcases hprime.eq_two_or_odd' with h | ⟨m, h⟩
    · omega
    · exact ⟨m, h⟩
  have hN : 0 < 2 * m + 1 := Nat.succ_pos _
  obtain ⟨t, ρ₀, l₀, hg, hin, hcu, hdm⟩ := exists_cuspidal_class_of_simpleSupercuspidalType hSS k u₀ hN
  have hex : ∀ w : AutomorphicTensorProduct.Pl k, ∃ a : Cl (ptV k w), Cu a ∧ dm a = 2 * m + 1 := fun w => by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := exists_cuspidal_class_of_simpleSupercuspidalType hSS k w hN
    exact ⟨_, h1, h2⟩
  let τ0f : ∀ w : AutomorphicTensorProduct.Pl k, Cl (ptV k w) := Function.update (fun w => (hex w).choose) u₀ (cl (x := ptV k u₀) ρ₀)
  have hτ : ∀ w, Cu (τ0f w) ∧ dm (τ0f w) = 2 * m + 1 := by
    intro w
    by_cases h : w = u₀
    · subst h; simp only [τ0f, Function.update_self]; exact ⟨hcu, hdm⟩
    · simp only [τ0f, Function.update_of_ne h]
      exact (hex w).choose_spec
  let T : Types k (2 * m + 1) := { S1 := Y, ne := ⟨u₀, hu₀Y⟩, sp := hYp, τ0 := τ0f, cu := fun w _ => hτ w }
  have hTS : ∀ v, v ∈ T.S ↔ v ∈ Sk := by
    intro v
    simp only [Types.S, T, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact hYS h
      · have h2 := hYS hy
        refine (memSk _).2 ?_
        rcases (memSk y).1 h2 with rfl | rfl | h | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (conjPlace_conjPlace₂ _)
        · exact Or.inr (Or.inr (Or.inr (by rwa [conjPlace_conjPlace₂])))
        · exact Or.inr (Or.inr (Or.inl h))
    · intro h
      rcases hYc v h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, h, conjPlace_conjPlace₂ v⟩
  refine ⟨m, T, u₀, t, ρ₀, l₀, ⟨hm ▸ hprime, Nat.mul_pos hd.pos b.2, ?_, hu₀Y, hu₀s, hg, hin, ?_, ?_, ?_⟩, hu₀X, hu₀cX⟩
  · omega
  · simp only [T, τ0f, Function.update_self]
  · intro v hv hs
    rcases (memSk v).1 ((hTS v).1 hv) with rfl | rfl | h | h
    · rcases hu₀01 with e | e
      · exact Or.inl e.symm
      · exact Or.inr (by rw [e, conjPlace_conjPlace₂])
    · rcases hu₀01 with e | e
      · exact Or.inr (by rw [e])
      · exact Or.inl e.symm
    · exact absurd hs (hBsp v h).1
    · exact absurd ((splitIn_cv' C.le _).2 hs) (hBsp _ h).1
  · intro v hv
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hns, hsp⟩ := hc
    push Not at hsp
    obtain ⟨w, hw, hnsph⟩ := hsp
    apply hv
    refine (hTS v).2 ((memSk v).2 (Or.inr (Or.inr (Or.inl ?_))))
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w, by simpa using hnsph, mem_placesOver₆.1 hw⟩, hns⟩
end Ai
end BaseChangeAndInduction
