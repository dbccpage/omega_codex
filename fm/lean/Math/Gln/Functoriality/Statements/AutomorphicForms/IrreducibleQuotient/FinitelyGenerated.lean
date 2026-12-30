import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.ForMathlib.Compatibility.MemLp
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem stable_bot₄ : IsAdelicLieCompactSubmodule (⊥ : Submodule ℂ (Fa K n)) := fun φ hφ => by
  obtain rfl := (Submodule.mem_bot ℂ).1 hφ
  have e : ∀ {H : Type} [Group H] {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* H) X,
      AutomorphicRepresentationsGL.lieDerivativeAlong j X (0 : H → ℂ) = 0 := fun j X => funext fun g => by simp [AutomorphicRepresentationsGL.lieDerivativeAlong]
  refine ⟨⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩, fun k _ => ?_, fun h => ?_⟩
  · rw [e]; exact Submodule.zero_mem _
  · rw [e]; exact Submodule.zero_mem _
  · rw [e]; exact Submodule.zero_mem _
  · exact (Submodule.mem_bot ℂ).2 rfl
  · exact (Submodule.mem_bot ℂ).2 rfl
theorem stable_sSup_of_directedOn {c : Set (Submodule ℂ (Fa K n))} (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c)
    (h : ∀ U ∈ c, IsAdelicLieCompactSubmodule U) : IsAdelicLieCompactSubmodule (sSup c) := fun φ hφ => by
  obtain ⟨U, hU, hφU⟩ := (Submodule.mem_sSup_of_directed hne hd).1 hφ
  obtain ⟨⟨a1, a2⟩, b, d⟩ := h U hU φ hφU
  have l : ∀ x ∈ U, x ∈ sSup c := fun x hx => le_sSup hU hx
  exact ⟨⟨fun w X => l _ (a1 w X), fun w => ⟨fun X => l _ ((a2 w).1 X), fun X => l _ ((a2 w).2 X)⟩⟩,
    fun k hk => l _ (b k hk), fun g => l _ (d g)⟩
theorem irr_of_gen {M W : Submodule ℂ (Fa K n)} (hM : IsAdelicLieCompactSubmodule M) (hW : W.FG) (hWM : W ≤ M) (hne : M ≠ ⊥)
    (hgen : ∀ V, IsAdelicLieCompactSubmodule V → V ≤ M → W ≤ V → V = M) : ∃ V₀, IsIrreducibleAdelicSubquotient V₀ M := by
  classical
  let s : Set (Submodule ℂ (Fa K n)) := {V | IsAdelicLieCompactSubmodule V ∧ V ≤ M ∧ ¬ W ≤ V}
  have h0 : (⊥ : Submodule ℂ (Fa K n)) ∈ s :=
    ⟨stable_bot₄, bot_le, fun h => hne (hgen ⊥ stable_bot₄ bot_le h).symm⟩
  obtain ⟨V₀, -, hmax⟩ := zorn_le_nonempty₀ s (fun c hcs hc y hy => by
    refine ⟨sSup c, ⟨stable_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn fun U hU => (hcs hU).1,
      sSup_le fun U hU => (hcs hU).2.1, fun hle => ?_⟩, fun z hz => le_sSup hz⟩
    obtain ⟨x, hx, hWx⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le (α := Submodule ℂ (Fa K n)) W).1
      ((Submodule.fg_iff_compact W).1 hW) c ⟨y, hy⟩ hc.directedOn hle
    exact (hcs hx).2.2 hWx) ⊥ h0
  obtain ⟨h1, h2, h3⟩ := hmax.1
  refine ⟨V₀, h1, hM, lt_of_le_of_ne h2 fun e => h3 (e ▸ hWM), fun U hU hle hUM => ?_⟩
  by_cases hWU : W ≤ U
  · exact Or.inr (hgen U hU hUM hWU)
  · exact Or.inl (le_antisymm (hmax.2 ⟨hU, hUM, hWU⟩ hle) hle)
theorem gen_of_step {X ι : Type} (M V : Set X) (Ty : ι → Set X) (hfin : ∀ f ∈ M, {u | f ∉ Ty u}.Finite)
    (hW : ∀ f ∈ M, (∀ u, f ∈ Ty u) → f ∈ V)
    (step : ∀ f ∈ M, ∀ u, f ∉ Ty u → (∀ φ ∈ M, φ ∈ Ty u → (∀ u', f ∈ Ty u' → φ ∈ Ty u') → φ ∈ V) → f ∈ V) :
    ∀ f ∈ M, f ∈ V := by
  classical
  have key : ∀ N (s : Finset ι), s.card ≤ N → ∀ f ∈ M, (∀ u, f ∉ Ty u → u ∈ s) → f ∈ V := by
    intro N
    induction N with
    | zero =>
      intro s hs f hf hsf
      have e : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
      exact hW f hf fun u => by_contra fun h => by simpa [e] using hsf u h
    | succ N ih =>
      intro s hs f hf hsf
      by_cases h : ∀ u, f ∈ Ty u
      · exact hW f hf h
      push Not at h
      obtain ⟨u, hu⟩ := h
      refine step f hf u hu fun φ hφ hTu hrest => ih (s.erase u) ?_ φ hφ fun u' hu' => ?_
      · rw [Finset.card_erase_of_mem (hsf u hu)]; omega
      · refine Finset.mem_erase.2 ⟨fun e => hu' (by subst e; exact hTu), hsf u' fun h => hu' (hrest u' h)⟩
  intro f hf
  exact key _ (hfin f hf).toFinset le_rfl f hf fun u h => (Set.Finite.mem_toFinset _).2 h
end InducedModule.TypeSpaceFiniteDim
