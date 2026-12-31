import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Gln.Functoriality.Statements.RealGroups.StandardModules.ParabolicGenerators
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.StableSubspacesSchur
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P InducedModule.ArchimedeanSimplicity
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem isGK_of_le_of_opsP_stable {P U : Submodule ℂ (GLFunction n 𝕜)} (hP : IsGK P) (le : U ≤ P) (h : ∀ a ∈ gkOperators P, ∀ x ∈ U, a x ∈ U) :
    IsGK U := fun f hf => by
  refine ⟨(hP f (le hf)).1, (hP f (le hf)).2.1, fun k hk => h (Loc.rtL k) (.inl ⟨k, hk, fun _ => rfl⟩) f hf, fun X => ?_⟩
  obtain ⟨a, ha⟩ := exists_linearMap_eq_leftDeriv (V := P) (fun f hf => (hP f hf).1) X
  have t := h a (.inr ⟨X, ha⟩) f hf
  rw [ha f (le hf)] at t
  exact t
theorem ops_stab {P U : Submodule ℂ (GLFunction n 𝕜)} (hU : IsGK U) (le : U ≤ P) : ∀ a ∈ gkOperators P, ∀ x ∈ U, a x ∈ U := by
  rintro a (⟨k, hk, e⟩ | ⟨X, e⟩) x hx
  · rw [e]; exact (hU x hx).2.2.1 k hk
  · rw [e x (le hx)]; exact (hU x hx).2.2.2 X
theorem elementaryGKOperators_subset {P : Submodule ℂ (GLFunction n 𝕜)} : elementaryGKOperators P ⊆ gkOperators P := by
  rintro a (⟨k, hk, rfl⟩ | ⟨s, t, z, e⟩)
  · exact .inl ⟨k, hk, fun _ => rfl⟩
  · exact .inr ⟨_, e⟩
theorem irr_of_simp {χ : Fin n → 𝕜 → ℂ} {P : Submodule ℂ (GLFunction n 𝕜)} (le : P ≤ PrincipalSeriesSubmodule₂ χ) (hP : IsGK P) (s : InducedModule.Simp P) : IsIrreducibleAdmissibleLieKModule P :=
  InducedModule.ArchimedeanIrreducibilityStep.irr_quo (Φ := LinearMap.id) le hP hP (fun f hf => ⟨hf, fun _ _ => rfl, fun X g => hasDerivAt_lD_of_smoothG (hP f hf).1 X g⟩)
    (fun y hy => ⟨y, hy, rfl⟩) s
theorem isSimpleUnderOperators_gkOperators {P : Submodule ℂ (GLFunction n 𝕜)} (hP : IsGK P) (h : IsIrreducibleAdmissibleLieKModule P) : IsSimpleUnderOperators P (gkOperators P) := by
  obtain ⟨ne, st, si, sc⟩ := isSimpleUnderOperators_of_irrGK h
  exact ⟨ne, ops_stab hP le_rfl, fun U le s => si U le fun a ha x hx => s a (elementaryGKOperators_subset ha) x hx,
    fun T hT => sc T fun x hx => ⟨(hT x hx).1, fun a ha => (hT x hx).2 a (elementaryGKOperators_subset ha)⟩⟩
theorem isGK_bot : IsGK (⊥ : Submodule ℂ (GLFunction n 𝕜)) := fun f hf => by
  obtain rfl : f = 0 := hf
  have d : ∀ X, lieDerivativeAlong (MonoidHom.id _) X (0 : GLFunction n 𝕜) = 0 := fun X => funext fun g => by simp [lieDerivativeAlong]
  refine ⟨⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩, ?_, fun k hk => ?_, fun X => ?_⟩
  · have : (fun k => rt k (0 : GLFunction n 𝕜)) '' ((UnitaryMaximalCompact 𝕜 (Fin n) : Subgroup _) : Set _) ⊆ {0} := by
      rintro _ ⟨k, _, rfl⟩; rfl
    exact FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton _).subset this)
  · change rt k (0 : GLFunction n 𝕜) ∈ _
    exact Submodule.zero_mem _ 
  · rw [d]; exact Submodule.zero_mem _
theorem isGK_sup_of_le {P N M : Submodule ℂ (GLFunction n 𝕜)} (hP : IsGK P) (hN : IsGK N) (hM : IsGK M) (l : N ⊔ M ≤ P) : IsGK (N ⊔ M) :=
  fun f hf => by
  refine ⟨(hP f (l hf)).1, (hP f (l hf)).2.1, ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hf
  refine ⟨fun k hk => ?_, fun X => ?_⟩
  · exact Submodule.add_mem_sup ((hN x hx).2.2.1 k hk) ((hM y hy).2.2.1 k hk)
  · have e : lieDerivativeAlong (MonoidHom.id _) X (x + y) = lieDerivativeAlong (MonoidHom.id _) X x + lieDerivativeAlong (MonoidHom.id _) X y := funext fun g =>
      lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (hN x hx).1 X g).add (hasDerivAt_lD_of_smoothG (hM y hy).1 X g))
    rw [e]
    exact Submodule.add_mem_sup ((hN x hx).2.2.2 X) ((hM y hy).2.2.2 X)
theorem umax_of_pair {P : Submodule ℂ (GLFunction n 𝕜)} (gP : IsGK P) (fg : IsFinitelyGeneratedGK P) (ne : P ≠ ⊥) (up : IsSumIrreducibleGK P) : HasUniqueMaximalSubmodule P := by
  obtain ⟨U, UP, fU, -, gen⟩ := fg
  let S : Set (Submodule ℂ (GLFunction n 𝕜)) := {N | N < P ∧ IsGK N}
  have dir : DirectedOn (· ≤ ·) S := fun a ha b hb =>
    ⟨a ⊔ b, ⟨lt_of_le_of_ne (sup_le ha.1.le hb.1.le) fun e => (up a ha.1.le b hb.1.le ha.2 hb.2 e).elim ha.1.ne hb.1.ne,
      isGK_sup_of_le gP ha.2 hb.2 (sup_le ha.1.le hb.1.le)⟩, le_sup_left, le_sup_right⟩
  have nS : S.Nonempty := ⟨⊥, bot_lt_iff_ne_bot.2 ne, isGK_bot⟩
  have gR : IsGK (sSup S) := fun f hf => by
    obtain ⟨N, hN, hf⟩ := (Submodule.mem_sSup_of_directed nS dir).1 hf
    have t := hN.2 f hf
    exact ⟨t.1, t.2.1, fun k hk => (le_sSup hN : N ≤ sSup S) (t.2.2.1 k hk), fun X => (le_sSup hN : N ≤ sSup S) (t.2.2.2 X)⟩
  have RP : sSup S ≤ P := sSup_le fun N h => h.1.le
  refine ⟨sSup S, lt_of_le_of_ne RP fun e => ?_, gR, fun N h g => le_sSup ⟨h, g⟩⟩
  have cU : IsCompactElement U := (Submodule.fg_iff_compact U).1 (Module.Finite.iff_fg.1 fU)
  obtain ⟨N, hN, hU⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le (Submodule ℂ (GLFunction n 𝕜)) U).1 cU S nS dir (UP.trans e.ge)
  exact hN.1.ne (gen N hN.1.le hN.2 hU)
end InducedModule.StableSubspacesSchur
namespace InducedModule
theorem umO : UmO := fun 𝕜 _ n χ P le gP => by
  refine ⟨fun ⟨R, lt, gR, mx⟩ => ⟨StableSubspacesSchur.ops_stab gP le_rfl, R, lt, fun U hU s => mx U hU (StableSubspacesSchur.isGK_of_le_of_opsP_stable gP hU.le s)⟩,
    fun s => ⟨StableSubspacesSchur.isSimpleUnderOperators_gkOperators gP (StableSubspacesSchur.irr_of_simp le gP s), ⊥, bot_lt_iff_ne_bot.2 s.1, fun f hf => ?_, fun N hN g => ?_⟩,
    fun ⟨R, lt, gR, mx⟩ N₁ l₁ N₂ l₂ g₁ g₂ e => ?_, fun fg ne up => StableSubspacesSchur.umax_of_pair gP fg ne up⟩
  · exact StableSubspacesSchur.isGK_bot f hf
  · exact ((s.2 N hN.le g).resolve_right hN.ne).le
  · by_contra c
    push Not at c
    have : N₁ ⊔ N₂ ≤ R := sup_le (mx _ (lt_of_le_of_ne l₁ c.1) g₁) (mx _ (lt_of_le_of_ne l₂ c.2) g₂)
    exact (lt.trans_le' (e ▸ this)).false
end InducedModule
