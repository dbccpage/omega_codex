import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.FinitelyGenerated
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.QuotientComposition
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.AnalyticComparison
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CellExtension
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LocalUniqueMaximal
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E RankinSelbergTheory.UnitaryExponents InducedModule.PrincipalSeriesFinGen InducedModule.QuotientMapComposite
variable {n : ℕ}
theorem isGK_bot {𝕜 : Type} [RCLike 𝕜] : IsGK (⊥ : Submodule ℂ (GLFunction n 𝕜)) := fun f hf => by
  obtain rfl := (Submodule.mem_bot ℂ).1 hf
  exact ⟨smoothG_const 0, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ⊥ fun _ _ => rfl, fun _ _ => (Submodule.mem_bot ℂ).2 rfl,
    fun X => (Submodule.mem_bot ℂ).2 (funext fun g => by simp [lieDerivativeAlong])⟩
theorem isGK_sSup {𝕜 : Type} [RCLike 𝕜] {P : Submodule ℂ (GLFunction n 𝕜)} (hP : IsGK P) {S : Set (Submodule ℂ (GLFunction n 𝕜))}
    (hS : ∀ N ∈ S, N ≤ P ∧ IsGK N) : IsGK (sSup S) := by
  intro f hf
  have le : sSup S ≤ P := sSup_le fun N hN => (hS N hN).1
  have mm : ∀ {N}, N ∈ S → ∀ {x}, x ∈ N → x ∈ sSup S := fun hN _ hx => (le_sSup hN : _ ≤ sSup S) hx
  obtain ⟨a, b, -, -⟩ := hP f (le hf)
  have key : ∀ x ∈ sSup S, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), rt k x ∈ sSup S) ∧ ∀ X, lieDerivativeAlong (.id _) X x ∈ sSup S := fun x hx => by
    rw [sSup_eq_iSup'] at hx
    refine (Submodule.iSup_induction' (motive := fun x _ => x ∈ sSup S ∧ ((∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), rt k x ∈ sSup S) ∧
      ∀ X, lieDerivativeAlong (.id _) X x ∈ sSup S)) _ (fun N y hy => ?_) ?_ (fun y z _ _ hy hz => ?_) hx).2
    · have g := (hS N.1 N.2).2 y hy
      exact ⟨mm N.2 hy, fun k hk => mm N.2 (g.2.2.1 k hk), fun X => mm N.2 (g.2.2.2 X)⟩
    · have g := isGK_bot (𝕜 := 𝕜) (n := n) 0 (zero_mem _)
      exact ⟨zero_mem _, fun k hk => (bot_le : (⊥ : Submodule ℂ (GLFunction n 𝕜)) ≤ sSup S) (g.2.2.1 k hk),
        fun X => (bot_le : (⊥ : Submodule ℂ (GLFunction n 𝕜)) ≤ sSup S) (g.2.2.2 X)⟩
    · have sy := (hP _ (le hy.1)).1
      have sz := (hP _ (le hz.1)).1
      refine ⟨add_mem hy.1 hz.1, fun k hk => ?_, fun X => ?_⟩
      · have : rt k (y + z) = rt k y + rt k z := rfl
        rw [this]; exact add_mem (hy.2.1 k hk) (hz.2.1 k hk)
      · have : lieDerivativeAlong (.id _) X (y + z) = lieDerivativeAlong (.id _) X y + lieDerivativeAlong (.id _) X z :=
          funext fun g => ((hasDerivAt_lD_of_smoothG sy X g).add (hasDerivAt_lD_of_smoothG sz X g)).deriv
        rw [this]; exact add_mem (hy.2.2 X) (hz.2.2 X)
  exact ⟨a, b, (key f hf).1, (key f hf).2⟩
theorem gkP (a : Fin n → ℤ × ℂ) : IsGK (ComplexPrincipalSeries a) := by unfold ComplexPrincipalSeries; exact span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
theorem ctP {a : Fin n → ℤ × ℂ} {f} (h : f ∈ ComplexPrincipalSeries a) : Continuous f := LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (gkP a f h).1
def IntertwiningIntegralKernel (a : Fin n → ℤ × ℂ) (an : Antitone fun l => (a l).2.re) : Submodule ℂ (GLFunction n ℂ) where
  carrier := {f | f ∈ ComplexPrincipalSeries a ∧ LanglandsIntertwiningIntegralAtOne a f = 0}
  add_mem' := fun {f g} hf hg => ⟨add_mem hf.1 hg.1, by
    have e := integral_add (RankinSelbergTheory.UnitaryQuotientLemmas.gindikinKarpelevichBlockParabolic₂ n a an f (ctP hf.1) hf.1.2.2) (RankinSelbergTheory.UnitaryQuotientLemmas.gindikinKarpelevichBlockParabolic₂ n a an g (ctP hg.1) hg.1.2.2)
    have f0 : LanglandsIntertwiningIntegralAtOne a f = 0 := hf.2
    have g0 : LanglandsIntertwiningIntegralAtOne a g = 0 := hg.2
    unfold LanglandsIntertwiningIntegralAtOne at f0 g0 ⊢
    simp only [Pi.add_apply]
    rw [e, f0, g0, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp [LanglandsIntertwiningIntegralAtOne]⟩
  smul_mem' := fun c f hf => ⟨Submodule.smul_mem _ c hf.1, by
    have f0 : LanglandsIntertwiningIntegralAtOne a f = 0 := hf.2
    unfold LanglandsIntertwiningIntegralAtOne at f0 ⊢
    simp only [Pi.smul_apply]
    rw [integral_smul, f0, smul_zero]⟩
theorem kill_of {a : Fin n → ℤ × ℂ} {N} (hN : N < ComplexPrincipalSeries a) (hG : IsGK N) {f} (hf : f ∈ N) : Kill a f := by
  have q : ∀ i, IsQuasiCharacter₂ (chi a i) := fun i => LocalHarmonicAnalysis.Lr.G.qcC _ _
  obtain ⟨f₁, p1, p2⟩ := SetLike.exists_of_lt hN
  obtain ⟨f₀, h0, o1, o2⟩ := (InducedModule.sepa_holds ℂ n (chi a) (ComplexPrincipalSeries a) le_rfl fun k hk f hf => rt_mem_PR hf hk).1 N hN.le
    (fun k hk f hf => (hG f hf).2.2.1 k hk) f₁ p1 p2
  have z0 : ∀ g : G ℂ n, pr (0 : G ℂ n → ℂ) 0 g = 0 := fun g => by simp [LocalHarmonicAnalysis.Lr.pr]
  have an := InducedModule.coefficientsDeterminedByJets ℂ n (chi a) (chi a) (N.prod ⊥) (fun a => ⟨q a, q a⟩) (by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    obtain rfl : g = 0 := (Submodule.mem_bot ℂ).1 hg
    exact ⟨hN.le hf, zero_mem _, fun k hk => ⟨(hG f hf).2.2.1 k hk, rfl⟩,
      fun X => ⟨(hG f hf).2.2.2 X, funext fun g => by simp [lieDerivativeAlong]⟩⟩) f₀ h0 0 (zero_mem _) (by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    obtain rfl : g = 0 := (Submodule.mem_bot ℂ).1 hg
    rw [z0]; exact o1 f hf)
  obtain ⟨v, x⟩ := ex_ext q h0
  refine ⟨v, x.c, x.e, fun e => o2 ?_, fun g => ?_⟩
  · have : ∀ k : MaximalCompactGL ℂ n, conj (f₀ k) = 0 := fun k => by rw [← x.k k k.2, e]; rfl
    simp only [LocalHarmonicAnalysis.Lr.pr, this, zero_mul, integral_zero]
  · have := congrFun (an (f, 0) ⟨hf, zero_mem _⟩) g⁻¹
    exact (apply_inv_eq_integral_maximalCompact q x (hN.le hf) g).symm.trans (this.trans (z0 _))
theorem ord (a : Fin n → ℤ × ℂ) (an : Antitone fun l => (a l).2.re) : HasUniqueMaximalSubmodule (ComplexPrincipalSeries a) := by
  have le : ∀ N, N < ComplexPrincipalSeries a → IsGK N → N ≤ IntertwiningIntegralKernel a an := fun N hN hG f hf =>
    ⟨hN.le hf, intertwiningVanishesOnNoncyclic₂ n a an f (ctP (hN.le hf)) (hN.le hf).2.2 (kill_of hN hG hf)⟩
  obtain ⟨φ, hφ, ne⟩ := RankinSelbergTheory.UnitaryQuotientLemmas.nzQ n a an
  let S : Set (Submodule ℂ (GLFunction n ℂ)) := {N | N < ComplexPrincipalSeries a ∧ IsGK N}
  have lk : sSup S ≤ IntertwiningIntegralKernel a an := sSup_le fun N hN => le N hN.1 hN.2
  exact ⟨sSup S, lt_of_le_of_ne (sSup_le fun N hN => hN.1.le) fun e => ne (lk (e ▸ hφ)).2,
    isGK_sSup (gkP a) fun N hN => ⟨hN.1.le, hN.2⟩, fun N h g => le_sSup (show N ∈ S from ⟨h, g⟩)⟩
theorem uMax_of_sur_of_ne_bot {P' P : Submodule ℂ (GLFunction n ℂ)} (hP' : IsGK P') (hP : IsGK P) (ne : P ≠ ⊥) (h : IsLieCompactModuleImage P' P) (hU : HasUniqueMaximalSubmodule P') :
    HasUniqueMaximalSubmodule P := by
  obtain ⟨A, a, s⟩ := h
  obtain ⟨R', l', g', m'⟩ := hU
  have cg : ∀ N : Submodule ℂ (GLFunction n ℂ), IsGK N → IsGK (P' ⊓ N.comap A) := fun N gN f hf => by
    obtain ⟨h1, h2⟩ := hf
    obtain ⟨b1, b2, b3, b4⟩ := hP' f h1
    obtain ⟨c1, c2, c3, c4⟩ := gN (A f) h2
    refine ⟨b1, b2, fun k hk => ⟨b3 k hk, ?_⟩, fun X => ⟨b4 X, ?_⟩⟩
    · show A (rt k f) ∈ N
      rw [(a f h1).2.1 k hk]; exact c3 k hk
    · show A _ ∈ N
      rw [← lie_map a h1 X]; exact c4 X
  have lt : ∀ N : Submodule ℂ (GLFunction n ℂ), N < P → P' ⊓ N.comap A < P' := fun N hN => by
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    obtain ⟨f, hf, hn⟩ := SetLike.exists_of_lt hN
    obtain ⟨f', h', rfl⟩ := s f hf
    exact hn (show f' ∈ P' ⊓ N.comap A from e.symm ▸ h').2
  have kr := m' _ (lt ⊥ (bot_lt_iff_ne_bot.2 ne)) (cg ⊥ isGK_bot)
  refine ⟨R'.map A, lt_of_le_of_ne ?_ ?_, ?_, fun N hN gN f hf => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact (a f (l'.le hf)).1
  · intro e
    obtain ⟨f, hf, hn⟩ := SetLike.exists_of_lt l'
    obtain ⟨r, hr, ek⟩ : A f ∈ R'.map A := e ▸ (a f hf).1
    have := kr (show f - r ∈ _ from ⟨sub_mem hf (l'.le hr), by simp [ek]⟩)
    exact hn (by simpa using add_mem this hr)
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨b1, b2, -, -⟩ := hP _ (a f (l'.le hf)).1
    obtain ⟨-, -, c3, c4⟩ := g' f hf
    exact ⟨b1, b2, fun k hk => ⟨rt k f, c3 k hk, (a f (l'.le hf)).2.1 k hk⟩,
      fun X => ⟨_, c4 X, (lie_map a (l'.le hf) X).symm⟩⟩
  · obtain ⟨f', h', rfl⟩ := s f (hN.le hf)
    exact ⟨f', m' _ (lt N hN) (cg N gN) ⟨h', hf⟩, rfl⟩
theorem complex_principalSeries_ne_bot₂ (a : Fin n → ℤ × ℂ) : ComplexPrincipalSeries a ≠ ⊥ := fun e => by
  obtain ⟨f, hf, h1⟩ := RankinSelbergTheory.UnitaryQuotientLemmas.ex1 a
  rw [e] at hf
  rw [(Submodule.mem_bot ℂ).1 hf] at h1
  exact zero_ne_one h1
end InducedModule.LocalUniqueMaximal
namespace InducedModule
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E QuotientMapComposite LocalUniqueMaximal
theorem complex_principalSeries_unique_maximal : ComplexUniqueMaximalSubmodule := by
  intro n a ha
  let S : Set (Equiv.Perm (Fin n)) := {σ | IsLieCompactModuleImage (PrincipalSeriesSubmodule₂ fun i => chC (a (σ i)).1 (a (σ i)).2) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) ∧
    ∀ i j, i < j → (a (σ j)).2.re < (a (σ i)).2.re + 1}
  obtain ⟨σ, ⟨hs, hp⟩, mn⟩ := Set.exists_min_image S (fun σ => ∑ x : Fin n, (x : ℝ) * (a (σ x)).2.re) S.toFinite
    ⟨1, IsLieCompactModuleImage.refl (gk _), ha⟩
  have key : ∀ i j : Fin n, i.val + 1 = j.val → (a (σ j)).2.re ≤ (a (σ i)).2.re := fun i j ij => not_lt.1 fun l => by
    have ij' : i < j := Fin.lt_def.2 (by omega)
    have s1 := sum_swap ij fun x => (a (σ x)).2.re
    have h1 : IsLieCompactModuleImage (PrincipalSeriesSubmodule₂ fun x => chC (a ((σ * Equiv.swap i j) x)).1 (a ((σ * Equiv.swap i j) x)).2) (PrincipalSeriesSubmodule₂ fun x => chC (a x).1 (a x).2) :=
      IsLieCompactModuleImage.trans (gk _) (sw1 (k := fun x => (a (σ x)).1) (u := fun x => (a (σ x)).2) ij l.le (hp i j ij')) hs
    have h2 : ∀ p q, p < q → (a ((σ * Equiv.swap i j) q)).2.re < (a ((σ * Equiv.swap i j) p)).2.re + 1 := fun p q pq => by
      by_cases e : p = i ∧ q = j
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        linarith
      · exact hp _ _ (swap_lt ij pq e)
    have := mn (σ * Equiv.swap i j) ⟨h1, h2⟩
    simp only [Equiv.Perm.mul_apply, s1] at this
    linarith
  exact uMax_of_sur_of_ne_bot (gk _) (gk _) (complex_principalSeries_ne_bot₂ a) hs (ord _ (anti _ key))
end InducedModule
end
