import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.RealGroups.StandardModules.Radical
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.UnitaryIrreducible
import Gln.Functoriality.Statements.RealGroups.StandardModules.BlockSwaps
open Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.SimpleHermitianDual
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.Flat (standardModule_eq_discreteSubmodule)
open InducedModule.DiscreteSeriesFourierCoeff (cw detNormTwist_eq_one_of_mem_compact detNormTwist_ne_zero)
open AutomorphicRepComparison.InvariantPairing (IsCompactStable)
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin β.r → ℕ}
theorem hermitianDual_hermitianDual {r : ℕ} (a : Fin r → SymmetricPowerDeduction.RI × ℝ) : hermitianDual (hermitianDual a) = a := funext fun t => by simp [hermitianDual]
theorem cardH (h : Card β a) : Card β (hermitianDual a) := fun i => h i
theorem gkS (β : SymplecticTransfer.Blocks n) (a ε) : IsGK (realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
theorem stdR_le_PR_ch (h : Card β a) : realStandardModule β a ε ≤ PrincipalSeriesSubmodule₂ (LocalHarmonicAnalysis.Lr.D.ch (fun i => (InducingCharacterData β a ε i).1) fun i => (InducingCharacterData β a ε i).2) := by
  rw [standardModule_eq_discreteSubmodule h]; exact fun f h => h.1
theorem eq_zero_of_vanishes_on_maximalCompact (pg : HermitianDualPairing) (h : Card β a) {f} (hf : f ∈ realStandardModule β a ε) (z : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), f k = 0) : f = 0 := by
  obtain ⟨-, B, hB⟩ := pg n β a ε h
  by_contra c
  have := ((hB 0 (zero_mem _) f hf).2.2 fun k hk => (z k hk).symm ▸ rfl).1 c
  simp at this
theorem exP (pg : HermitianDualPairing) (h : Card β a) : ∃ p : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ,
    ∀ f ∈ realStandardModule β a ε, p f ∈ realStandardModule β (hermitianDual a) ε ∧ EqOnMaximalCompact (p f) f := by
  choose N N1 N2 using fun x : realStandardModule β a ε => (pg n β a ε h).1 x x.2
  have U : ∀ {u v}, u ∈ realStandardModule β (hermitianDual a) ε → v ∈ realStandardModule β (hermitianDual a) ε → (∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), u k = v k) → u = v :=
    fun a' b' e => sub_eq_zero.1 (eq_zero_of_vanishes_on_maximalCompact pg (cardH h) (sub_mem a' b') fun k hk => by simp [e k hk])
  let L : realStandardModule β a ε →ₗ[ℂ] GLFunction n ℝ :=
    { toFun := N
      map_add' := fun x y => U (N1 _) (add_mem (N1 _) (N1 _)) fun k hk => by
        simp [N2 _ k hk]
      map_smul' := fun c x => U (N1 _) (Submodule.smul_mem _ _ (N1 _)) fun k hk => by
        simp [N2 _ k hk] }
  obtain ⟨L', hL⟩ := L.exists_extend
  have e (f) (hf : f ∈ realStandardModule β a ε) : L' f = N ⟨f, hf⟩ := LinearMap.congr_fun hL ⟨f, hf⟩
  exact ⟨L', fun f hf => by rw [e f hf]; exact ⟨N1 _, N2 _⟩⟩
def DualOrthogonal (P' N : Submodule ℂ (GLFunction n ℝ)) (B : GLFunction n ℝ →ₗ⋆[ℂ] GLFunction n ℝ →ₗ[ℂ] ℂ) : Submodule ℂ (GLFunction n ℝ) where
  carrier := {f | f ∈ P' ∧ ∀ b ∈ N, B f b = 0}
  zero_mem' := ⟨zero_mem _, fun b _ => by simp⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun b hb => by simp [hx.2 b hb, hy.2 b hb]⟩
  smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun b hb => by simp [hx.2 b hb]⟩
theorem part1 (pg : HermitianDualPairing) (h : Card β a) (hS : Simp (realStandardModule β (hermitianDual a) ε)) : Simp (realStandardModule β a ε) := by
  obtain ⟨-, B, hB⟩ := pg n β a ε h
  obtain ⟨p, hp⟩ := exP (ε := ε) pg h
  have gP := gkS β a ε
  have gP' := gkS β (hermitianDual a) ε
  have le := stdR_le_PR_ch (ε := ε) h
  have sP : IsCompactStable (UnitaryMaximalCompact ℝ (Fin n)) (realStandardModule β a ε) := fun k hk f hf => (gP f hf).2.2.1 k hk
  have ne : realStandardModule β a ε ≠ ⊥ := by
    obtain ⟨f₀, h₀, n₀⟩ := (Submodule.ne_bot_iff _).1 hS.1
    obtain ⟨g, hg, e⟩ := (pg n β (hermitianDual a) ε (cardH h)).1 f₀ h₀
    rw [hermitianDual_hermitianDual] at hg
    intro c
    rw [c] at hg
    obtain rfl : g = 0 := hg
    exact n₀ (eq_zero_of_vanishes_on_maximalCompact pg (cardH h) h₀ fun k hk => (e k hk).symm)
  have pos : ∀ b ∈ realStandardModule β a ε, b ≠ 0 → 0 < (B (p b) b).re := fun b hb n0 =>
    ((hB _ (hp b hb).1 b hb).2.2 (hp b hb).2).1 n0
  have eqv : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ f ∈ realStandardModule β a ε, p (rt k f) = rt k (p f) := fun k hk f hf =>
    sub_eq_zero.1 (eq_zero_of_vanishes_on_maximalCompact pg (cardH h) (sub_mem (hp _ (sP k hk f hf)).1 ((gP' _ (hp f hf).1).2.2.1 k hk)) fun c hc => by
      have e1 := (hp _ (sP k hk f hf)).2 c hc
      have e2 := (hp f hf).2 (c * k) (mul_mem hc hk)
      simp only [Pi.sub_apply, e1, rt, e2, sub_self])
  refine ⟨ne, fun N hN gN => ?_⟩
  by_cases b0 : N = ⊥
  · exact .inl b0
  refine .inr (le_antisymm hN fun f hf => ?_)
  have sN : IsCompactStable (UnitaryMaximalCompact ℝ (Fin n)) N := fun k hk f hf => (gN f hf).2.2.1 k hk
  have gW : IsGK (DualOrthogonal (realStandardModule β (hermitianDual a) ε) N B) := fun f hf => by
    obtain ⟨fP, o⟩ := hf
    refine ⟨(gP' f fP).1, (gP' f fP).2.1, fun k hk => ⟨(gP' f fP).2.2.1 k hk, fun b hb => ?_⟩,
      fun X => ⟨(gP' f fP).2.2.2 X, fun b hb => ?_⟩⟩
    · have hb' := sN _ (inv_mem hk) b hb
      have := (hB f fP _ (hN hb')).1 k hk
      rw [AutomorphicRepComparison.InvariantPairing.rightTranslate_rightTranslate₉, mul_inv_cancel, AutomorphicRepComparison.InvariantPairing.rightTranslate_one₁₃] at this
      rw [this, o _ hb']
    · have := (hB f fP b (hN hb)).2.1 X
      rwa [o _ ((gN b hb).2.2.2 X), add_zero] at this
  have wb : DualOrthogonal (realStandardModule β (hermitianDual a) ε) N B = ⊥ := by
    refine (hS.2 (DualOrthogonal (realStandardModule β (hermitianDual a) ε) N B) (fun f hf => hf.1) gW).resolve_right fun e => ?_
    obtain ⟨b, hb, n0⟩ := (Submodule.ne_bot_iff _).1 b0
    have w : p b ∈ DualOrthogonal (realStandardModule β (hermitianDual a) ε) N B := by rw [e]; exact (hp b (hN hb)).1
    have := pos b (hN hb) n0
    rw [w.2 b hb] at this
    simp at this
  let B' : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ →ₗ⋆[ℂ] ℂ := (B.comp p).flip
  have eB (x y) : B' x y = B (p y) x := rfl
  obtain ⟨T, hT⟩ := AutomorphicRepComparison.InvariantPairing.exists_linearMap_representing_pairing (UnitaryMaximalCompact ℝ (Fin n)) B' (F := N) (V := realStandardModule β a ε)
    (fun b hb z => by
      by_contra c
      have := pos b (hN hb) c
      rw [show B (p b) b = 0 from z] at this
      simp at this) sN sP (fun f hf => (gN f hf).2.1) (fun f hf => (gP f hf).2.1)
    (fun k hk x hx y hy => by
      rw [eB, eB, eqv k hk y (hN hy)]; exact (hB _ (hp y (hN hy)).1 x (hN hx)).1 k hk)
    (fun k hk x hx y hy => by
      rw [eB, eB, eqv k hk y (hN hy)]; exact (hB _ (hp y (hN hy)).1 x hx).1 k hk)
    fun T h' => let ⟨W, a', b'⟩ := InducedModule.ArchimedeanSimplicity.exists_finiteDimensional_of_compactType₂ _ T h'; ⟨W, a', fun φ hφ => b' φ (le (hN hφ))⟩
  obtain ⟨t1, t2⟩ := hT f hf
  have hh : f - T f ∈ realStandardModule β a ε := sub_mem hf (hN t1)
  have w : p (f - T f) ∈ DualOrthogonal (realStandardModule β (hermitianDual a) ε) N B := ⟨(hp _ hh).1, fun b hb => by
    have e := ((hB _ (hp _ hh).1 _ hh).2.2 (hp _ hh).2).2 _ (hp b (hN hb)).1 b (hN hb) (hp b (hN hb)).2
    have e1 := t2 b hb
    rw [eB, eB] at e1
    rw [e, map_sub, e1, sub_self, map_zero]⟩
  rw [wb] at w
  have z : f - T f = 0 := eq_zero_of_vanishes_on_maximalCompact pg h hh fun k hk => by
    rw [← (hp _ hh).2 k hk, show p (f - T f) = 0 from w]; rfl
  rw [sub_eq_zero.1 z]; exact t1
end InducedModule.SimpleHermitianDual
end
