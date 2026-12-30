import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ConstantTermStatements
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.LocalInduction
set_option autoImplicit false
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.ExponentsWithDecay
open TwistedTraceFormula.S TwistedTraceFormula.S.ArchimedeanLocalInduction TwistedTraceFormula.S.LeviLieAction
open ArtinAllFieldsProofs.P3_11 (HasPointwiseSplitDecay Refl sA sD)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {E : Type} [NormedAddCommGroup E]

theorem sD_val (𝕜 : Type) [Field 𝕜] [Algebra ℝ 𝕜] (a : ℕ) (t : ℝ) :
    ∃ d : Fin n → 𝕜, (sD 𝕜 n a t).val = diagonal d :=
  ⟨_, rfl⟩

theorem comm_aT {l : UnitaryConverseTheorem.Lev n} (T : (AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K) × Fin l.β.r → ℝ) (a : ℕ) (t : ℝ) :
    aT l T * sA K n a t = sA K n a t * aT l T := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) rfl
  · obtain ⟨d, hd⟩ := sD_val (n := n) ℝ a t
    show (dG ℝ _).val * (sD ℝ n a t).val = (sD ℝ n a t).val * (dG ℝ _).val
    rw [dG_val_eq_diagonal_exp, hd, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  · obtain ⟨d, hd⟩ := sD_val (n := n) ℂ a t
    show (dG ℂ _).val * (sD ℂ n a t).val = (sD ℂ n a t).val * (dG ℂ _).val
    rw [dG_val_eq_diagonal_exp, hd, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]

theorem decP_zero (a : ℕ) : HasPointwiseSplitDecay (0 : AutomorphicRepresentationsGL.GA K (Fin n) → E) a := fun x ε hε =>
  ⟨0, fun m _ => by rw [Pi.zero_apply, norm_zero]; positivity⟩

theorem decP_add {Φ Ψ : AutomorphicRepresentationsGL.GA K (Fin n) → E} {a : ℕ} (h : HasPointwiseSplitDecay Φ a) (h' : HasPointwiseSplitDecay Ψ a) : HasPointwiseSplitDecay (Φ + Ψ) a := by
  intro x ε hε
  obtain ⟨m₁, h₁⟩ := h x (ε / 2) (by linarith)
  obtain ⟨m₂, h₂⟩ := h' x (ε / 2) (by linarith)
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  refine ((norm_add_le _ _).trans (add_le_add (h₁ m ((le_max_left _ _).trans hm))
    (h₂ m ((le_max_right _ _).trans hm)))).trans (le_of_eq ?_)
  ring

theorem decP_smul [NormedSpace ℂ E] {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → E} {a : ℕ} (r : ℂ) (h : HasPointwiseSplitDecay Φ a) :
    HasPointwiseSplitDecay (r • Φ) a := by
  intro x ε hε
  have hr : 0 < ‖r‖ + 1 := by positivity
  obtain ⟨m₀, h₀⟩ := h x (ε / (‖r‖ + 1)) (div_pos hε hr)
  refine ⟨m₀, fun m hm => ?_⟩
  rw [Pi.smul_apply, norm_smul]
  refine (mul_le_mul_of_nonneg_left (h₀ m hm) (norm_nonneg r)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_div_assoc', div_le_iff₀ hr]
  nlinarith [norm_nonneg r]

theorem decP_left {Φ : AutomorphicRepresentationsGL.GA K (Fin n) → E} {a : ℕ} {l : UnitaryConverseTheorem.Lev n}
    (T : (AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K) × Fin l.β.r → ℝ) (h : HasPointwiseSplitDecay Φ a) : HasPointwiseSplitDecay (fun x => Φ (aT l T * x)) a := by
  intro x ε hε
  obtain ⟨m₀, h₀⟩ := h (aT l T * x) ε hε
  refine ⟨m₀, fun m hm => ?_⟩
  show ‖Φ (aT l T * (sA K n a m * x))‖ ≤ _
  rw [← mul_assoc, comm_aT, mul_assoc]
  exact h₀ m hm

def CoarserDecayFunctions (K : CharactersWithLocalConditions.Fld) [NumberField K] (l : UnitaryConverseTheorem.Lev n) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → E) where
  carrier := {Φ | ∀ a, Refl l a → HasPointwiseSplitDecay Φ a}
  add_mem' := fun h h' a ha => decP_add (h a ha) (h' a ha)
  zero_mem' := fun a _ => decP_zero a
  smul_mem' := fun r _ h a ha => decP_smul r (h a ha)

end ArtinAllFieldsLemmas.ExponentsWithDecay

namespace ArtinAllFieldsProofs.P3_11
open TwistedTraceFormula.S TwistedTraceFormula.S.ArchimedeanLocalInduction in
theorem exponentExpansionWithDecay_holds : ArtinAllFieldsProofs.P3_11.ExponentExpansionWithDecay := by
  classical
  intro K _ n J V lam c d l ρ R Φ₀ hn hc hne eqv hT hD
  have g0 : Gd J V c d R Φ₀ Φ₀ := ⟨hc, eqv, hT.1.jinv, hT.1.hk, hT.1.finiteDimensionalCompactTranslates, hT.1.smR, hT.1.smC, hT.2,
    fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  obtain ⟨Ψ, h1, h2, κ, h3⟩ := torus (aT (K := K) l) aT_add (RegularFunctionSubmodule g0 ⊓ ArtinAllFieldsLemmas.ExponentsWithDecay.CoarserDecayFunctions K l R.B.E)
    (fun s Φ h => ⟨Gd.left h.1 _ rfl (aT_conj s), fun a ha => ArtinAllFieldsLemmas.ExponentsWithDecay.decP_left s (h.2 a ha)⟩)
    (fun i Φ h => by convert exists_kil_aT_single (Gd.eqv h.1) (Gd.trans h.1 hT).1 i) Φ₀ ⟨g0, hD⟩
    (fun e => by obtain ⟨a, ha⟩ := hne; exact ha (congrFun e a))
  refine ⟨fun i => (∑ w, κ (w, i)) / ((Module.finrank ℚ K : ℂ) * l.m i) - halfModulusExponent₃ l i, Ψ,
    ⟨Gd.cont h1.1, Function.ne_iff.1 h2, Gd.eqv h1.1, fun t p a hp => ?_⟩, Gd.trans h1.1 hT, h1.2⟩
  rw [eq_of_isArchimedeanSplitCentral hp, h3, eA, Fintype.sum_prod_type_right]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_add_cancel, mul_div_cancel₀ _ (mul_ne_zero UnitaryTraceFormula.ArchimedeanBlockInduction.d_ne (UnitaryTraceFormula.ArchimedeanBlockInduction.m_ne l i)), Finset.sum_mul]

end ArtinAllFieldsProofs.P3_11
