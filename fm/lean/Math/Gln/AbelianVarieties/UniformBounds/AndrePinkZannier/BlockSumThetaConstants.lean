import Gln.ZilberPink.SiegelEffective.Statement
import Gln.AbelianVarieties.UniformBounds.Markings.BlockSum

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P.BlockSumThetaConstants
open SiegelZilberPink SiegelEffective MvPolynomial
open AbelianUniformBounds.P.MarkedBlockSum (ee bl theta_blockSum)

theorem ev_smul {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {d : ℕ} (hP : P.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) : eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem par_iff {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (hP : ∃ d, P.IsHomogeneous d) {x y : ι → ℂ} (h : Par x y) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨d, hP⟩ := hP
  obtain ⟨c, c0, rfl⟩ := h
  rw [ev_smul hP, mul_eq_zero, or_iff_right (pow_ne_zero _ c0)]

theorem cl_iff {g N : ℕ} {W : Set (Pt g)} : Closed (thForms N) W ↔
    ∃ 𝒢 : Set (MvPolynomial (LevelCharacteristic g N) ℂ), (∀ P ∈ 𝒢, ∃ d, P.IsHomogeneous d) ∧ W = {τ ∈ siegel g | ∀ P ∈ 𝒢, eval (thetaNull₂ N τ) P = 0} := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨{P | (∃ d, P.IsHomogeneous d) ∧ (fun τ => eval (thetaNull₂ N τ) P) ∈ T}, fun P hP => hP.1, Set.ext fun τ => and_congr_right fun _ => ⟨fun h P hP => h _ hP.2, fun h f hf => ?_⟩⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact h P ⟨⟨k, hP⟩, hf⟩
  · rintro ⟨𝒢, h, rfl⟩
    refine ⟨(fun P τ => eval (thetaNull₂ N τ) P) '' 𝒢, ?_, Set.ext fun τ => and_congr_right fun _ => by rw [Set.forall_mem_image]⟩
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨k, hk⟩ := h P hP
    exact ⟨k, P, hk, fun _ => trivial, rfl⟩

variable {g h G : ℕ} (ε : Fin g ⊕ Fin h ≃ Fin G) (N : ℕ) {s : Pt h} (hs : s ∈ siegel h)
include hs

theorem thetaNull_blockSum {τ : Pt g} (hτ : τ ∈ siegel g) (c : LevelCharacteristic G N) : thetaNull₂ N (bl ε ε τ s) c = thetaNull₂ N τ (c ∘ ee ε ∘ .inl) * thetaNull₂ N s (c ∘ ee ε ∘ .inr) := theta_blockSum ε hτ hs _

theorem pull : ∃ F : MvPolynomial (LevelCharacteristic G N) ℂ → MvPolynomial (LevelCharacteristic g N) ℂ, ∀ P, (∀ d, P.IsHomogeneous d → (F P).IsHomogeneous d) ∧
    ∀ τ ∈ siegel g, eval (thetaNull₂ N τ) (F P) = eval (thetaNull₂ N (bl ε ε τ s)) P := by
  refine ⟨aeval fun c => C (thetaNull₂ N s (c ∘ ee ε ∘ .inr)) * X (c ∘ ee ε ∘ .inl), fun P => ⟨fun d hd => ?_, fun τ hτ => ?_⟩⟩
  · simpa using hd.aeval _ fun c : LevelCharacteristic G N => (isHomogeneous_X ℂ (c ∘ ee ε ∘ .inl)).C_mul (thetaNull₂ N s (c ∘ ee ε ∘ .inr))
  · induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p c hp => simp only [map_mul, hp, aeval_X, eval_C, eval_X, thetaNull_blockSum ε N hs hτ]; ring

theorem push (h0 : thetaNull₂ N s ≠ 0) : ∃ j : LevelCharacteristic g N → LevelCharacteristic G N, ∀ τ ∈ siegel g, ∀ x, Par (thetaNull₂ N (bl ε ε τ s)) x → ∀ P : MvPolynomial (LevelCharacteristic g N) ℂ, (∃ d, P.IsHomogeneous d) →
    (eval x (rename j P) = 0 ↔ eval (thetaNull₂ N τ) P = 0) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 h0
  refine ⟨fun c => Sum.elim c c₀ ∘ (ee ε).symm, fun τ hτ x hx P hP => ?_⟩
  rw [par_iff (hP.imp fun d hd => hd.rename_isHomogeneous) hx, eval_rename]
  refine par_iff hP ⟨thetaNull₂ N s c₀, hc, funext fun c => ?_⟩
  have e1 : (Sum.elim c c₀ ∘ (ee ε).symm) ∘ ee ε ∘ .inl = c := funext fun i => by simp
  have e2 : (Sum.elim c c₀ ∘ (ee ε).symm) ∘ ee ε ∘ .inr = c₀ := funext fun i => by simp
  rw [Function.comp_apply, thetaNull_blockSum ε N hs hτ, e1, e2, mul_comm]
  rfl

end AndrePinkZannierTheory.P.BlockSumThetaConstants
