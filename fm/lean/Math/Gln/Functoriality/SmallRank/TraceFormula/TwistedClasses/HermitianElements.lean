import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.TwistedConjugacy
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryClasses.MinimalPolynomialFactorisations
open scoped NumberField Matrix Classical TensorProduct
open NumberField Polynomial Matrix UniqueFactorizationMonoid
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryTorusNorm UnitaryBaseChange.Ct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedConjugacyHermitianForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem rat_nrmT (δ : (StandardMatrixAlgebra E (n + 1))ˣ) : rat (E := E) (twistedNorm₂ δ) = twistedNorm₂ (rat δ) := by
  rw [twistedNorm₂, twistedNorm₂, map_mul, map_inv, rat_star]
theorem fin_img {W α β : Type} (s : Set W) (f : W → α) (g : W → β) (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b)
    (hg : (g '' s).Finite) : (f '' s).Finite := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  refine (hg.image fun y => if e : ∃ a ∈ s, g a = y then f e.choose else f a₀).subset ?_
  · rintro _ ⟨a, ha, rfl⟩
    have e : ∃ a' ∈ s, g a' = g a := ⟨a, ha, rfl⟩
    exact ⟨g a, ⟨a, ha, rfl⟩, by simp only; rw [dif_pos e]; exact h _ e.choose_spec.1 _ ha e.choose_spec.2⟩
theorem card_rational_hermitian_classes {γ : (StandardMatrixAlgebra E (n + 1))ˣ} (T : CMFieldProductDecomposition (E := E) (N := n + 1) γ) (hU : UnitaryLift.Unr E) (hr : IsRegularSemisimpleUnit (E := E) (n + 1) γ)
    {h₀ : (StandardMatrixAlgebra E (n + 1))ˣ} (s0 : star h₀ = h₀) (f0 : IsStarConjFixed γ h₀) {h : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))} (s1 : star h = h)
    (f1 : IsStarConjFixed (rat γ) h) {α : Type} (f : (StandardMatrixAlgebra E (n + 1))ˣ → α)
    (hf : ∀ u ∈ Sh γ h, ∀ u' ∈ Sh γ h, f u = f u' ↔ ∃ b, Commute b γ ∧ u' = star b * u * b) :
    (f '' Sh γ h).Finite ∧ (f '' Sh γ h).ncard = ∏ j, 2 ^ (Fintype.card (InfinitePlace (T.K j)) - 1) := by
  have : Nonempty (∀ j, T.K j)ˣ := ⟨1⟩
  obtain ⟨m, k1, k2, k3, k4⟩ := IdempotentGramDeterminant.coreF (A0 E n) T n.succ_pos hU hr s0 f0 s1 f1 (fun _ _ => 1) (fun _ _ => one_ne_zero)
  let g : (∀ j, T.K j)ˣ → (StandardMatrixAlgebra E (n + 1))ˣ := fun a => h₀ * IdempotentGramDeterminant.tu T a
  have gi : Function.Injective g := fun a b e => IdempotentGramDeterminant.tu_injective T (mul_left_cancel e)
  let a : (StandardMatrixAlgebra E (n + 1))ˣ → (∀ j, T.K j)ˣ := Function.invFun g
  have ga : ∀ u ∈ Sh γ h, g (a u) = u := fun u hu => Function.invFun_eq (k2 u hu |>.imp fun _ e => e.symm)
  have ag : ∀ b, a (g b) = b := Function.leftInverse_invFun gi
  let Φ : (StandardMatrixAlgebra E (n + 1))ˣ → ∀ j, Finset (InfinitePlace (T.K j)) := fun u j => PositiveSignPlaces (fun _ => 1) (IdempotentGramDeterminant.cmp T j (a u))
  have tw : ∀ y b, star (IdempotentGramDeterminant.tu T y) * g b * IdempotentGramDeterminant.tu T y = g (star y * b * y) := fun y b => by
    simp only [g, ← mul_assoc, IdempotentGramDeterminant.star_tu_mul_eq_mul_tu_star T f0, map_mul]
  have eqv : ∀ u ∈ Sh γ h, ∀ u' ∈ Sh γ h, Φ u = Φ u' ↔ ∃ b, Commute b γ ∧ u' = star b * u * b := fun u hu u' hu' => by
    have h1 := ga u hu
    have h2 := ga u' hu'
    rw [← h1] at hu; rw [← h2] at hu'
    rw [funext_iff, k4 _ _ hu hu']
    constructor
    · rintro ⟨y, e⟩
      exact ⟨_, IdempotentGramDeterminant.commute_tu T y, by rw [← h1, ← h2, tw, e]⟩
    · rintro ⟨b, c, e⟩
      obtain ⟨y, rfl⟩ := IdempotentGramDeterminant.torusUnit_centraliser (A0 E n) T n.succ_pos hr c
      exact ⟨y, gi (by rw [h2, ← tw, h1]; exact e)⟩
  have img : Φ '' Sh γ h = {Q | ∀ j, Even ((Q j).card + m j)} := Set.ext fun Q => ⟨fun ⟨u, hu, e⟩ => by
    rw [← e]; have := k3 (a u) (show g (a u) ∈ _ from (ga u hu).symm ▸ hu); exact this.2, fun hQ => by
    obtain ⟨b, hb, e⟩ := k1 Q hQ
    exact ⟨g b, hb, funext fun j => by simp only [Φ, ag]; exact e j⟩⟩
  have r : ∀ u ∈ Sh γ h, ∀ u' ∈ Sh γ h, f u = f u' ↔ Φ u = Φ u' := fun u hu u' hu' => by rw [hf u hu u' hu', eqv u hu u' hu']
  refine ⟨fin_img _ f Φ (fun u hu u' hu' e => (r u hu u' hu').2 e) (Set.toFinite _), ?_⟩
  rw [ncard_eq _ f Φ r, img, ncard_sign_patterns]
end UnitaryTraceFormula.TwistedConjugacyHermitianForms
