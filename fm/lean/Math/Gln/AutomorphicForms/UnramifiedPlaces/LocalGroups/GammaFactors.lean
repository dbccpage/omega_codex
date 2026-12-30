import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.LocalLanglandsGroups
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.LocalGroup
import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.Inertia
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory Filter MeasureTheory
open GaussianFoundations.Motives.Conductors (slice)

namespace UnramifiedPlaces
variable {L : Lin} [World L] [Large L] {Z : Flow} {Θ : Theta L} {N : Cover Θ Z}

theorem terms_frob {κ : Measure Z} (full : Full κ) {Fr : Nat.Primes → Z} {ρ : URep Z} {b : ℝ → ℂ} (hb : IsTerms κ ρ b)
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ k > (0 : ℕ), ∀ᵐ z ∂slice κ p k, ρ.char z = ρ.char (Fr p ^ k)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ k : ℕ, 0 < k → b (k * Real.log p) = ρ.char (Fr p ^ k) := by
  obtain ⟨θ, e⟩ : ∃ θ : ℕ → Z, ∀ (q : ℕ) (hq : q.Prime), θ q = Fr ⟨q, hq⟩ := ⟨fun q => if hq : q.Prime then Fr ⟨q, hq⟩ else 1, fun _ hq => dif_pos hq⟩
  have c : CrossesAt κ ρ θ := (eventually_primes h).mono fun q a hq => by rw [e q hq]; exact a hq
  have t : Tendsto (Subtype.val : Nat.Primes → ℕ) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [t.eventually (hb.large full c)] with p a k pos
  have := a p.2 k pos
  rw [e p.1 p.2] at this
  exact this

theorem trace_eq {d : ℕ} {A B : Matrix.unitaryGroup (Fin d) ℂ} (h : IsConj A B) : B.1.trace = A.1.trace := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]

theorem LocalMaps.infinite (h : LocalMaps N) : ∃ ι, FiniteCoverTheory.IsInfinite N ι := by
  obtain ⟨ι, j, κ, S, c, ⟨ιpos, sl⟩, -, -, fac⟩ := h
  have comp : FiniteCoverTheory.Completes ι (frob N) := by
    refine FiniteCoverTheory.Completes.of_equation ιpos (fun ρ gamma hg => ?_) (.of_forall fun p => (isFrobenius_frob N p).1)
    choose θ hθ using fun p : Nat.Primes => @QuaternionForms.Local.deg_surjective p ⟨p.2⟩ 1
    choose M hM using fun p => FiniteCoverTheory.Infinity.exists_factor ρ (j p) (hθ p)
    obtain ⟨b, hb⟩ := c.exists_terms ρ
    have val : ∀ (p : Nat.Primes) (s : ℂ), 1 < s.re → M p s = GaussianFoundations.Statement.factorAt b p s := fun p s hs => (fac ρ b hb).2 p (M p) (hM p) s (by linarith)
    obtain ⟨r, -, e⟩ := Factors.hasEquation (M := M) hb ((fac ρ b hb).1 gamma hg) val
    refine ⟨M, r, e, fun p => ⟨_, hM p⟩, ?_⟩
    obtain ⟨d, π, tr⟩ := FiniteCoverTheory.Completion.exists_unitary ρ
    have ae : ∀ᶠ p : Nat.Primes in cofinite, ∀ k > (0 : ℕ), ∀ᵐ z ∂slice κ p k, ρ.char z = ρ.char (frob N p ^ k) :=
      (sl _ π Motives.Local.noSmall_unitary).mono fun p a k pos => (a k pos).mono fun z w => by rw [tr, tr]; exact trace_eq w
    filter_upwards [terms_frob c.full hb ae] with p a s hs
    refine (val p s hs).trans (congrArg Complex.exp (tsum_congr fun k => congrArg (· / _ * _) ?_))
    exact a k k.2
  exact ⟨ι, comp.isInfinite (.of_forall (isFrobenius_frob N))⟩

end UnramifiedPlaces
