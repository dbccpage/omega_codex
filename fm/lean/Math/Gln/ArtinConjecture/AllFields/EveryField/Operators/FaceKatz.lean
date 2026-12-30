import Gln.ArtinConjecture.AllFields.EveryField.Operators.KatzKernel.Main
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx KernelFaceDefs
open Zeta (kernel)
variable {p : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K}

theorem isFace_katz (κ : X.KroneckerData R) : ∃ (w : ℕ → R) (u : ℕ → ℕ → ℤˣ), ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (φ : R →ₐ[ℤ_[p]] A), IsNilpotent (p : A) → (∀ n, IsUnit (φ (w n))) ∧
    ∀ (a b : ℕ) [NeZero a] [NeZero b] S, IsFace X S 1 (mass ((u a b : ℤ) * φ (w (a * b)))) (φ ∘ kernel κ _ _ ·) (φ ∘ kernel κ a a ·) (φ ∘ kernel κ b b ·) := by
  have key (A : Type) [CommRing A] [Algebra ℤ_[p] A] (φ : R →ₐ[ℤ_[p]] A) : ∃ κ' : X.KroneckerData A, (∀ N, kernel κ' N N = (φ ∘ kernel κ N N ·)) ∧
      ∀ n, KatzKernel.period κ' n = φ (KatzKernel.period κ n) := by
    have := Kron.exists_map κ φ.toRingHom
    rw [show φ.toRingHom.toMonoidHom.comp (KatzKernel.epsP R X) = KatzKernel.epsP A X from MonoidHom.ext fun _ => φ.commutes _] at this
    exact this.imp fun _ h => ⟨fun _ => funext₂ fun _ _ => h _ _ _, fun n => by simp only [KatzKernel.period, h, Kron.map_kuhn]; rfl⟩
  have sign (a b : ℕ) : ∃ u : ℤˣ, NeZero a → NeZero b → ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (φ : R →ₐ[ℤ_[p]] A), IsNilpotent (p : A) → ∀ S,
      IsFace X S 1 (mass ((u : ℤ) * φ (KatzKernel.period κ (a * b)))) (φ ∘ kernel κ _ _ ·) (φ ∘ kernel κ a a ·) (φ ∘ kernel κ b b ·) := by
    by_contra! bad
    obtain ⟨_, _, A, _, _, φ, ⟨m, hm⟩, S, x⟩ := bad 1
    obtain ⟨-, -, B, _, _, ψ, ⟨n, hn⟩, S', y⟩ := bad (-1)
    obtain ⟨κ', k, w⟩ := key _ (φ.prod ψ)
    obtain ⟨u, h⟩ := KatzKernel.exists_sign a b κ' ⟨m + n, by ext <;> simp [pow_add, hm, hn]⟩
    simp only [k, w] at h
    obtain rfl | rfl := Int.units_eq_one_or u
    exacts [x (h A (.fst ..) S), y (h B (.snd ..) S')]
  choose u hu using sign
  refine ⟨fun n => if n = 0 then 1 else KatzKernel.period κ n, u, fun A _ _ φ nil => ⟨?_, fun a b x y S => ?_⟩⟩
  · obtain ⟨κ', -, w⟩ := key A φ
    rintro (_ | n)
    exacts [by simp, by simpa [w] using (KatzKernel.exists_preTrace (n + 1) 1 κ' nil).1]
  · simpa only [if_neg (NeZero.ne (a * b))] using hu a b x y A φ nil S

end ArtinAllFields.EF.Op
