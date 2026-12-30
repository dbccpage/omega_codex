import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.SylowConjugacyAmbient
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FiniteFormStatements

namespace PadicSections
namespace G

theorem exists_mul_pow_eq_pow_mul_pow_mul_of_commutator {G₀ : Type} [Group G₀] (I Pw : G₀ → Prop)
    (hI1 : ∀ g h, I g → I h → I (g * h)) (hIi : ∀ g, I g → I g⁻¹)
    (hPm : ∀ u v, Pw u → Pw v → Pw (u * v)) (hP1 : Pw 1)
    (hcj : ∀ g u, I g → Pw u → Pw (g * u * g⁻¹))
    (hcm : ∀ g h, I g → I h → Pw (g * h * g⁻¹ * h⁻¹)) {g h : G₀} (hg : I g) (hh : I h) :
    ∀ n : ℕ, ∃ q, Pw q ∧ (g * h) ^ n = g ^ n * h ^ n * q := by
  have hIp : ∀ n : ℕ, I (h ^ n) := by
    intro n; induction n with
    | zero => simpa using hI1 _ _ (hIi h hh) hh
    | succ k ih => rw [pow_succ]; exact hI1 _ _ ih hh
  intro n
  induction n with
  | zero => exact ⟨1, hP1, by simp⟩
  | succ n ih =>
      obtain ⟨q, hq, e⟩ := ih
      have h1 : Pw (h⁻¹ * ((h ^ n)⁻¹ * g⁻¹ * ((h ^ n)⁻¹)⁻¹ * (g⁻¹)⁻¹) * h⁻¹⁻¹) :=
        hcj _ _ (hIi h hh) (hcm _ _ (hIi _ (hIp n)) (hIi g hg))
      have h2 : Pw ((g * h)⁻¹ * q * (g * h)⁻¹⁻¹) := hcj _ _ (hIi _ (hI1 _ _ hg hh)) hq
      refine ⟨_, hPm _ _ h1 h2, ?_⟩
      rw [pow_succ, e]
      group

theorem fix_iter {E A : Type} [Field E] [Field A] [Algebra E A] {z : GaloisClosureAutGroup E A} {a : A}
    (h : z a = a) : ∀ k : ℕ, (z ^ k) a = a := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem closureAut_pow_add_mul_apply_of_period {E A : Type} [Field E] [Field A] [Algebra E A] {τ : GaloisClosureAutGroup E A} {a : A}
    {d : ℕ} (h : (τ ^ d) a = a) (m k : ℕ) : (τ ^ (m + d * k)) a = (τ ^ m) a := by
  rw [pow_add, AlgEquiv.mul_apply, pow_mul, fix_iter h k]

theorem closureAut_pow_apply_eigenvector {E A : Type} [Field E] [Field A] [Algebra E A] {τ : GaloisClosureAutGroup E A}
    {z c : A} (hz : τ z = z) (hc : τ c = z * c) : ∀ n : ℕ, (τ ^ n) c = z ^ n * c := by
  intro n; induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hz, hc]; ring

theorem exists_pow_fixes_finset_of_isProPrimeElement {E A : Type} [Field E] [Field A] [Algebra E A] (T : Finset A) {q : ℕ}
    {z : GaloisClosureAutGroup E A} (hz : IsProPrimeElement q z) : ∃ n : ℕ, ∀ a ∈ T, (z ^ (q ^ n)) a = a := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b T hb ih =>
      obtain ⟨n1, h1⟩ := ih
      obtain ⟨n2, h2⟩ := hz b
      refine ⟨max n1 n2, ?_⟩
      intro a ha
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · exact isProPrimeElement_up h2 _ (le_max_right _ _)
      · exact isProPrimeElement_up (h1 a ha) _ (le_max_left _ _)

end G
end PadicSections
