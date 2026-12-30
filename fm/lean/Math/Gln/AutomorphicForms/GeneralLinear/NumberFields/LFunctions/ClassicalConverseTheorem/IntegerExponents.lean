import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem

open NumberField Filter MeasureTheory
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local (LG)
open GeneralLinearForms.EpsilonFactors₂

def Base.Seven (B : Base) : Prop := ∀ d φ β μ a ε (N : ℕ), IsChar d φ → B.Data φ β μ a ε → ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p = N → ∀ p : ℕ, p.Prime → a p = N.factorization p

namespace Int
theorem swan_inertia_add {p : Nat.Primes} {F G : LG p → ℂ} {d e} (hF : IsChar d F) (hG : IsChar e G) :
    swanIntegral (WeilGroup.inertia p) (F + G) = swanIntegral (WeilGroup.inertia p) F + swanIntegral (WeilGroup.inertia p) G := by
  have hJ : Inertial (WeilGroup.inertia p) := ⟨isOpen_inertia, le_rfl⟩
  have r {F : LG p → ℂ} {d} (h : IsChar d F) := (s_codim p _ d F hJ (h.comp ((MonoidHom.inl _ _).comp (Subgroup.subtype _)) (continuous_subtype_val.prodMk continuous_const))).2.1
  have i {F : LG p → ℂ} {d} (h : IsChar d F) (s) := integrable_prob (hJ.filtration.compact s) (f := fun τ => F (τ, 1)) (by have := h.continuous; fun_prop)
  rw [swanIntegral, swanIntegral, swanIntegral, ← integral_add (r hF) (r hG)]
  congr; ext s
  simp only [codim, Pi.add_apply, integral_add (i hF s) (i hG s), ← Complex.add_re]
  congr 1; ring
end Int

theorem s_int (B : Base) (h7 : B.Seven) (hd : B.St_data) (ha : B.St_artin) (hb : St_brauer) : St_int := fun E _ _ r P hP => by
  obtain ⟨p, hp⟩ : ∃ p : Nat.Primes, ((p : ℕ) : 𝓞 E) ∈ P := by
    have := Ideal.finiteQuotientOfFreeOfNeBot P (Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E))
    obtain ⟨p, _⟩ := CharP.exists (𝓞 E ⧸ P)
    exact ⟨⟨p, CharP.char_is_prime (𝓞 E ⧸ P) p⟩, Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩
  let sw (φ : B.Z → ℂ) := swanIntegral (WeilGroup.inertia p) (φ ∘ B.j p)
  let Good (φ : B.Z → ℂ) := (∃ d, IsChar d φ) ∧ ∃ n : ℤ, sw φ = n
  have ad {φ ψ d e} (a : IsChar d φ) (b : IsChar e ψ) : sw (φ + ψ) = sw φ + sw ψ := Int.swan_inertia_add (a.comp (B.j p).toMonoidHom (B.j p).continuous_toFun) (b.comp (B.j p).toMonoidHom (B.j p).continuous_toFun)
  have add {φ ψ} : Good φ → Good ψ → Good (φ + ψ) := fun ⟨⟨_, a⟩, n, hn⟩ ⟨⟨_, b⟩, m, hm⟩ => ⟨⟨_, a.add b⟩, n + m, by rw [ad a b, hn, hm, Int.cast_add]⟩
  have zero : Good 0 := ⟨⟨0, by convert Automorphic.isChar_const (G := B.Z) 0; simp⟩, 0, by simp [sw, swanIntegral, codim]⟩
  have ex {φ d β μ a ε} (c : IsChar d φ) (D : B.Data φ β μ a ε) : a p = d - (β p).card + sw φ := by
    rw [(D.2.2.2 p).2, artin]; simp [c.map_one, sw]
  have key : ∃ φ ψ, Good φ ∧ Good ψ ∧ B.ofGal r + ψ = φ := by
    refine AddSubgroup.closure_induction (p := fun F _ => ∃ φ ψ, Good φ ∧ Good ψ ∧ (fun z => F (AlgEquiv.restrictNormalHom E (B.gal z))) + ψ = φ) ?_ ⟨0, 0, zero, zero, add_zero _⟩ ?_ ?_ (hb _ r)
    · rintro F ⟨H, l, hF⟩
      obtain ⟨c, β', μ', ε', Q, eq, ev⟩ := B.ind E H l F (by convert hF)
      obtain ⟨β, μ, a, ε, D⟩ := B.exists_data c
      obtain ⟨_, r1⟩ := D.2.1.roots
      obtain ⟨_, r2⟩ := eq.roots
      have u := eqnApi.uniq D.2.1 eq (((hd _ _ _ _ _ _ c D).1.and ev).mono fun l ⟨x, y⟩ => Main.Top.vandermonde_moment_uniqueness.2 _ _
        (fun m => (Multiset.mem_add.1 m).elim (fun m => ((r1 l).2 0 m).1 rfl) fun m => ((r2 l).2 0 m).1 rfl) fun j hj => (x j).symm.trans (y j hj))
      refine ⟨_, 0, ⟨⟨_, c⟩, Q.factorization p - H.index + (β p).card, ?_⟩, zero, add_zero _⟩
      have := ex c D
      rw [h7 _ _ _ _ _ _ Q c D u.2.2.1 p p.2] at this
      push_cast
      linarith
    · rintro F G - - ⟨φ, ψ, a, b, rfl⟩ ⟨φ', ψ', a', b', rfl⟩
      exact ⟨_, _, add a a', add b b', by ext; simp; ring⟩
    · rintro F - ⟨φ, ψ, a, b, rfl⟩
      exact ⟨_, _, b, a, by ext; simp⟩
  obtain ⟨φ, ψ, ⟨-, n, hn⟩, ⟨⟨_, c'⟩, m, hm⟩, rfl⟩ := key
  obtain ⟨c, -, β, μ, a, ε, A, D⟩ := ha E 2 r
  have e := ex c D
  rw [ad c c', hm] at hn
  have z : exponent r P = (2 - (β p).card + n - m : ℤ) := by
    rw [(A p P p.2 hP.isPrime hp).1]
    apply Rat.cast_injective (α := ℝ)
    push_cast at e ⊢
    linarith
  have nn : 0 ≤ exponent r P := finsum_nonneg fun i => mul_nonneg (by positivity) (sub_nonneg.2 (Nat.cast_le.2 (by simpa using (fixed r P i).finrank_le)))
  rw [z] at nn ⊢
  obtain ⟨k, hk⟩ := _root_.Int.eq_ofNat_of_zero_le (_root_.Int.cast_nonneg_iff.1 nn)
  exact ⟨k, by rw [hk, _root_.Int.cast_natCast]⟩

end GeneralLinearForms.ClassicalNewforms
