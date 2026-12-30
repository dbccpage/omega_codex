import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Main
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem smul_eq_self_of_frobenius {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {g : Ω ≃ₐ[K] Ω} {w : Ideal (𝓞 Ω)} (m : w.IsMaximal) (h : IsFrobeniusElementAt g w) : g • w = w := by
  refine (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ g)).eq_of_le m.ne_top (Ideal.map_le_iff_le_comap.2 fun z o => ?_)
  have := w.add_mem (h z) (w.pow_mem_of_mem o _ (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (ringOfIntegers_ne_bot_of_isMaximal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w)))))
  rw [sub_add_cancel] at this
  exact this
theorem stated_property_holds : SplitCharactersKillPrimesOverL := by
  intro l _ K _ _ _ _ Ω _ _ _ ψ ⟨⟨o, _⟩, s⟩ d fd ν I J n e i j
  have rc := holdsRC l K Ω 1
  rw [pow_one] at rc
  obtain ⟨M, h⟩ := rc ψ d o fd
  have c0 : C0 l d := fun ν c => h ν c fun w a b => .inl (s w a b)
  obtain ⟨E, _, k⟩ := exists_finiteDimensional_fixingSubgroup_eq _ o
  have : NumberField E := NumberField.of_module_finite K E
  have : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  have mu : ∀ a b : Ideal (𝓞 K), IsNonzeroCoprimeIdeal l a ∧ om d a = 1 → IsNonzeroCoprimeIdeal l b ∧ om d b = 1 → IsNonzeroCoprimeIdeal l (a * b) ∧ om d (a * b) = 1 := fun a b x y => ⟨idealCoprime_mul_iff.2 ⟨x.1, y.1⟩, by rw [idealExtension_mul₂ d x.1.1 y.1.1, x.2, y.2, mul_one]⟩
  have j0 : J ≠ ⊥ := fun z => pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) (z.le j)
  obtain ⟨a, β, a1, a2⟩ : ∃ a β, (IsNonzeroCoprimeIdeal l a ∧ om d a = 1) ∧ a * J = Ideal.span {β} := by
    clear e
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (j0 rfl).elim
    | h₂ I u => exact ⟨⊤, 1, ⟨idealCoprime_top l, idealExtension_top₂ d⟩, by simp [Ideal.isUnit_iff.1 u]⟩
    | h₃ J q x y i =>
      obtain ⟨a, β, a1, a2⟩ := i (Ideal.mul_le_right j) x
      have := (Ideal.isPrime_of_prime y).isMaximal y.ne_zero
      obtain ⟨w, m, rfl⟩ := gal_over K Ω q
      obtain ⟨f, e, -, e2⟩ := exists_residueDegree_actsAsFrobeniusPow E w m
      obtain ⟨g, r⟩ := exists_frobenius_of_isMaximal (K := K) w m
      obtain rfl := Nat.dvd_one.1 (e2 g (k.ge (s w m (m.isPrime.mem_of_pow_mem n (by simpa using Ideal.mul_le_left j)) (smul_eq_self_of_frobenius m r))) 1 (actsAsFrobeniusPow_one_iff.2 r))
      obtain ⟨b, γ, b1, b2⟩ := exists_coprime_mul_eq_span_singleton (l := l) _ (ringOfIntegers_ne_bot_of_isMaximal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 E) w))
      refine ⟨_, _, mu _ _ (relNorm_induction_on_maximal E (fun a => IsNonzeroCoprimeIdeal l a ∧ om d a = 1) ⟨idealCoprime_top l, idealExtension_top₂ d⟩ mu b b1.1 fun w a b => ?_) a1, by
        rw [mul_mul_mul_comm, a2, ← pow_one (w.comap (algebraMap (𝓞 K) _)), ← e, ← map_mul, b2, Ideal.relNorm_singleton, Ideal.span_singleton_mul_span_singleton]⟩
      obtain ⟨f, e, -⟩ := exists_residueDegree_actsAsFrobeniusPow E w a
      have := (idealCoprime_iff.1 b1).2 _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w) b
      rw [Ideal.mem_comap, map_natCast] at this
      obtain ⟨g, r⟩ := exists_frobenius_of_isMaximal (K := E) w a
      exact ⟨e ▸ idealCoprime_pow ((idealCoprime_iff_notMem_of_isMaximal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w)).2 (by rwa [Ideal.mem_comap, map_natCast])) f,
        ((holdsNF K Ω E _ l ψ d fd).1 g w a this r).trans (k.le (range_galoisRestrictScalars E ▸ ⟨g, rfl⟩))⟩
  obtain ⟨b, γ, b1, b2⟩ := exists_coprime_mul_eq_span_singleton (l := l) a a1.1.1
  have f : Ideal.span {β} * (I * b) = Ideal.span {ν * γ} := by rw [← Ideal.span_singleton_mul_span_singleton, ← a2, ← b2, e]; ring
  obtain ⟨x, g⟩ := Ideal.span_singleton_le_span_singleton.1 (f.ge.trans Ideal.mul_le_left)
  rw [g, ← Ideal.span_singleton_mul_span_singleton] at f
  have f := mul_left_cancel₀ (a2 ▸ mul_ne_zero a1.1.1 j0) f
  have u := c0 γ (b2 ▸ idealCoprime_mul_iff.2 ⟨b1, a1.1⟩)
  have v := c0 x (f ▸ idealCoprime_mul_iff.2 ⟨i, b1⟩)
  rw [← b2, idealExtension_mul₂ d b1.1 a1.1.1, a1.2, mul_one] at u
  rwa [← f, idealExtension_mul₂ d i.1 b1.1, u, mul_one] at v
end ProPGrothendieck.NumberFieldCase₂.H
