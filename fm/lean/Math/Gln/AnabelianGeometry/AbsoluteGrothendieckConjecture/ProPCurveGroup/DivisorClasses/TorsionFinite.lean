import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.OrdersDivisible

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem principalDivisor_mul₂ {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) : dv k (a * b) = dv k a + dv k b := by
  ext V
  simp only [principal_divisor_apply_eq_ord, Finsupp.coe_add, Pi.add_apply, ord_mul V ha hb]

theorem principalDivisor_div {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) : dv k (a / b) = dv k a - dv k b := by
  ext V
  simp only [principal_divisor_apply_eq_ord, Finsupp.coe_sub, Pi.sub_apply, ord_div V ha hb]

theorem principalDivisor_pow (a : M) (n : ℕ) : dv k (a ^ n) = (n : ℤ) • dv k a := by
  ext V
  simp only [principal_divisor_apply_eq_ord, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ord_pow]

theorem finite_torsion_divisor_classes (p : ℕ) [Fact p.Prime] : ∃ R : Finset (Dv k M), ∀ (A : Dv k M) (u : M), u ≠ 0 →
    (p : ℤ) • A = dv k u → ∃ A0 ∈ R, ∃ w : M, w ≠ 0 ∧ A = A0 + dv k w := by
  classical
  let P : ℕ → Prop := fun r => ∃ f : Fin r → M, AbsoluteGrothendieck.ClassGroupPTorsion.Ind p f ∧ ∀ (i : Fin r) (V : Place k M), (p : ℤ) ∣ ord V (f i)
  have hb : ∀ r, P r → r ≤ 2 * gen k M := fun r ⟨f, hf, hd⟩ => AbsoluteGrothendieck.ClassGroupPTorsion.picardClassesAndDivisors_holds p k M r f hf hd
  have hP0 : P 0 := ⟨Fin.elim0, ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩, fun i => i.elim0⟩
  obtain ⟨r, ⟨f, hf, hfd⟩, hmax⟩ : ∃ r, P r ∧ ¬ P (r + 1) :=
    ⟨_, Nat.findGreatest_spec (P := P) (Nat.zero_le (2 * gen k M)) hP0,
      fun h => Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hb _ h) h⟩
  have hrep : ∀ u : M, u ≠ 0 → (∀ V : Place k M, (p : ℤ) ∣ ord V u) →
      ∃ (ρ : Fin r → Fin p) (h : M), h ≠ 0 ∧ u = (∏ i, f i ^ (ρ i : ℕ)) * h ^ p := by
    intro u hu hud
    refine exists_eq_prod_pow_mul_pow_prime p f hf u hu fun hi => hmax ⟨_, hi, fun i V => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hud V
    · simpa using hfd j V
  let F : (Fin r → Fin p) → M := fun ρ => ∏ i, f i ^ (ρ i : ℕ)
  let Aρ : (Fin r → Fin p) → Dv k M := fun ρ =>
    if h : ∃ A'' : Dv k M, (p : ℤ) • A'' = dv k (F ρ) then h.choose else 0
  refine ⟨Finset.univ.image Aρ, fun A u hu hA => ?_⟩
  have hud : ∀ V : Place k M, (p : ℤ) ∣ ord V u := fun V => ⟨A V, by rw [← principal_divisor_apply_eq_ord (k := k), ← hA]; simp⟩
  obtain ⟨ρ, h, hh, rfl⟩ := hrep u hu hud
  have hF : F ρ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf.1 i)
  have h1 : (p : ℤ) • (A - dv k h) = dv k (F ρ) := by
    rw [smul_sub, hA, principalDivisor_mul₂ hF (pow_ne_zero _ hh), principalDivisor_pow]
    abel
  have hex : ∃ A'' : Dv k M, (p : ℤ) • A'' = dv k (F ρ) := ⟨_, h1⟩
  have h2 : (p : ℤ) • Aρ ρ = dv k (F ρ) := by
    simp only [Aρ, dif_pos hex]
    exact hex.choose_spec
  refine ⟨Aρ ρ, Finset.mem_image_of_mem _ (Finset.mem_univ _), h, hh, ?_⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h4 := smul_right_injective (Dv k M) hp0 (h1.trans h2.symm)
  have h5 : A - dv k h = Aρ ρ := h4
  rw [← h5]
  abel

end
end AbsoluteGrothendieck.CurveSurfaceGroup
