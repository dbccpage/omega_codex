import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

theorem Ideal.exists_isMaximal_notMem_finite (A : Type*) {B : Type*} [CommRing A] [IsJacobsonRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] {I : Ideal B} {b : B} (hb : b ∉ I.radical) :
    ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 ∧ Module.Finite A (B ⧸ 𝔪) := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := A)
  obtain ⟨𝔪, le, maximal, notMem⟩ : ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 := by
    simpa [radical_eq_jacobson, jacobson] using hb
  let := Quotient.field 𝔪
  exact ⟨𝔪, le, maximal, notMem, finite_of_finite_type_of_isJacobsonRing A _⟩

theorem IsAlgClosed.exists_algHom_apply_ne_zero (k L : Type*) {B : Type*} [Field k] [Field L]
    [Algebra k L] [IsAlgClosed L] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] {I : Ideal B}
    {b : B} (hb : b ∉ I.radical) : ∃ φ : B →ₐ[k] L, I ≤ RingHom.ker φ ∧ φ b ≠ 0 := by
  obtain ⟨𝔪, le, _, notMem, _⟩ := Ideal.exists_isMaximal_notMem_finite k hb
  let := Ideal.Quotient.field 𝔪
  let φ := (IsAlgClosed.lift : B ⧸ 𝔪 →ₐ[k] L).comp (Ideal.Quotient.mkₐ k 𝔪)
  have eq_zero_iff (x : B) : φ x = 0 ↔ x ∈ 𝔪 := by simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨φ, fun x hx ↦ (eq_zero_iff x).2 (le hx), mt (eq_zero_iff b).1 notMem⟩

instance instIsJacobsonRingInt : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P _ ↦ by
  obtain rfl | ne := eq_or_ne P ⊥
  · refine eq_bot_iff.2 fun x hx ↦ show x = 0 from ?_
    obtain one | neg_one :=
      Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx x) <;> nlinarith
  · have := IsPrime.to_maximal_ideal ne
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem exists_ringHom_finite.{u} {A : Type u} [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]
    {a : A} (ne : a ≠ 0) : ∃ (F : Type u) (_ : Field F) (ρ : A →+* F), Finite F ∧ ρ a ≠ 0 := by
  obtain ⟨𝔪, -, _, notMem, _⟩ := Ideal.exists_isMaximal_notMem_finite ℤ (I := ⊥) (b := a) (by simpa)
  let := Ideal.Quotient.field 𝔪
  have maximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ (A ⧸ 𝔪)
  obtain ⟨l, zero : (l : A ⧸ 𝔪) = 0, l_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField maximal Int.not_isField)
  have torsion : Module.IsTorsion ℤ (A ⧸ 𝔪) := fun _ ↦
    ⟨⟨l, mem_nonZeroDivisors_of_ne_zero l_ne⟩, by simp [zero]⟩
  exact ⟨_, _, Ideal.Quotient.mk 𝔪, Module.finite_of_fg_torsion _ torsion,
    Ideal.Quotient.eq_zero_iff_mem.not.2 notMem⟩
