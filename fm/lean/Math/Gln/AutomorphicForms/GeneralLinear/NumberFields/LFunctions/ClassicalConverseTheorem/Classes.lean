import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.CharacterCombinations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.LocalFactorsAgree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Classes
variable {κ : ArchimedeanType} (D : Datum κ)

lemma datum_functionalEquation : EpsilonFactors₂.HasRationalFunctionalEquation (D.β ·) (κ.shifts D.e 1) D.Q D.ε := by
  obtain ⟨Λ, n, h1, h⟩ := D.out
  refine ⟨⟨2, h.roots⟩, h.gamma.2, D.pos, D.norm, 0, Λ, h.order.1, h1, fun s hs => ?_⟩
  have := h.euler s (by linarith)
  have e : ((√D.Q : ℝ) : ℂ) ^ s = (D.Q : ℂ) ^ (s / 2) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow D.pos.le, ← cpow_mul]
    · congr 1; push_cast; ring
    all_goals rw [← ofReal_log D.pos.le, ← ofReal_mul, ofReal_im]
    · linarith [Real.pi_pos]
    · exact Real.pi_pos.le
  simpa [GeneralLinearForms.B.LFunctionData.L, e] using this
variable {D} {N : ℕ}
lemma level_pos (h : D.Level N) : 0 < N := by exact_mod_cast h.1 ▸ D.pos
lemma prod_ne (h : D.Level N) {q : ℕ} (hq : q.Prime) (hN : ¬q ∣ N) : (D.β q).prod ≠ 0 :=
  Multiset.prod_ne_zero fun h0 => by simpa using (h.2 q hq hN).2.1 0 h0
lemma squares (h : D.Level N) {q : ℕ} [NeZero q] {y : ZMod q} (hy : IsUnit y) {m : ℕ} (hm : 0 < m) :
    ∃ n : ℕ, n = y * y ∧ m.Coprime n ∧ D.b n ≠ 0 := by
  have N0 := level_pos h
  have co : ∀ l > m + N, l.Prime → m.Coprime l := fun l h1 h2 => (Nat.coprime_of_lt_prime hm.ne' (by omega) h2).symm
  have sq : ∀ l > m + N, l.Prime → l = y → D.b l = 0 → ∃ n : ℕ, n = y * y ∧ m.Coprime n ∧ D.b n ≠ 0 := fun l h1 h2 h3 h4 => by
    have hl : ¬l ∣ N := Nat.not_dvd_of_pos_of_lt N0 (by omega)
    refine ⟨l * l, by simp [h3], (co l h1 h2).mul_right (co l h1 h2), ?_⟩
    simpa [b_rec D h2 h2.ne_zero, h4, Nat.div_self h2.pos, b_one, e2, (h.2 l h2 hl).1, -Multiset.prod_eq_zero_iff] using prod_ne h h2 hl
  obtain ⟨l, h1, h2, h3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hy (m + N)
  obtain ⟨l', h1', h2', h3'⟩ := Nat.forall_exists_prime_gt_and_eq_mod hy l
  by_cases a : D.b l = 0
  · exact sq l h1 h2 h3 a
  by_cases a' : D.b l' = 0
  · exact sq l' (by omega) h2' h3' a'
  refine ⟨l * l', by simp [h3, h3'], (co l h1 h2).mul_right (co l' (by omega) h2'), ?_⟩
  rw [b_mul D ((Nat.coprime_primes h2 h2').2 h1'.ne)]
  exact mul_ne_zero a a'
end Classes
open Classes

theorem s_classes : ForAllData St_classes := by
  intro κ D N q h hq hN x hx
  have : Fact q.Prime := ⟨hq⟩
  have N0 := level_pos h
  by_cases hs : IsSquare x
  · obtain ⟨y, rfl⟩ := hs
    obtain ⟨n, a, -, b⟩ := squares h (y := y) (by simpa using hx) one_pos
    exact ⟨n, a, b⟩
  have hx1 := quadraticChar_neg_one_iff_not_isSquare.2 hs
  by_cases hl : ∃ l : ℕ, l.Prime ∧ quadraticChar (ZMod q) l = -1 ∧ D.b l ≠ 0
  · obtain ⟨l, h1, h2, h3⟩ := hl
    have l0 : (l : ZMod q) ≠ 0 := fun h => by simp [h] at h2
    obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hx l0)).1 (by rw [map_mul, hx1, h2]; rfl)
    have y0 : y ≠ 0 := by rintro rfl; simp [hx, l0] at hy
    obtain ⟨n, a, b, c⟩ := squares h (y := y / (l : ZMod q)) (by simp [y0, l0]) h1.pos
    refine ⟨l * n, ?_, by rw [b_mul D b]; exact mul_ne_zero h3 c⟩
    push_cast; rw [a]; field_simp; linear_combination -hy
  exfalso
  push Not at hl
  let ψ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hψ : ∀ a, ψ a = quadraticChar (ZMod q) a := fun _ => rfl
  obtain ⟨D', t, hQ, -⟩ := (h.2 q hq hN).2.2 ψ fun h1 => by
    have := hψ x
    rw [h1, hx1, MulChar.one_apply (Ne.isUnit hx)] at this
    norm_num at this
  have := ((EpsilonFactors₂.s_eqn EpsilonFactors₂.s_cancel).uniq (datum_functionalEquation D') (datum_functionalEquation D) ?_).2.2.1
  · rw [hQ, h.1] at this
    have : N * q ^ 2 = N := by exact_mod_cast this
    nlinarith [hq.two_le, Nat.mul_le_mul hq.two_le hq.two_le]
  have : ∀ᶠ l : Nat.Primes in cofinite, N + q < (l : ℕ) :=
    Subtype.val_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (N + q))
  filter_upwards [this] with ⟨l, h1⟩ h2
  simp only at h2 ⊢
  rw [t.1 l h1 (by omega), hψ]
  have l0 : (l : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq h1]; omega
  rcases quadraticChar_dichotomy l0 with e | e
  · simp [e]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (h.2 l h1 (Nat.not_dvd_of_pos_of_lt N0 (by omega))).1
  have := hl l h1 e
  rw [← pow_one l, b_pow D h1, hs_one, hab] at this
  obtain rfl : b = -a := by simp at this; linear_combination this
  simp [e, hab]; exact Multiset.pair_comm _ _

end GeneralLinearForms.ClassicalNewforms
