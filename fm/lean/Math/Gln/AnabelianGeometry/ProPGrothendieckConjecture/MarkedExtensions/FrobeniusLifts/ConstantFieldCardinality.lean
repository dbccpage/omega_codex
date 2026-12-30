import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.EigenvalueMultiplicity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.Main

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {p : ℕ} (hp : p.Prime) [CharP Ω p]
theorem apply_mem_iff_of_valuation_sub_pow_lt_one [Algebra K Ω] {x : Ω ≃ₐ[K] Ω} {A : ValuationSubring Ω} {q : ℕ} (h0 : q ≠ 0) (h : ∀ y ∈ A, A.valuation (x y - y ^ q) < 1) (a) : x a ∈ A ↔ a ∈ A := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by simpa using add_mem ((A.valuation_le_one_iff _).1 (h a m).le) (pow_mem m q)⟩
  have := A.valuation.map_add_lt (h _ ((A.mem_or_inv_mem a).resolve_left n)) (show A.valuation (a⁻¹ ^ q) < 1 by
    rw [map_pow, map_inv₀]; exact pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ (not_le.1 ((A.valuation_le_one_iff a).not.2 n))) h0)
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using fun e : a = 0 => n (e ▸ zero_mem A))] at this
  exact this.not_ge ((A.valuation_le_one_iff _).2 m)
include hp
theorem exists_pow_prime_pow_eq_iff_zero_or_isOfFinOrder (y : Ω) : (∃ n, 1 ≤ n ∧ y ^ p ^ n = y) ↔ y = 0 ∨ IsOfFinOrder y := by
  have := Fact.mk hp
  refine ⟨fun ⟨n, a, b⟩ => or_iff_not_imp_left.2 fun z => isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n - 1, Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (by omega)), mul_right_cancel₀ z (by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), b, one_mul])⟩, ?_⟩
  rintro (rfl | h)
  · exact ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  refine ⟨_, Nat.totient_pos.2 h.orderOf_pos, (h.pow_eq_pow_iff_modEq.2 (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.2 fun ⟨m, e⟩ => ?_))).trans (pow_one y)⟩
  have o := h.orderOf_pos
  have := Nat.le_of_dvd (by rw [e] at o; exact Nat.pos_of_mul_pos_left o) (orderOf_dvd_of_pow_eq_one (n := m) (frobenius_inj Ω p (by
    rw [frobenius_def, ← pow_mul, mul_comm, ← e, pow_orderOf_eq_one, map_one])))
  have := hp.two_le
  nlinarith
theorem card_fixed_constants_eq_card [Finite k] [Algebra k K] [Algebra K Ω] [Normal K Ω] (h : algebraicClosure k K = ⊥) :
    Nat.card {y : Ω // (∃ n, 1 ≤ n ∧ y ^ p ^ n = y) ∧ ∀ g ∈ (⊤ : Subgroup (Ω ≃ₐ[K] Ω)), g y = y} = Nat.card k := by
  classical
  have := RingHom.charP _ (algebraMap K Ω).injective p
  have := ExpChar.prime (R := K) hp
  symm
  refine Nat.card_eq_of_bijective (fun c => ⟨algebraMap K Ω (algebraMap k K c), (exists_pow_prime_pow_eq_iff_zero_or_isOfFinOrder hp _).2 ((eq_or_ne c 0).imp (by rintro rfl; simp) fun z =>
    ((algebraMap K Ω).comp (algebraMap k K)).toMonoidHom.isOfFinOrder (Units.isOfFinOrder_val.2 (isOfFinOrder_of_finite (Units.mk0 c z)))), fun g _ => g.commutes _⟩)
    ⟨fun a b e => (algebraMap k K).injective ((algebraMap K Ω).injective (congrArg Subtype.val e)), fun ⟨y, ⟨n, a, b⟩, s⟩ => ?_⟩
  have i := Algebra.IsIntegral.isIntegral (R := K) y
  obtain ⟨e, w, he⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 (show (minpoly K y).natSepDegree = 1 by
    rw [Polynomial.natSepDegree_eq_of_splits _ (Normal.splits inferInstance y), Finset.card_eq_one]
    refine ⟨y, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [minpoly.ne_zero i], fun x m => ?_⟩⟩
    obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (Polynomial.mem_aroots.1 (Multiset.mem_toFinset.1 m)).2
    rw [← e, s _ trivial])
  obtain ⟨w, rfl⟩ : ∃ w, algebraMap K Ω w = y := ⟨w ^ p ^ (n * e - e), by
    rw [map_pow, he, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left e a), pow_mul]
    clear he
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_mul, ih, b]⟩
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 (h.le (mem_algebraicClosure_iff.2 (show IsAlgebraic k w from ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero k (Nat.ne_of_gt a) hp.one_lt,
    (algebraMap K Ω).injective (by simp [b])⟩)))
  exact ⟨c, rfl⟩
end ProPGrothendieck.MarkedExtensions₂.B
