import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer

namespace ProPGrothendieck.CurveTowers.A.P
open Filter ProPGrothendieck.CurveTowers.F
variable {p : ℕ} [Fact p.Prime]
theorem eventually_not_pow_dvd_of_ne_zero {x : ℤ_[p]} (h : x ≠ 0) : ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ m ∣ x :=
  (eventually_gt_atTop x.valuation).mono fun m l d => ((PadicInt.mem_span_pow_iff_le_valuation x h m).1 (Ideal.mem_span_singleton.2 d)).not_gt l
theorem exists_smaller_ball_toAdd_ne_zero {V : Type} [Group V] [TopologicalSpace V] (c : Finset V) (h : ∀ a ∈ c, ∃ e : V →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ 1) (l₀ : V →* Multiplicative ℤ_[p]) (k : ℕ) (c₀ : Continuous l₀) :
    ∃ (l₁ : V →* Multiplicative ℤ_[p]) (k₁ : ℕ), Continuous l₁ ∧ ∀ e : V →* Multiplicative ℤ_[p], (∀ y, (p : ℤ_[p]) ^ k₁ ∣ (e y).toAdd - (l₁ y).toAdd) →
      (∀ y, (p : ℤ_[p]) ^ k ∣ (e y).toAdd - (l₀ y).toAdd) ∧ ∀ a ∈ c, (e a).toAdd ≠ 0 := by
  classical
  induction c using Finset.induction_on with
  | empty => exact ⟨l₀, k, c₀, fun e d => ⟨d, by simp⟩⟩
  | insert a c _ i =>
    obtain ⟨l₁, k₁, c₁, b⟩ := i fun a m => h a (Finset.mem_insert_of_mem m)
    obtain ⟨f, cf, n⟩ := h a (Finset.mem_insert_self a c)
    obtain ⟨l₂, c₂, d₂, n₂⟩ : ∃ l₂ : V →* Multiplicative ℤ_[p], Continuous l₂ ∧ (∀ y, (p : ℤ_[p]) ^ k₁ ∣ (l₂ y).toAdd - (l₁ y).toAdd) ∧ (l₂ a).toAdd ≠ 0 := by
      by_cases o : (l₁ a).toAdd = 0
      · exact ⟨l₁ * f ^ p ^ k₁, c₁.mul (cf.pow _), fun y => by simp, by simpa [o, NeZero.ne p] using n⟩
      · exact ⟨l₁, c₁, fun y => by simp, o⟩
    obtain ⟨k₂, u, w⟩ := ((eventually_ge_atTop k₁).and (eventually_not_pow_dvd_of_ne_zero n₂)).exists
    refine ⟨l₂, k₂, c₂, fun e d => (b e fun y => by simpa using ((pow_dvd_pow _ u).trans (d y)).add (d₂ y)).imp_right fun r => Finset.forall_mem_insert .. |>.2 ⟨fun o => w ?_, r⟩⟩
    simpa [o] using d a
theorem characterBallWithTails_of_tailsAtZeros (di : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscAuxiliaryLemma) (tl : ProPGrothendieck.CurveTowers.A.P.OrdinaryTailsAtZeros) : ProPGrothendieck.CurveTowers.A.P.CharacterBallWithTails := by
  intro p _ Y T v D x a1 a2 a3 a4 a5 ζ O gd va z N l c oz hc
  obtain ⟨l₀, k, c₀, h⟩ := di p Y T v D x a1 a2 a3 a4 a5 ζ O gd va z N l oz
  obtain ⟨l₁, k₁, c₁, b⟩ := exists_smaller_ball_toAdd_ne_zero c hc l₀ k c₀
  refine ⟨l₁, k₁, c₁, fun e ce d => ((tl p Y T v D x a1 a2 a3 a4 a5 ζ O gd va z N e (h e ce (b e d).1)).and ((eventually_all_finset c).2 fun a m => eventually_not_pow_dvd_of_ne_zero ((b e d).2 a m))).mono fun m t => ?_⟩
  have r := (z m).1.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  exact ⟨_, (g2c r.pow_eq_one).comp e, r, fun _ => rfl, t.1 _ _ r fun _ => rfl, fun a i o => t.2 a i (by
    simpa [Nat.eq_zero_of_dvd_of_lt ((r.pow_eq_one_iff_dvd _).1 o) (PadicInt.appr_lt _ m), Ideal.mem_span_singleton] using PadicInt.appr_spec m (e a).toAdd)⟩
end ProPGrothendieck.CurveTowers.A.P
