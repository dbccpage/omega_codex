import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.StableActions
import Gln.AnabelianGeometry.Foundations.Curves.BoundedDegreePoints.OpenStabiliser

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis IsPrincipalDivisorOf)
open AbsoluteGrothendieck.L0 (Qb)
theorem norm_sub_mul_le_one_of_modEq {p : ℕ} [Fact p.Prime] {n a a' : ℕ} {χ : ℤ_[p]} {x x' : ℚ_[p]} (h : ‖x - a / p ^ n‖ ≤ 1) (h' : ‖x' - a' / p ^ n‖ ≤ 1)
    (e : a' ≡ (χ.toZModPow n).val * a [MOD p ^ n]) : ‖x' - χ * x‖ ≤ 1 := by
  have p0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have m : (a' : ℤ_[p]) - χ * a ∈ RingHom.ker (PadicInt.toZModPow n) := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 e
    rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, map_natCast, this, Nat.cast_mul, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at m
  obtain ⟨w, hw⟩ := m
  have hw' : (a' : ℚ_[p]) - χ * a = p ^ n * w := by exact_mod_cast congrArg Subtype.val hw
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = x - a / p ^ n := ⟨⟨_, h⟩, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = x' - a' / p ^ n := ⟨⟨_, h'⟩, rfl⟩
  have : x' - χ * x = ((z' - χ * z + w : ℤ_[p]) : ℚ_[p]) := by
    push_cast
    rw [hz, hz']
    field_simp
    linear_combination hw'
  exact this ▸ PadicInt.norm_le_one _
theorem eq_zero_of_forall_norm_mul_le_one {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (h : ∀ c : ℚ_[p], ‖c * x‖ ≤ 1) : x = 0 := by
  by_contra e
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  have := h (c * x⁻¹)
  rw [inv_mul_cancel_right₀ e] at this
  exact this.not_gt hc
theorem exists_pow_smul_norm_le_one {p w : ℕ} [Fact p.Prime] (v : Fin w → ℚ_[p]) : ∃ n : ℕ, ∀ i, ‖(p ^ n • v) i‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖v‖ (show (1 : ℝ) < p from Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  refine ⟨n, fun i => ?_⟩
  have p0 : (0 : ℝ) < p ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ p0, mul_one]
  exact (norm_le_pi_norm v i).trans hn.le
theorem modEq_cyclotomicCharacter_mul_of_root {p n a a' : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (g : ConstantPreservingAutomorphisms (Qb p) F) {ξ : Qb p} (h : IsPrimitiveRoot ξ (p ^ n)) {y : F} (y0 : y ≠ 0)
    (e : ξ ^ a' • g.1.1 y = g.1.1 (ξ ^ a • y)) : a' ≡ (((cyclotomicCharacter (Qb p) p g.1.2 : ℤ_[p]ˣ) : ℤ_[p]).toZModPow n).val * a [MOD p ^ n] := by
  rw [Algebra.smul_def (ξ ^ a), map_mul, g.2, ← Algebra.smul_def, map_pow, cyclotomicCharacter.spec p g.1.2 ξ h.pow_eq_one, ← pow_mul] at e
  have := smul_left_injective (Qb p) ((map_ne_zero g.1.1).2 y0) e
  rwa [(h.isOfFinOrder (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).pow_eq_pow_iff_modEq, ← h.eq_orderOf] at this
theorem kummerMapNaturality_holds : KummerMapNaturality := by
  intro p _ F _ _ _ C _ ξ T e a s ⟨hξ, K⟩ hs
  have one : ∀ v (u u' : Ge C), (∀ z, u'.1 (a.1.1 z) = a.1.1 (u.1 z)) →
      ‖(e (ms T s v)).1 u' - ((cyclotomicCharacter (Qb p) p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) * (e v).1 u‖ ≤ 1 := fun v u u' h => by
    obtain ⟨n, hn⟩ := exists_pow_smul_norm_le_one v
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (T.b v)
    have h0 : (QuotientAddGroup.mk' (Prin (Qb p) C)) (p ^ n • D) = 0 := by
      rw [map_nsmul]
      exact (congrArg (p ^ n • ·) hD).trans ((map_nsmul T.b _ _).symm.trans ((T.ker _).2 hn))
    obtain ⟨f, hf⟩ : ∃ f, IsPrincipalDivisorOf f (p ^ n • D) := (QuotientAddGroup.eq_zero_iff _).1 h0
    have pp := pow_pos (Fact.out : p.Prime).pos n
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f : F) pp
    have y0 : y ≠ 0 := fun o => hf.1 (Subtype.ext (by rw [← hy, o, zero_pow pp.ne']; rfl))
    obtain ⟨i, i1, i2⟩ := K v n D f y hD.symm hf hy u
    obtain ⟨j, j1, j2⟩ := K (ms T s v) n (HDiv.push s D) (s.σ f) (a.1.1 y) (by rw [← map_torsion_basis_eq_matrix_apply Pf.tm_holds₂, ← hD]; rfl)
      ⟨(map_ne_zero _).2 hf.1, by rw [← map_nsmul]; exact PadicSections.G.LtL_XTo_A.div_push s hf.2⟩ (by rw [← map_pow, hy, hs]) u'
    exact norm_sub_mul_le_one_of_modEq i1 j1 (modEq_cyclotomicCharacter_mul_of_root a (hξ n).1 y0 (by rw [← j2, ← i2, h]))
  refine fun v u u' h => sub_eq_zero.1 (eq_zero_of_forall_norm_mul_le_one fun c => ?_)
  have := one (c • v) u u' h
  rw [map_smul, map_smul, map_smul] at this
  convert this using 2
  change c * (_ - _ * _) = c * _ - _ * (c * _)
  rw [mul_sub, mul_left_comm]
end ProPGrothendieck.AbsoluteGenusZero.N
