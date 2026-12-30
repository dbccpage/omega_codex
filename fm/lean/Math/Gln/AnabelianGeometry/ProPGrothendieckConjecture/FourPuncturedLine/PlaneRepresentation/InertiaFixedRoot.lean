import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.DiscExpansion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.GaloisAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open ProPGrothendieck.AbsoluteGenusZero.N AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {l : ℕ} [hl : Fact l.Prime] {m : ℕ} {ζ α ρ : PadicAlgCl l}
theorem tt_inv (h : ζ ^ l ^ m = 1) : ∃ σ ∈ padicInertiaSubgroup l, σ ζ = ζ⁻¹ := by
  obtain ⟨σ, e⟩ := AbsoluteGrothendieck.FreeProPHodgeTateWeights.inertiaCyclotomicChar_surjective l (-1)
  refine ⟨σ, σ.2, eq_inv_of_mul_eq_one_left ?_⟩
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.1.ne_zero⟩
  obtain ⟨c, o⟩ := (ZMod.natCast_eq_zero_iff ((-1 : ZMod (l ^ m)).val + 1) (l ^ m)).1 (by simp)
  rw [padicCyclotomicChar_bar m ζ h, show padicCyclotomicChar σ.1 = -1 from e, Units.val_neg, Units.val_one, map_neg, map_one, ← pow_succ, o, pow_mul, h, one_pow]
theorem tt_odd (l2 : l ≠ 2) (h : IsPrimitiveRoot ζ (l ^ m)) {a : ℕ} (e : ζ ^ a = ζ⁻¹ ^ a) : ζ ^ a = 1 := by
  have z := h.ne_zero (pow_ne_zero _ hl.1.ne_zero)
  rw [h.pow_eq_one_iff_dvd]
  refine (Nat.coprime_two_right.2 (hl.1.odd_of_ne_two l2).pow).dvd_of_dvd_mul_left ((h.pow_eq_one_iff_dvd _).1 ?_)
  rw [two_mul, pow_add]
  nth_rw 1 [e]
  rw [← mul_pow, inv_mul_cancel₀ z, one_pow]
theorem tt_mv (h : IsPrimitiveRoot ζ (l ^ m)) (n : α ≠ 0) {q : ℚ_[l]} (e : α ^ l ^ m = algebraMap _ _ q) (σ : padicAbsGaloisGroup l) : ∃ a : ℕ, σ α = ζ ^ a * α :=
  exists_eq_primitiveRoot_pow_mul_of_pow_eq₃ (pow_ne_zero _ hl.1.ne_zero) h n (by rw [← map_pow, e, σ.commutes])
theorem kummer_norm_eq_zpow_of_inertia_fixes (l2 : l ≠ 2) (h : IsPrimitiveRoot ζ (l ^ m)) (n : α ≠ 0) {q : ℚ_[l]} (e : α ^ l ^ m = algebraMap _ _ q) (f : ∀ σ ∈ padicInertiaSubgroup l, σ ζ = ζ → σ α = α) : ∃ j : ℤ, ‖α‖ = (l : ℝ) ^ j := by
  have n0 := pow_ne_zero m hl.1.ne_zero
  have z := h.ne_zero n0
  obtain ⟨s, ms, hs⟩ := tt_inv h.pow_eq_one
  obtain ⟨a, ha⟩ := tt_mv h n e s
  obtain ⟨t, ht⟩ : Odd (l ^ m) := (hl.1.odd_of_ne_two l2).pow
  obtain ⟨b, hb⟩ : ∃ b, b = ζ ^ (a * (t + 1)) * α := ⟨_, rfl⟩
  have b0 : b ≠ 0 := hb ▸ mul_ne_zero (pow_ne_zero _ z) n
  have sb : s b = b := by
    have : ζ ^ (a * (t + 1)) * ζ ^ (a * (t + 1)) = ζ ^ a := by
      rw [← pow_add, show a * (t + 1) + a * (t + 1) = l ^ m * a + a by rw [ht]; ring, pow_add, pow_mul, h.pow_eq_one, one_pow, one_mul]
    rw [hb, map_mul, map_pow, hs, ha, ← this, inv_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ z)]
  have nz : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, h.pow_eq_one, norm_one])
  rw [show ‖α‖ = ‖b‖ by simp [hb, nz]]
  refine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds l) b ?_ b0
  rw [← InfiniteGalois.fixedField_fixingSubgroup (maxUnramified l)]
  rintro ⟨τ, mτ⟩
  show τ b = b
  obtain ⟨j, hj⟩ := tt_mv h b0 (q := q) (by rw [hb, mul_pow, ← pow_mul, mul_comm _ (l ^ m), pow_mul, h.pow_eq_one, one_pow, one_mul, e]) τ
  have k : ∀ x, ((s * τ)⁻¹ * (τ * s)) x = x ↔ τ (s x) = s (τ x) := fun x => (s * τ).symm_apply_eq
  have k1 := (k ζ).2 (by rw [hs, map_inv₀, padicCyclotomicChar_bar m ζ h.pow_eq_one τ, map_pow, hs, inv_pow])
  have k2 := (k b).1 (by rw [hb, map_mul, map_pow, k1, f _ (mul_mem (inv_mem (mul_mem ms mτ)) (mul_mem mτ ms)) k1])
  rw [sb, hj, map_mul, map_pow, hs, sb] at k2
  rw [hj, tt_odd l2 h (mul_right_cancel₀ b0 k2), one_mul]
theorem tt_gal (l2 : l ≠ 2) (h : IsPrimitiveRoot ζ (l ^ m)) (n : α ≠ 0) {q q' : ℚ_[l]} {k : ℕ} (e : α ^ l ^ m = algebraMap _ _ q) (r : ρ ^ 2 = algebraMap _ _ q' * (ζ ^ k - 1))
    (f : ¬ ∀ σ ∈ padicInertiaSubgroup l, σ ζ = ζ → σ α = α) : ∃ σ ∈ padicInertiaSubgroup l, ∃ s ∈ padicInertiaSubgroup l, ∃ c : Fin 2 → ℕ, σ ζ = ζ ∧ s ζ = ζ⁻¹ ∧ ¬ c 0 ≡ c 1 [MOD l ^ m] ∧
      ∀ i τ, τ = ![1, s] i * σ ^ 2 * (![1, s] i)⁻¹ → τ ζ = ζ ∧ τ ρ = ρ ∧ τ α = ζ ^ c i * α := by
  have n0 := pow_ne_zero m hl.1.ne_zero
  have z := h.ne_zero n0
  push Not at f
  obtain ⟨σ, mσ, hσ, ne⟩ := f
  obtain ⟨s, ms, hs⟩ := tt_inv h.pow_eq_one
  obtain ⟨a, ha⟩ := tt_mv h n e σ
  have iv : ζ ^ (l ^ m - 1) = ζ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero n0), h.pow_eq_one])
  have key : ∀ τ : padicAbsGaloisGroup l, τ ζ = ζ → (τ ^ 2) ζ = ζ ∧ (τ ^ 2) ρ = ρ := fun τ o => by
    rw [sq, AlgEquiv.mul_apply, AlgEquiv.mul_apply, o, o]
    refine ⟨rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show τ ρ ^ 2 = ρ ^ 2 by rw [← map_pow, r, map_mul, τ.commutes, map_sub, map_pow, o, map_one]) with x | x
    · rw [x, x]
    · rw [x, map_neg, x, neg_neg]
  have h2 := algEquiv_pow_apply_eq_pow_mul₂ σ (by rw [map_pow, hσ]) ha 2
  rw [← pow_mul] at h2
  refine ⟨σ, mσ, s, ms, ![a * 2, (l ^ m - 1) * (a * 2)], hσ, hs, fun c => ne ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have h1 : ζ ^ (a * 2) = ζ ^ ((l ^ m - 1) * (a * 2)) := by
      rw [pow_eq_pow_mod _ h.pow_eq_one, show a * 2 % l ^ m = _ from c, ← pow_eq_pow_mod _ h.pow_eq_one]
      rfl
    rw [pow_mul ζ (l ^ m - 1), iv] at h1
    have h3 := tt_odd l2 h h1
    rw [ha, tt_odd l2 h (a := a) (by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rwa [← sq, ← pow_mul])), one_mul]
  · rintro τ rfl
    simpa using ⟨(key σ hσ).1, (key σ hσ).2, h2⟩
  · rintro τ rfl
    have si : s⁻¹ ζ = ζ⁻¹ := s.symm_apply_eq.2 (by rw [map_inv₀, hs, inv_inv])
    obtain ⟨k1, k2⟩ := key (s * σ * s⁻¹) (by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, si, map_inv₀, hσ, map_inv₀, hs, inv_inv])
    rw [conj_pow] at k1 k2
    obtain ⟨b, hb⟩ := tt_mv h n e s⁻¹
    refine ⟨k1, k2, ?_⟩
    show s ((σ ^ 2) (s⁻¹ α)) = ζ ^ ((l ^ m - 1) * (a * 2)) * α
    rw [hb, map_mul, map_pow, (key σ hσ).1, h2, mul_left_comm, ← hb, map_mul, map_pow, hs, pow_mul ζ, iv]
    exact congrArg _ (s.apply_symm_apply α)
omit hl in
theorem tt_iter {F : Type} [Field F] (g : RingAut F) {η A : F} (hη : g η = η) (h : g A = η * A) (a : ℕ) : (g ^ a) A = η ^ a * A := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, hη, h]; ring
omit hl in
theorem tt_rel {F : Type} [Field F] {X u y y' : F} {n β c k : ℕ} (u0 : u ≠ 0) (u1 : u - 1 ≠ 0) (uX : u - X ≠ 0) (e : X ^ c * y ^ n * (u - 1) = u ^ β * (u - X))
    (e' : X ^ c * y' ^ n * (X * u⁻¹ - 1) = (X * u⁻¹) ^ β * (X * u⁻¹ - X)) (r : X ^ k * y' * y = 1) : (X ^ c) ^ 2 = X ^ β * X * (X ^ k) ^ n := by
  have r' : (X ^ k) ^ n * y' ^ n * y ^ n = 1 := by rw [← mul_pow, ← mul_pow, r, one_pow]
  have v : u ^ β * u⁻¹ ^ β = 1 := by rw [← mul_pow, mul_inv_cancel₀ u0, one_pow]
  have a : X ^ c * y' ^ n * (u - X) = X ^ β * u⁻¹ ^ β * X * (u - 1) := by
    rw [mul_pow] at e'
    have w := mul_inv_cancel₀ u0
    linear_combination (-u) * e' + (X ^ c * y' ^ n * X - X ^ β * u⁻¹ ^ β * X) * w
  apply mul_right_cancel₀ (mul_ne_zero u1 uX)
  linear_combination (-(X ^ c) ^ 2 * (u - 1) * (u - X)) * r' + (X ^ k) ^ n * X ^ c * y ^ n * (u - 1) * a + (X ^ k) ^ n * X ^ β * u⁻¹ ^ β * X * (u - 1) * e
    + (X ^ k) ^ n * X ^ β * X * (u - 1) * (u - X) * v
end ProPGrothendieck.FourPuncturedLine.A
