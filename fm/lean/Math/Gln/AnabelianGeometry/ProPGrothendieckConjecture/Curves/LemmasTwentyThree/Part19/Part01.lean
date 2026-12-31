import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part40
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (mem_Lk_iff isOpen_Lk)
open AbsoluteGrothendieck.L0 (Qb)
open Polynomial in
theorem norm_one_sub_primitiveRoot_pow_totient {p s : ℕ} [hp : Fact p.Prime] {ζ : Qb p} (h : IsPrimitiveRoot ζ (p ^ (s + 1))) : ‖1 - ζ‖ ^ (p ^ (s + 1)).totient = ‖(p : Qb p)‖ := by
  have n0 := pow_pos hp.1.pos (s + 1)
  have : NeZero (p ^ (s + 1)) := ⟨n0.ne'⟩
  have le : ∀ {a b : Qb p}, IsPrimitiveRoot a (p ^ (s + 1)) → IsPrimitiveRoot b (p ^ (s + 1)) → ‖1 - b‖ ≤ ‖1 - a‖ := fun {a b} u v => by
    obtain ⟨i, -, rfl⟩ := u.eq_pow_of_pow_eq_one v.pow_eq_one
    exact i.rec (by simp) fun i ih => (congrArg norm (by rw [pow_succ]; ring)).trans_le ((IsUltrametricDist.norm_add_le_max (1 - a) (a * (1 - a ^ i))).trans (max_le le_rfl (by rwa [norm_mul, (u.isOfFinOrder n0.ne').norm_eq_one, one_mul])))
  rw [← eval_one_cyclotomic_prime_pow (R := Qb p) s, cyclotomic_eq_prod_X_sub_primitiveRoots h, eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun a m => by simpa using (le ((mem_primitiveRoots n0).1 m) h).antisymm (le h ((mem_primitiveRoots n0).1 m))
theorem baseLemma_of (sp : CuspidalOneStepLemma) (cl : ClustersLemma) : BaseLemma := by
  intro p hp Y T v D x₀ fl na cv x1 x2 ζ γ r S V z mk t re ke W x τ dk w1 w2 b0 m pm
  replace sp := sp p Y T v D x₀ fl na cv x1 x2 ζ γ r S V z mk t re ke W x τ dk w1 w2 b0
  replace cl := cl p Y T v D x₀ fl na cv x1 x2 ζ γ r S V z mk t re ke W x τ dk w1 w2 b0
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  have p0 := one_pos.trans p1
  have p2 := sub_pos.2 p1
  have c1 : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_pred hp.1.pos]
  have π : ∀ s, ‖ζ (s + 1) - 1‖ = (p : ℝ) ^ (-((p : ℝ) ^ s * (p - 1))⁻¹) := fun s => (pow_left_inj₀ (norm_nonneg _) (by positivity) (Nat.totient_pos.2 (pow_pos hp.1.pos (s + 1))).ne').1 (by
    rw [norm_sub_rev, norm_one_sub_primitiveRoot_pow_totient (z _).1, ← Real.rpow_mul_natCast p0.le, Nat.totient_prime_pow_succ hp.1, Nat.cast_mul, c1, Nat.cast_pow, neg_mul, inv_mul_cancel₀ (by positivity), Real.rpow_neg_one, ← cv, map_natCast, s0_nat cv, Padic.norm_p])
  have st : ∀ (B : OpenSubgroup Y.Q) (s e : B.toSubgroup →* _) J C (u c u' c' : ℝ), IsBaseWithClosedClass S t s T v D ζ W x C (p ^ u) τ → HasClassOfRelativeSize S t J e T v D ζ W x C (p ^ u) (p ^ c) → J.Nonempty ∨ e = s → -1 ≤ c → c' * p = c → u' = 1 + c' * (p - 1) + u → ∃ (O : OpenSubgroup Y.Q) (s' e' : O.toSubgroup →* _),
      O = CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 ∧ nb S O + (p - 1) * J.card = p * nb S B ∧ IsBaseWithClosedClass S t s' T v D ζ W x (C + 1) (p ^ u') τ ∧ HasClassOfRelativeSize S t J e' T v D ζ W x (C + 1) (p ^ u') (p ^ c') ∧ (e = s → e' = s') ∧ ∀ (d : B.toSubgroup) d', d'.1 = d.1 → e' d' ^ p = e d := fun B s e J C u c u' c' a b j l f g => by
    obtain ⟨n, s', e', o⟩ := sp B s e J C _ _ (p ^ u') (p ^ c') a b j (by
      rw [π 0, ← Real.rpow_mul_natCast p0.le]
      exact Real.rpow_lt_rpow_of_exponent_lt p1 (l.trans_lt' (by rw [pow_zero, one_mul, neg_mul, neg_lt_neg_iff, one_lt_inv_mul₀ p2]; exact sub_one_lt _))) (by rw [← Real.rpow_mul_natCast p0.le, f])
      (by rw [← Real.rpow_mul_natCast p0.le, g, Real.rpow_add p0, Real.rpow_add p0, Real.rpow_one, c1])
    exact ⟨⟨_, isOpen_Lk b.2.2.1.2.1 1⟩, s', e', rfl, n, o⟩
  have lv : ∀ (B : OpenSubgroup Y.Q) (s : B.toSubgroup →* _) C (u : ℝ), IsBaseWithClosedClass S t s T v D ζ W x C (p ^ u) τ → ∀ n : ℕ, ∃ (O : OpenSubgroup Y.Q) (s' : O.toSubgroup →* _), O = CurveTowers.T.B.CharacterLevelSubgroup₂ s n ∧ nb S O = p ^ n * nb S B ∧ IsBaseWithClosedClass S t s' T v D ζ W x (C + n) (p ^ (n + u)) τ ∧
      ∀ (d : B.toSubgroup) d', d'.1 = d.1 → s' d' ^ p ^ n = s d := fun B s C u a n => by
    induction n with
    | zero => exact ⟨B, s, Subgroup.ext fun d => by simp [mem_Lk_iff], by simp, by simpa using a, fun d d' o => by simp [Subtype.ext o]⟩
    | succ n ih =>
      obtain ⟨O, s', e, b, c, f⟩ := ih
      obtain ⟨O', s'', _, e', b', c', -, g, f'⟩ := st O s' s' ∅ _ _ 0 ((n + 1 : ℕ) + u) 0 c (Real.rpow_zero _ ▸ c.2.2.1) (.inr rfl) (by simp) (by simp) (by push_cast; ring)
      obtain rfl := g rfl
      have k : ∀ (d : B.toSubgroup) d', d'.1 = d.1 → ((p : ℤ_[p]) ^ (n + 1) ∣ (s d).toAdd ↔ (p : ℤ_[p]) ^ 1 ∣ (s' d').toAdd) := fun d d' o => by rw [← f d d' o, add_comm n, ← pow_add_dvd_toAdd_pow_prime_pow_iff s' 1 n]; rfl
      refine ⟨O', _, e'.trans (Subgroup.ext fun d => ?_), by simpa [b, pow_succ', mul_assoc] using b', c', fun d d' o => by rw [pow_succ', pow_mul, f' ⟨d', map_subtype_le _ (e'.le d'.2)⟩ d' rfl, f d _ o]⟩
      rw [mem_Lk_iff, mem_Lk_iff]
      exact ⟨fun ⟨a, b⟩ => ⟨map_subtype_le _ (e.le a), (k _ ⟨d, a⟩ rfl).2 b⟩, fun ⟨a, b⟩ => ⟨e.ge ((mem_Lk_iff _ _ _).2 ⟨a, (pow_dvd_pow _ n.le_succ).trans b⟩), (k ⟨d, a⟩ _ rfl).1 b⟩⟩
  have cj : ∀ (B : OpenSubgroup Y.Q) (s : B.toSubgroup →* _) C (u : ℝ), IsBaseWithClosedClass S t s T v D ζ W x C (p ^ u) τ → ∀ (N b j : ℕ), b ≠ 0 → b ≤ N → j ≠ 0 → j < p → ∃ O ≤ B, ∃ (s' e : O.toSubgroup →* _) (J : _), J.card = j + 1 ∧ nb S O = p ^ N * nb S B ∧
      IsBaseWithClosedClass S t s' T v D ζ W x (C + N) (p ^ (N + u)) τ ∧ HasClassOfRelativeSize S t J e T v D ζ W x (C + N) (p ^ (N + u)) (‖ζ b - 1‖ ^ j) := fun B s C u a N b j b0 l j0 j1 => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
    obtain ⟨O, s', e, f, c, -⟩ := lv B s C u a n
    obtain ⟨J, g, i, k⟩ := cl O s' _ _ (j + 1) b b0 c (by omega) j1
    obtain ⟨⟨_, o⟩, s'', rfl, f', c', -⟩ := lv O s' _ _ c b
    rw [← Real.rpow_natCast, ← Real.rpow_add p0] at k
    rw [← add_assoc, Nat.cast_add, add_comm (n : ℝ), add_assoc (b : ℝ)]
    exact ⟨⟨_, o⟩, (map_subtype_le _).trans (e.le.trans (map_subtype_le _)), s'', g, J, i, by rw [f', f, add_comm n, pow_add, mul_assoc], c', k⟩
  have n1 : nb S ⊤ = 1 := Nat.card_eq_one_iff_unique.2 ⟨⟨Quotient.mk''_surjective.forall₂.2 fun a b => (CompatibilityTheory.DoubleCoset.eq ⊤ (S.c 0).toMonoidHom.range a b).2 ⟨b * a⁻¹, trivial, 1, one_mem _, by simp⟩⟩, ⟨Quotient.mk'' 1⟩⟩
  have tw : ∀ i : ℕ, ∃ (B : OpenSubgroup Y.Q) (s e : B.toSubgroup →* _) (J : _), J.card = p ∧ nb S B = p ∧ (∀ q, CuspIsIndexedIn S B J 0 q) ∧ (∀ q y, q * S.c 0 (ofAdd y) * q⁻¹ ∈ B → (p : ℤ_[p]) ^ i ∣ y) ∧
      IsBaseWithClosedClass S t s T v D ζ W x (1 + i) (p ^ (i + ((p : ℝ) ^ i)⁻¹)) τ ∧ HasClassOfRelativeSize S t J e T v D ζ W x (1 + i) (p ^ (i + ((p : ℝ) ^ i)⁻¹)) (p ^ (-((p : ℝ) ^ i)⁻¹)) := fun i => by
    induction i with
    | zero =>
      obtain ⟨O, -, s, e, J, a, b, c, d⟩ := cj ⊤ τ 0 0 (Real.rpow_zero _ ▸ b0) 1 1 (p - 1) one_ne_zero le_rfl (Nat.sub_ne_zero_of_lt hp.1.one_lt) (Nat.sub_one_lt hp.1.ne_zero)
      rw [Nat.sub_add_cancel hp.1.one_le] at a
      replace b : nb S O = p := b.trans ((congrArg (p ^ 1 * ·) n1).trans (by simp))
      rw [π 0, ← Real.rpow_mul_natCast p0.le, c1, pow_zero, one_mul, neg_mul, inv_mul_cancel₀ p2.ne'] at d
      have : Finite (DoubleCoset.Quotient (O.toSubgroup : Set Y.Q) (S.c 0).toMonoidHom.range) := Nat.finite_of_card_ne_zero (b.trans_ne hp.1.ne_zero)
      refine ⟨O, s, e, J, a, b, fun q => ?_, by simp, by simpa using c, by simpa using d⟩
      obtain ⟨y, o⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun y : J => DoubleCoset.mk O.toSubgroup (S.c 0).toMonoidHom.range y) (fun y y' o => ((CompatibilityTheory.DoubleCoset.eq ..).1 o).elim fun u ⟨i, _, ⟨c, rfl⟩, o⟩ =>
        Subtype.ext (d.1 y y.2 y' y'.2 ⟨rfl, y, Finset.mem_singleton_self _, u, i, c, o⟩).symm) (b.trans (by simp [a])).le).2 (DoubleCoset.mk _ _ q)
      obtain ⟨u, i, _, ⟨c, rfl⟩, o⟩ := (CompatibilityTheory.DoubleCoset.eq ..).1 o
      exact ⟨rfl, y, y.2, u, i, c, o⟩
    | succ i ih =>
      obtain ⟨B, s, e, J, a, b, k, dv, c, d⟩ := ih
      obtain ⟨O, s', e', f, b', c', d', -⟩ := st B s e J _ _ _ ((i + 1 : ℕ) + ((p : ℝ) ^ (i + 1))⁻¹) (-((p : ℝ) ^ (i + 1))⁻¹) c d (.inl (Finset.card_pos.1 (hp.1.pos.trans_eq a.symm))) (neg_le_neg (inv_le_one_of_one_le₀ (one_le_pow₀ p1.le))) (by field_simp; ring) (by push_cast; field_simp; ring)
      refine ⟨O, s', e', J, a, by rw [a, b, Nat.sub_one_mul] at b'; have := Nat.le_mul_self p; omega, fun q => f ▸ Kp_Lk_one_of_Rz d.2.1 (k q), fun q y o => by_contra fun n => ?_, c', d'⟩
      obtain ⟨w, rfl⟩ := dv q y (map_subtype_le _ (f.le o))
      obtain ⟨w, rfl⟩ : IsUnit w := by_contra fun l => n (pow_succ (p : ℤ_[p]) i ▸ mul_dvd_mul_left _ ((PadicInt.norm_lt_one_iff_dvd w).1 (PadicInt.not_isUnit_iff.1 l)))
      obtain ⟨-, y, j, u, l, g, rfl⟩ := Kp_Lk_one_of_Rz d.2.1 (k q)
      obtain ⟨h, y', h1, h2⟩ := d.2.1.2 y j
      obtain ⟨w', hw⟩ := dv y y'.toAdd (h1 ▸ h.2)
      have := mul_mem (mul_mem (inv_mem l) (f.le (conj_cusp_ofAdd_mul_mem O.isClosed o (w' * w⁻¹.1)))) l
      rw [mul_left_comm, Units.inv_mul_cancel_right, ← hw, ofAdd_toAdd, mul_assoc (u * y), ← map_mul, mul_comm g, map_mul] at this
      exact (h2.map PadicInt.toZMod).ne_zero ((mem_Lk_one_iff_toZMod_eq_zero h).1 (by simpa [h1, mul_assoc] using this))
  have g2 := re.1
  obtain ⟨h, rfl⟩ : ∃ h, γ = h + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨c, pc⟩ := hp.1.odd_of_ne_two Y.odd
  have c0 : 0 < 2 * c := by have := hp.1.one_lt; omega
  have jl := Nat.mod_lt (2 * h + 2) c0
  obtain ⟨N, n2, n3, n4⟩ := Nat.forall_exists_prime_gt_and_modEq (m + 2 * h + 6 * c + 3) (q := 2 * (2 * c)) (a := 2 * c * ((2 * h + 2) / (2 * c) + 1) + 1) (by omega) (Nat.Coprime.mul_right (by simp [mul_assoc]) (by simp))
  rw [mul_add_one, ← Nat.sub_eq_of_eq_add (Nat.div_add_mod (2 * h + 2) (2 * c)).symm] at n4
  have jl' := Nat.mod_le (2 * h + 2) (2 * c)
  obtain ⟨y, n5⟩ := (Nat.modEq_iff_dvd' (b := N) (by omega)).1 n4.symm
  obtain ⟨y, rfl⟩ : ∃ l, y = l + 1 := ⟨y - 1, by have : y ≠ 0 := (by rintro rfl; omega); omega⟩
  obtain ⟨j, hj⟩ : ∃ j, j + (2 * h + 2) % (2 * c) = 2 * c := ⟨_, Nat.sub_add_cancel jl.le⟩
  refine ⟨j, by omega, by omega, fun a a0 k k0 pa => ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a0
  replace pa : (p : ZMod m) ^ (a + 1) = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 pa
  obtain ⟨B, s, -, -, -, b1, -, dv, b2, -⟩ := tw (a + 1)
  have tu : ∀ l : ℕ, ∃ O ≤ B, ∃ (s : O.toSubgroup →* _) (C : ℕ), (p : ZMod m) ^ C = 1 ∧ (nb S O : ZMod m) = 1 - l * (2 * c * 2) ∧ IsBaseWithClosedClass S t s T v D ζ W x C (p ^ (2 * a + 1 + l * (2 * a + 2) + (1 - l) * ((p : ℝ) ^ (a + 1))⁻¹)) τ := fun l => by
    induction l with
    | zero =>
      obtain ⟨O, s', e, f, g, -⟩ := lv B s _ _ b2 a
      exact ⟨O, e.le.trans (map_subtype_le _), s', 1 + (a + 1) + a, by rw [show 1 + (a + 1) + a = (a + 1) * 2 by ring, pow_mul, pa, one_pow], by simp [f, b1, ← pow_succ, pa], by convert g using 2; push_cast; ring⟩
    | succ l ih =>
      obtain ⟨O, le, s, C, i1, i2, i3⟩ := ih
      obtain ⟨O', le', s', e, J, j1, j2, j3, j4⟩ := cj O s _ _ i3 (2 * a + 1) (a + 1) 1 a0 (by omega) one_ne_zero hp.1.one_lt
      rw [pow_one, π] at j4
      obtain ⟨U, s'', -, f, b', c', -⟩ := st O' s' e J _ _ _ _ (-((p : ℝ) ^ (a + 1) * (p - 1))⁻¹) j3 j4 (.inl (Finset.card_pos.1 (by omega))) (neg_le_neg (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p1.le)
        (c1 ▸ Nat.one_le_cast.2 (by omega))))) (by field_simp; ring) rfl
      have u : (p : ZMod m) ^ (2 * a + 1 + 1) = 1 := by rw [show 2 * a + 1 + 1 = (a + 1) * 2 by ring, pow_mul, pa, one_pow]
      refine ⟨U, (f.le.trans (map_subtype_le _)).trans (le'.trans le), s'', C + (2 * a + 1) + 1, by rw [add_assoc, pow_add, i1, u, mul_one], ?_, by convert c' using 2; push_cast; field_simp; ring⟩
      rw [j1, j2, ← mul_assoc, ← pow_succ', show p - 1 = 2 * c by omega] at b'
      have := congrArg (Nat.cast (R := ZMod m)) b'
      push_cast at this ⊢
      linear_combination this + i2 + nb S O * u
  obtain ⟨O, le, s, C, i1, i2, i3⟩ := tu (p ^ (a + 1) * y + 1)
  obtain ⟨O', le', s', e, J, j1, j2, j3, j4⟩ := cj O s _ _ i3 ((a + 1) * k) k j k0 (Nat.le_mul_of_pos_left k a.succ_pos) (by omega) (by omega)
  obtain ⟨Z, hZ⟩ := Nat.exists_eq_add_of_le (show y ≤ (a + 1) * k + (2 * a + 1 + (p ^ (a + 1) * y + 1) * (2 * a + 2)) by nlinarith [Nat.le_mul_of_pos_left y (pow_pos hp.1.pos (a + 1))])
  have : (((a + 1) * k : ℕ) + (2 * a + 1 + (p ^ (a + 1) * y + 1 : ℕ) * (2 * a + 2) + (1 - (p ^ (a + 1) * y + 1 : ℕ)) * ((p : ℝ) ^ (a + 1))⁻¹) : ℝ) = Z := by
    have := congrArg (Nat.cast (R := ℝ)) hZ
    push_cast at this ⊢
    linear_combination this - y * mul_inv_cancel₀ (pow_pos p0 (a + 1)).ne'
  rw [this, Real.rpow_natCast] at j3 j4
  refine ⟨O', s', e, J, _, Z, j1, j3, j4, fun q w o => dv q w (le (le' o)), ((ZMod.coe_int_isUnit_iff_isCoprime _ m).1 ?_).symm⟩
  convert (ZMod.isUnit_prime_iff_not_dvd (n := m) n3).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero fun o : m = 0 => pm (o ▸ dvd_zero p)) (by omega)) using 1
  rw [show N = 2 * h + 3 + j + 2 * (2 * c) * (y + 1) by omega, j2]
  push_cast at i2 ⊢
  rw [i2, pow_add, pow_mul, pa, i1]
  ring
end ProPGrothendieck.CurveTowers.W
