import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.ShtukaEquation

namespace ArthurParameters.Spectator.Surface.Power

open Function Polynomial Sum

noncomputable section

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (P : Power k) {u u' t : R} {n : ℕ}

def param (u : R) : R := u - P.frob (P.frob u)

def drinfeld (u w : R) : R := P.frob (P.frob w) - P.param u * P.frob w - w

def Step (u u' : R) : Prop := (u' - P.frob u) * (P.frob u' - u) = 1

def Hermitian (u : R) : Prop := ∃ y, P.frob y + y = P.frob u * u

def Chain (u t : R) (n : ℕ) : Prop :=
  t * (P.frob t - P.param u) = 1 ∧ ∃ w, (P.drinfeld u)^[n] w ≠ 0 ∧ P.frob ((P.drinfeld u)^[n] w) = t * (P.drinfeld u)^[n] w

theorem exists_trace [IsAlgClosed k] (c : k) : ∃ y : R, P.frob y + y = algebraMap k R c := by
  obtain ⟨y, h⟩ := IsAlgClosed.eval_surjective (p := (X ^ P.q + X : k[X])) (by rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [P.one_lt]) c
  exact ⟨algebraMap k R y, by simp [← h, frob_apply]⟩

variable {P}

theorem Step.hermitian [IsAlgClosed k] (h : P.Step u u') : P.Hermitian u → P.Hermitian u' := fun ⟨y, e⟩ => by
  obtain ⟨c, hc⟩ := P.exists_trace (R := R) 1
  rw [map_one] at hc
  unfold Step at h
  exact ⟨u * u' - y + c, by rw [map_add, map_sub, map_mul]; linear_combination hc - e - h⟩

theorem Step.associated (h : P.Step u u') : Associated (P.param u) (P.param u') := by
  have f := congr(P.frob $h)
  simp only [map_mul, map_sub, map_one] at f
  have : P.param u * (u' - P.frob u) = P.param u' * (P.frob u' - P.frob (P.frob u)) := by unfold Step at h; unfold param; linear_combination f - h
  exact (associated_mul_unit_right _ _ (.of_mul_eq_one _ h)).trans (this ▸ associated_mul_unit_left _ _ (.of_mul_eq_one _ f))

theorem Step.isIntegral {A : Type} [CommRing A] [Nontrivial A] [Algebra A R] {u' : A} (h : P.Step u (algebraMap A R u')) : IsIntegral A u := by
  have m := (monic_X_pow_sub_C u' P.ne_zero).mul (monic_X_sub_C (u' ^ P.q))
  refine .of_aeval_monic m (by rw [(monic_X_pow_sub_C u' P.ne_zero).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C]; simp) ?_
  convert isIntegral_one (R := A) (B := R) using 1
  rw [← h]; simp [frob_apply]; ring

variable [IsDomain R]

theorem Chain.exists_finset {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (h : P.Chain u t n) (pole : 1 < v t) :
    ∃ s : Finset R, s.card = n ∧ ∀ u' ∈ s, Relation.ReflTransGen P.Step u u' ∧ v (P.param u') ≤ v t := by
  classical
  have small {t t' : R} (e : t * t' = 1) (l : 1 < v t) : v t' < 1 := by
    rw [eq_inv_of_mul_eq_one_right (a := v t) (b := v t') (by rw [← map_mul, e, map_one])]
    exact inv_lt_one_of_one_lt₀ l
  induction n generalizing u t with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨inv, w, ne, e⟩ := h
    obtain ⟨t', x⟩ : ∃ t', P.param u = P.frob t - t' := ⟨_, (sub_sub_cancel ..).symm⟩
    rw [x, sub_sub_cancel] at inv
    have inv' : P.frob t * P.frob t' = 1 := by rw [← map_mul, inv, map_one]
    obtain ⟨u', step, x'⟩ : ∃ u', P.Step u u' ∧ P.param u' = t - P.frob t' := by
      have f := congr(P.frob $x)
      simp only [param, map_sub] at x f
      exact ⟨P.frob u + t, by rw [Step, map_add]; linear_combination inv - t * x, by simp only [param, map_add]; linear_combination f⟩
    have dual (w) : P.drinfeld u w = P.frob (P.frob w - t * w) + t' * (P.frob w - t * w) := by
      rw [drinfeld, x, map_sub, map_mul]; linear_combination w * inv
    have semi : Semiconj (fun w => P.frob w - t * w) (P.drinfeld u) (P.drinfeld u') := fun w => by
      simp only [dual]
      generalize P.frob w - t * w = w
      rw [drinfeld, x', map_add, map_mul]; linear_combination -w * inv
    have it := semi.iterate_right n w
    rw [iterate_succ_apply', dual, it] at ne e
    generalize hw : (P.drinfeld u')^[n] (P.frob w - t * w) = w₁ at *
    obtain ⟨t₁, h₁⟩ : ∃ t₁, P.frob w₁ = t₁ * w₁ := dvd_iff_exists_eq_mul_left.1 (dvd_pow_self _ P.ne_zero)
    rw [h₁, ← add_mul] at ne e
    rw [map_mul, h₁, ← mul_assoc, ← mul_assoc, mul_left_inj' (right_ne_zero_of_mul ne)] at e
    have inv₁ : t₁ * (P.frob t₁ - P.param u') = 1 := by rw [map_add] at e; rw [x']; linear_combination e + inv
    have pole₁ : 1 < v t₁ := not_le.1 fun l => by
      have : v t * v (t₁ + t') ≤ v (t₁ + t') := by
        rw [← map_mul, ← e, map_mul, frob_apply, map_pow]
        exact (mul_le_of_le_one_right' l).trans (pow_le_of_le_one (by simp) (v.map_add_le l (small inv pole).le) P.ne_zero)
      have unit : IsUnit (t₁ + t') := by
        obtain ⟨d, hd⟩ : t₁ + t' ∣ P.frob (t₁ + t') := dvd_pow_self _ P.ne_zero
        obtain ⟨d, hd⟩ : (t₁ + t') ^ 2 ∣ P.frob (t₁ + t') := pow_dvd_pow _ P.one_lt
        exact .of_mul_eq_one (d * t₁ * t') (mul_left_cancel₀ (left_ne_zero_of_mul ne) (by rw [hd] at e; linear_combination t' * e + (t₁ + t') * inv))
      exact this.not_gt (lt_mul_left (zero_lt_iff.2 (unit.map v).ne_zero) pole)
    have a : v (P.param u') = v t := x' ▸ v.map_sub_eq_of_lt_left ((small inv' (by rw [frob_apply, map_pow]; exact one_lt_pow₀ pole P.ne_zero)).trans pole)
    have b : v t₁ < v (P.param u') := by
      have : v t₁ < v (P.frob t₁) := by rw [frob_apply, map_pow]; exact lt_self_pow₀ pole₁ P.one_lt
      rwa [← v.map_sub_eq_of_lt_left (((small inv₁ pole₁).trans pole₁).trans this), sub_sub_cancel] at this
    obtain ⟨s, rfl, H⟩ := ih ⟨inv₁, _, hw ▸ right_ne_zero_of_mul ne, hw ▸ h₁⟩ pole₁
    exact ⟨insert u' s, Finset.card_insert_of_notMem fun m => (H _ m).2.not_gt b,
      Finset.forall_mem_insert .. |>.2 ⟨⟨.single step, a.le⟩, fun _ m => ⟨.head step (H _ m).1, (H _ m).2.trans (a ▸ b.le)⟩⟩⟩

theorem Chain.many (h : P.Chain u t n) (tr : ¬ IsIntegral k (P.param u)) : ∃ s : Finset R, s.card = n ∧ ∀ u' ∈ s, Relation.ReflTransGen P.Step u u' := by
  let K := FractionRing R
  obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := algebraMap R K t) (R := (integralClosure k K).toSubring) fun i => by
    have i : IsIntegral k t := (isIntegral_algHom_iff (IsScalarTower.toAlgHom k R K) (IsFractionRing.injective R K)).1 i
    have := (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul_eq_one h.1)) i.isAlgebraic (h.1.symm ▸ isAlgebraic_one)).isIntegral
    exact tr (by simpa [frob_apply] using (i.pow P.q).sub this)
  obtain ⟨s, e, H⟩ := h.exists_finset (V.valuation.comap (algebraMap R K)) (not_le.1 (mt (V.valuation_le_one_iff _).1 hV))
  exact ⟨s, e, fun _ m => (H _ m).1⟩

variable (P) (n)

instance : NeZero P.p := ⟨P.prime.1.ne_zero⟩

abbrev level : Level P where
  ι := ZMod (2 * P.p ^ (n + 1)) ⊕ Fin 3
  s := (Equiv.subRight 1).sumCongr (.refl _)
  π := Sum.map (· - 1 - 1) ![0, 0, 1]
  c := Sum.elim (-1) ![0, 1, 1]
  π_s := by simp
  c_s := by simp
  o := inr 0
  s_o := rfl
  c_o := rfl
  period := 2 * P.p ^ n

theorem s_iterate (m : ℕ) (i) : (P.level n).s^[m] i = Sum.map (· - (m : ZMod _)) id i := by
  induction m with
  | zero => cases i <;> simp
  | succ m ih => rw [iterate_succ_apply', ih]; cases i <;> simp [sub_sub]

variable [IsAlgClosed k]

theorem exists_prim : ∃ g : _ → k, (P.level n).T 0 0 g = g ∧ (P.level n).Prim g := by
  have it (m) (y : k) : P.frob^[m] y = y ^ P.q ^ m := congrFun (pow_iterate P.q m) y
  have := P.char
  have pos (n) : 2 * P.p ^ n ≠ 0 := NeZero.ne _
  obtain ⟨y, per, ne⟩ : ∃ y : k, IsPeriodicPt P.frob (2 * P.p ^ (n + 1)) y ∧ P.frob^[2 * P.p ^ n] y ≠ y := by
    by_contra! H
    have sep := galois_poly_separable (K := k) P.p (P.q ^ (2 * P.p ^ (n + 1)))
      (dvd_pow (P.eq ▸ dvd_pow_self _ fun h => P.one_lt.ne' (by rw [P.eq, h, pow_zero])) (pos _))
    have := Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots sep)).2 fun y h =>
      (mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero k (pos n) P.one_lt)).2 (by
        simpa [sub_eq_zero, it] using H y ((it ..).trans (by simpa [sub_eq_zero] using isRoot_of_mem_roots h))))
    simp only [IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_pow_sub_X_natDegree_eq k (pos _) P.one_lt] at this
    simp [Nat.pow_le_pow_iff_right P.one_lt, Nat.pow_le_pow_iff_right P.prime.1.one_lt] at this
  have val (m : ℕ) : P.frob^[(m : ZMod (2 * P.p ^ (n + 1))).val] y = P.frob^[m] y := by rw [ZMod.val_natCast, per.iterate_mod_apply]
  refine ⟨fun i => i.2.elim (P.frob^[·.val] y) 1, ?_, rfl, fun e => ne ?_⟩
  · ext ⟨e, i | i⟩
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m + 1 : ℕ) = i := ⟨(i - 1).val, by simp⟩
      rw [elim_inl, val, iterate_succ_apply', ← val]
      simp [Level.T, frob_apply]
    · simp [Level.T]
  · have := congrFun e (true, inl (2 * P.p ^ n : ℕ))
    rw [Level.turn, s_iterate, elim_inl, val] at this
    simpa using this.symm

variable {P n}

theorem many {x : R} {W} (h : (P.level n).T x 0 W = W) (prim : (P.level n).Prim W) (tr : ¬ IsIntegral k x) :
    ∃ u, P.param u = x ∧ P.Hermitian u ∧ ∃ s : Finset R, s.card = n ∧ ∀ u' ∈ s, Relation.ReflTransGen P.Step u u' := by
  have hX (i) : W (true, i) = P.frob (W (false, (P.level n).s i)) := by simpa [Level.T, frob_apply] using (congrFun h (true, i)).symm
  have hY (i) : P.frob (P.frob (W (false, (P.level n).s ((P.level n).s i)))) + (P.level n).c i * (x * P.frob (W (false, (P.level n).π i))) = W (false, i) := by
    rw [← hX]; simpa [Level.T, frob_apply] using congrFun h (false, i)
  have one : W (false, inr 0) = 1 := prim.1
  have a := hY (inr 1)
  have b := hY (inr 2)
  simp [one] at a b
  generalize W (false, inr 1) = u, W (false, inr 2) = y at a b
  obtain rfl : P.param u = x := sub_eq_of_eq_add' a.symm
  refine ⟨u, rfl, ?_, ?_⟩
  · have : IsIntegral k (P.frob y + y - P.frob u * u) := ⟨X ^ P.q - X, monic_X_pow_sub (by simpa using P.one_lt), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_X, ← frob_apply, map_sub, map_add, map_mul]; unfold param at b; linear_combination b⟩
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
    obtain ⟨z, hz⟩ := P.exists_trace (R := R) c
    exact ⟨y - z, by rw [map_sub]; linear_combination -hz - hc⟩
  let f : Module.End ℤ R := (AddMonoidHom.mk' (P.drinfeld u) fun _ _ => by simp only [drinfeld, map_add]; ring).toIntLinearMap
  have it (m : ℕ) (i) : ((f + 1) ^ m) (W (false, inl (i - (2 * m : ℕ)))) = W (false, inl i) := by
    induction m generalizing i with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, show i - (2 * (m + 1) : ℕ) = i - 1 - 1 - (2 * m : ℕ) by push_cast; ring, ih, ← hY (inl i)]
      simp [f, drinfeld, sub_eq_add_neg]
  have pow (m i) : (P.drinfeld u)^[P.p ^ m] (W (false, inl (i - (2 * P.p ^ m : ℕ)))) = W (false, inl i) - W (false, inl (i - (2 * P.p ^ m : ℕ))) := by
    have := P.char
    have := charP_of_injective_algebraMap' k (A := R) P.p
    obtain ⟨r, e⟩ := (Commute.one_right f).exists_add_pow_prime_pow_eq P.prime.1 m
    rw [← it (P.p ^ m) i, e]
    simp [Module.End.pow_apply, f]
  obtain ⟨i, ne⟩ : ∃ i, (P.drinfeld u)^[P.p ^ n] (W (false, inl i)) ≠ 0 := by
    by_contra! H
    have := fun i => sub_eq_zero.1 ((pow n i).symm.trans (H _))
    refine prim.2 (funext fun ⟨e, i⟩ => ?_)
    rw [Level.turn, s_iterate]
    rcases i with i | i
    · cases e
      · exact (this i).symm
      · simpa [hX, sub_right_comm] using congr(P.frob $(this (i - 1))).symm
    · rfl
  have z := pow (n + 1) i
  rw [ZMod.natCast_self, sub_zero, sub_self] at z
  obtain ⟨w, ne, z⟩ : ∃ w, (P.drinfeld u)^[n] w ≠ 0 ∧ P.drinfeld u ((P.drinfeld u)^[n] w) = 0 := by
    by_contra! H
    refine Nat.le_induction (P := fun m _ => (P.drinfeld u)^[m] (W (false, inl i)) ≠ 0) ne (fun m l => ?_) _ (Nat.pow_le_pow_right P.prime.1.pos n.le_succ) z
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.lt_pow_self P.prime.1.one_lt).le.trans l)
    rw [iterate_succ_apply', iterate_add_apply]
    exact H _
  obtain ⟨t, e⟩ : ∃ t, P.frob ((P.drinfeld u)^[n] w) = t * _ := dvd_iff_exists_eq_mul_left.1 (dvd_pow_self _ P.ne_zero)
  refine Chain.many (t := t) ⟨mul_right_cancel₀ ne ?_, w, ne, e⟩ tr
  rw [drinfeld, e, map_mul, e] at z
  linear_combination z

end

end ArthurParameters.Spectator.Surface.Power
