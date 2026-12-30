import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open PowerSeries
structure descendingRingFiltration (R : Type) [Ring R] where
  F : ℕ → AddSubgroup R
  top : ∀ a, a ∈ F 0
  mul : ∀ {i j a b}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)
  anti : ∀ {i j a}, i ≤ j → a ∈ F j → a ∈ F i
section
variable {R : Type} [Ring R] (Φ : descendingRingFiltration R) {g : ℕ}
theorem descendingRingFiltration.l {i b} (a) (h : b ∈ Φ.F i) : a * b ∈ Φ.F i := by simpa using Φ.mul (Φ.top a) h
theorem descendingRingFiltration.r {i a} (b) (h : a ∈ Φ.F i) : a * b ∈ Φ.F i := Φ.mul h (Φ.top b)
theorem descendingRingFiltration.cm {i a a' b b'} (h : a' - a ∈ Φ.F i) (k : b' - b ∈ Φ.F i) : a' * b' - a * b ∈ Φ.F i := by
  rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by noncomm_ring]
  exact add_mem (Φ.r _ h) (Φ.l _ k)
theorem descendingRingFiltration.inv {i} {a a' : Rˣ} (h : a'.1 - a ∈ Φ.F i) : a'⁻¹.1 - a⁻¹.1 ∈ Φ.F i := by
  rw [show a'⁻¹.1 - a⁻¹.1 = -(a'⁻¹.1 * (a'.1 - a) * a⁻¹.1) by simp [mul_sub, sub_mul]]
  exact neg_mem (Φ.r _ (Φ.l _ h))
theorem descendingRingFiltration.mu {i j} {Y Z : Fin g ⊕ Fin g → R} (h : ∀ k, Y k ∈ Φ.F i) (k : ∀ k, Z k ∈ Φ.F j) : mu Y Z ∈ Φ.F (i + j) :=
  sum_mem fun _ _ => sub_mem (Φ.mul (h _) (k _)) (Φ.mul (h _) (k _))
theorem descendingRingFiltration.prod {e n} {c c' w : Fin n → R} (h : ∀ i, c i - 1 ∈ Φ.F 1 ∧ c' i - 1 ∈ Φ.F 1 ∧ w i ∈ Φ.F e ∧ c' i - c i - w i ∈ Φ.F (e + 1)) :
    (List.ofFn c').prod - 1 ∈ Φ.F 1 ∧ (List.ofFn c').prod - (List.ofFn c).prod - ∑ i, w i ∈ Φ.F (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun i => h i.succ
    obtain ⟨h1, h2, h3, h4⟩ := h 0
    simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    refine ⟨by simpa using Φ.cm h2 a, ?_⟩
    have := add_mem (add_mem (Φ.r (List.ofFn fun i => c' i.succ).prod h4) (Φ.mul h3 a)) (add_mem (Φ.l (c 0) b)
      (add_comm 1 e ▸ Φ.mul h1 (sum_mem (t := Finset.univ) fun i _ => (h (Fin.succ i)).2.2.1)))
    convert this using 1
    noncomm_ring
theorem descendingRingFiltration.rel {e} {u u' : Fin g ⊕ Fin g → Rˣ} (h : ∀ k, (u k).1 - 1 ∈ Φ.F 1 ∧ (u' k).1 - 1 ∈ Φ.F 1 ∧ (u' k).1 - u k ∈ Φ.F e) :
    (rel (u' ∘ .inl) (u' ∘ .inr)).1 - (rel (u ∘ .inl) (u ∘ .inr)).1 - (SurfaceGroupOuterActions.mu (fun k => (u' k).1) (fun k => (u' k).1) - SurfaceGroupOuterActions.mu (fun k => (u k).1) fun k => (u k).1) ∈ Φ.F (e + 2) := by
  have a : ∀ x y : Rˣ, (x * y * x⁻¹ * y⁻¹).1 = 1 + (x.1 * y - y * x) * (x⁻¹.1 * y⁻¹.1) := fun x y => by simp [sub_mul, mul_assoc]
  have b : ∀ x y : R, x - 1 ∈ Φ.F 1 → y - 1 ∈ Φ.F 1 → x * y - y * x ∈ Φ.F 2 := fun x y s t => by
    convert sub_mem (Φ.mul s t) (Φ.mul t s) using 1
    noncomm_ring
  simp only [ProPGrothendieck.rel, SurfaceGroupOuterActions.mu, ← Finset.sum_sub_distrib, ← Units.coeHom_apply (List.prod _), map_list_prod, List.map_ofFn]
  refine (Φ.prod fun i => ?_).2
  simp only [Function.comp, Units.coeHom_apply, a]
  obtain ⟨h1, h2, h3⟩ := h (.inl i)
  obtain ⟨k1, k2, k3⟩ := h (.inr i)
  have d : (u' (.inl i)).1 * u' (.inr i) - u' (.inr i) * u' (.inl i) - (u (.inl i) * u (.inr i) - u (.inr i) * u (.inl i)) ∈ Φ.F (e + 1) := by
    convert sub_mem (add_mem (Φ.mul h3 k2) (add_comm 1 e ▸ Φ.mul h1 k3)) (add_mem (Φ.mul k3 h2) (add_comm 1 e ▸ Φ.mul k1 h3)) using 1
    noncomm_ring
  refine ⟨by simpa using Φ.r _ (Φ.anti one_le_two (b _ _ h1 k1)), by simpa using Φ.r _ (Φ.anti one_le_two (b _ _ h2 k2)), d, ?_⟩
  convert add_mem (Φ.mul d (Φ.cm (Φ.inv (a := 1) h2) (Φ.inv (a := 1) k2))) (add_comm 2 e ▸ Φ.mul (b _ _ h1 k1) (Φ.cm (Φ.inv h3) (Φ.inv k3))) using 1
  simp only [inv_one, Units.val_one]
  noncomm_ring
end
section
variable {K A : Type} [Field K] [Ring A] [Algebra K A] {g : ℕ}
variable (A) in
def powerSeriesOrderFiltration : descendingRingFiltration A⟦X⟧ where
  F j := ⟨⟨⟨{a | ∀ i < j, coeff i a = 0}, fun a b i h => by rw [map_add, a i h, b i h, add_zero]⟩, fun _ _ => rfl⟩, fun a i h => by rw [map_neg, a i h, neg_zero]⟩
  top _ _ h := absurd h (Nat.not_lt_zero _)
  mul {i j a b} s t k h := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x m => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at m
    by_cases c : x.1 < i
    · rw [s _ c, zero_mul]
    · rw [t _ (by omega), mul_zero]
  anti h s k m := s k (m.trans_le h)
theorem monomial_mem_powerSeriesOrderFiltration (j) (a : A) : monomial j a ∈ (powerSeriesOrderFiltration A).F j := fun i h => by rw [coeff_monomial, if_neg h.ne]
def powerSeriesEulerOperator₂ (f : A⟦X⟧) : A⟦X⟧ := mk fun j => j • coeff j f
theorem powerSeriesEulerOperator_mul₂ (f h : A⟦X⟧) : powerSeriesEulerOperator₂ (f * h) = powerSeriesEulerOperator₂ f * h + f * powerSeriesEulerOperator₂ h := by
  ext j
  simp only [powerSeriesEulerOperator₂, coeff_mk, coeff_mul, map_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x m => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, add_smul, smul_mul_assoc, mul_smul_comm]
theorem coeff_rel_mem_of_commutators_mem [CharZero K] (W : Submodule K A) (w : ∀ a b, a * b - b * a ∈ W) {d} (u v : Fin g → A⟦X⟧ˣ) (h : (rel u v).1 - 1 ∈ (powerSeriesOrderFiltration A).F (d + 1)) :
    coeff (d + 1) (rel u v).1 ∈ W := by
  have c : ∀ f h : A⟦X⟧, W.mkQ (coeff (d + 1) (f * h)) = W.mkQ (coeff (d + 1) (h * f)) := fun f h => by
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap, map_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ => (Submodule.Quotient.eq W).2 (w _ _)
  let l : A⟦X⟧ˣ →* Multiplicative (A ⧸ W) := MonoidHom.mk' (fun x => .ofAdd (W.mkQ (coeff (d + 1) (powerSeriesEulerOperator₂ x.1 * x⁻¹.1)))) fun x y => by
    rw [← ofAdd_add, Units.val_mul, powerSeriesEulerOperator_mul₂, add_mul, map_add, map_add, mul_assoc x.1, c x.1]
    simp [mul_assoc]
  have e : l (rel u v) = 1 := by
    rw [ProSigmaSurfaceGroups.map_surfaceRel]
    simp [rel]
  generalize rel u v = r at *
  have n : powerSeriesEulerOperator₂ r.1 ∈ (powerSeriesOrderFiltration A).F (d + 1) := fun i m => by
    have := h i m
    rw [map_sub, sub_eq_zero] at this
    rw [powerSeriesEulerOperator₂, coeff_mk, this, coeff_one]
    split_ifs with z <;> simp [*]
  have k := (powerSeriesOrderFiltration A).mul n ((powerSeriesOrderFiltration A).inv (a := 1) ((powerSeriesOrderFiltration A).anti (Nat.le_add_left 1 d) h)) (d + 1) (by omega)
  rw [mul_sub, map_sub, sub_eq_zero, inv_one, Units.val_one, mul_one] at k
  replace e : coeff (d + 1) (powerSeriesEulerOperator₂ r.1 * r⁻¹.1) ∈ W := (Submodule.Quotient.mk_eq_zero W).1 e
  rw [k, powerSeriesEulerOperator₂, coeff_mk, ← Nat.cast_smul_eq_nsmul K] at e
  exact (W.smul_mem_iff (Nat.cast_ne_zero.2 d.succ_ne_zero)).1 e
variable (K) in
def muSymmetrisedRange (x : Fin g ⊕ Fin g → A) : Submodule K A where
  carrier := {y | ∃ b, mu b x + mu x b = y}
  zero_mem' := ⟨0, by simp [mu]⟩
  add_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩
    refine ⟨b + b', ?_⟩
    simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ => by noncomm_ring
  smul_mem' c := by
    rintro _ ⟨b, rfl⟩
    exact ⟨c • b, by simp [mu, Finset.smul_sum, smul_sub]⟩
theorem commutator_mem_muSymmetrisedRange (x : Fin g ⊕ Fin g → A) (k b) : x k * b - b * x k ∈ muSymmetrisedRange K x := by
  rcases k with k | k
  · exact ⟨Pi.single (.inr k) b, by simp [mu, Pi.single_apply, sub_eq_neg_add]⟩
  · exact ⟨Pi.single (.inl k) (-b), by simp [mu, Pi.single_apply, sub_eq_neg_add]⟩
theorem exists_unit_of_sub_one_mem_orderFiltration (f : A⟦X⟧) (h : f - 1 ∈ (powerSeriesOrderFiltration A).F 1) : ∃ u : A⟦X⟧ˣ, u.1 = f := isUnit_iff_constantCoeff.2 (by
  have := h 0 one_pos
  rw [map_sub, sub_eq_zero] at this
  rw [← coeff_zero_eq_constantCoeff_apply, this]; simp)
theorem exists_units_rel_sub_one_mem_orderFiltration [CharZero K] (x : Fin g ⊕ Fin g → A) (m : mu x x = 0) (w : ∀ a b, a * b - b * a ∈ muSymmetrisedRange K x) (d : ℕ) :
    ∃ u : Fin g ⊕ Fin g → A⟦X⟧ˣ, (∀ k, (u k).1 - 1 - monomial 1 (x k) ∈ (powerSeriesOrderFiltration A).F 2) ∧ (rel (u ∘ .inl) (u ∘ .inr)).1 - 1 ∈ (powerSeriesOrderFiltration A).F (d + 3) := by
  have mm : ∀ i j (a b : Fin g ⊕ Fin g → A), mu (fun k => monomial i (a k)) (fun k => monomial j (b k)) = monomial (i + j) (mu a b) := fun i j a b => by
    simp only [mu, monomial_mul_monomial, map_sum, map_sub]
  induction d with
  | zero =>
    choose u e using fun k => exists_unit_of_sub_one_mem_orderFiltration (1 + monomial 1 (x k)) (by simpa using monomial_mem_powerSeriesOrderFiltration 1 (x k))
    refine ⟨u, fun k => by simp [e], ?_⟩
    convert (powerSeriesOrderFiltration A).rel (e := 1) (u := 1) (u' := u) fun k => by simpa [e] using monomial_mem_powerSeriesOrderFiltration 1 (x k) using 1
    have : mu (fun k => (u k).1) (fun k => (u k).1) = 0 := by
      rw [← (monomial (1 + 1)).map_zero, ← m, ← mm]
      exact Finset.sum_congr rfl fun _ _ => by simp only [e]; noncomm_ring
    rw [this]
    simp [rel, mu]
  | succ d ih =>
    obtain ⟨u, a, r⟩ := ih
    obtain ⟨b, e⟩ := neg_mem (coeff_rel_mem_of_commutators_mem _ w _ _ r)
    have a1 : ∀ k, (u k).1 - 1 ∈ (powerSeriesOrderFiltration A).F 1 := fun k => by simpa using add_mem ((powerSeriesOrderFiltration A).anti one_le_two (a k)) (monomial_mem_powerSeriesOrderFiltration 1 (x k))
    have a2 : ∀ k, (u k).1 + monomial (d + 2) (b k) - 1 ∈ (powerSeriesOrderFiltration A).F 1 := fun k => add_sub_right_comm (u k).1 _ _ ▸ add_mem (a1 k) ((powerSeriesOrderFiltration A).anti (by omega) (monomial_mem_powerSeriesOrderFiltration _ _))
    choose v s using fun k => exists_unit_of_sub_one_mem_orderFiltration _ (a2 k)
    refine ⟨v, fun k => ?_, ?_⟩
    · rw [s, add_sub_right_comm, add_sub_right_comm]
      exact add_mem (a k) ((powerSeriesOrderFiltration A).anti (by omega) (monomial_mem_powerSeriesOrderFiltration _ _))
    have b1 := fun k => monomial_mem_powerSeriesOrderFiltration (d + 2) (b k)
    have r1 : (rel (u ∘ .inl) (u ∘ .inr)).1 - 1 + monomial (d + 3) (mu b x + mu x b) ∈ (powerSeriesOrderFiltration A).F (d + 4) := fun i h => by
      rw [map_add, e, coeff_monomial]
      split_ifs with c
      · simp [c, coeff_one]
      · rw [r i (by omega), add_zero]
    have r2 := (powerSeriesOrderFiltration A).rel (e := d + 2) (u := u) (u' := v) fun k => ⟨a1 k, s k ▸ a2 k, by simpa [s] using b1 k⟩
    have r3 := add_mem (add_mem ((powerSeriesOrderFiltration A).mu b1 a) ((powerSeriesOrderFiltration A).anti (by omega) ((powerSeriesOrderFiltration A).mu a b1))) ((powerSeriesOrderFiltration A).anti (by omega) ((powerSeriesOrderFiltration A).mu b1 b1))
    convert add_mem (add_mem r1 r2) r3 using 1
    rw [map_add, ← mm (d + 2) 1, show d + 3 = 1 + (d + 2) by omega, ← mm]
    have : mu (fun k => (v k).1) (fun k => (v k).1) - mu (fun k => (u k).1) (fun k => (u k).1) =
        mu (fun k => monomial (d + 2) (b k)) (fun k => monomial 1 (x k)) + mu (fun k => monomial 1 (x k)) (fun k => monomial (d + 2) (b k)) +
        (mu (fun k => monomial (d + 2) (b k)) (fun k => (u k).1 - 1 - monomial 1 (x k)) + mu (fun k => (u k).1 - 1 - monomial 1 (x k)) (fun k => monomial (d + 2) (b k)) +
          mu (fun k => monomial (d + 2) (b k)) fun k => monomial (d + 2) (b k)) := by
      simp only [mu, s, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by noncomm_ring
    rw [this]
    abel
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
