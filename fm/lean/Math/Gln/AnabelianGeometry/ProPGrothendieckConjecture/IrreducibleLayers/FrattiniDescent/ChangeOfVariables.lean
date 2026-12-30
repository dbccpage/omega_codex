import Mathlib

noncomputable section
namespace ProPGrothendieck.IR
open IsLocalRing
section
open PowerSeries
variable {B : Type} [CommRing B] [IsLocalRing B]
theorem mem_maximalIdeal_powerSeries_iff₂ {g : B⟦X⟧} : g ∈ maximalIdeal B⟦X⟧ ↔ coeff 0 g ∈ maximalIdeal B := by
  simp [isUnit_iff_constantCoeff]
theorem mem_maximalIdeal_pow_powerSeries_iff (n : ℕ) (g : B⟦X⟧) : g ∈ maximalIdeal B⟦X⟧ ^ n ↔ ∀ i, coeff i g ∈ maximalIdeal B ^ (n - i) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction n generalizing g with
    | zero => simp
    | succ n ih =>
      rw [pow_succ] at h
      refine Submodule.mul_induction_on h (fun a u b v i => ?_) fun a b u v i => by rw [map_add]; exact add_mem (u i) (v i)
      rw [coeff_mul]
      refine sum_mem fun ⟨s, t⟩ m => ?_
      have m : s + t = i := by simpa using m
      rcases t with _ | t
      · exact Ideal.pow_le_pow_right (n := n - s + 1) (by omega) (pow_succ (maximalIdeal B) _ ▸ Ideal.mul_mem_mul (ih a u s) (mem_maximalIdeal_powerSeries_iff₂.1 v))
      · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (ih a u s))
  · have x : ∀ i, (X : B⟦X⟧) ^ i ∈ maximalIdeal B⟦X⟧ ^ i := Ideal.pow_mem_pow (mem_maximalIdeal_powerSeries_iff₂.2 (by simp))
    obtain ⟨q, e⟩ : (X : B⟦X⟧) ^ n ∣ g - ∑ i ∈ Finset.range n, C (coeff i g) * X ^ i := X_pow_dvd_iff.2 fun m l => by simp [coeff_X_pow, l]
    rw [eq_add_of_sub_eq e]
    refine add_mem (Ideal.mul_mem_right _ _ (x n)) (sum_mem fun i l => ?_)
    rw [← Nat.sub_add_cancel (Finset.mem_range.1 l).le, pow_add]
    refine Ideal.mul_mem_mul (Ideal.pow_right_mono (I := (maximalIdeal B).map C) (Ideal.map_le_iff_le_comap.2 fun b m => mem_maximalIdeal_powerSeries_iff₂.2 (by simpa using m)) _ ?_) (x i)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (h i)
variable [IsAdicComplete (maximalIdeal B) B]
theorem isAdicComplete_maximalIdeal_powerSeries [IsNoetherianRing B] : IsAdicComplete (maximalIdeal B⟦X⟧) B⟦X⟧ where
  prec' f h := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_maximalIdeal_pow_powerSeries_iff, map_sub] at h ⊢
    choose L k using fun i => IsPrecomplete.prec (I := maximalIdeal B) inferInstance (f := fun n => coeff i (f (n + i))) fun {m n} l => by
      simpa [SModEq.sub_mem] using h (Nat.add_le_add_right l i) i
    refine ⟨mk L, fun n i => ?_⟩
    rcases le_total i n with l | l
    · simpa [SModEq.sub_mem, l] using k i (n - i)
    · simp [l]
theorem prime_of_irreducible_of_map_residue_ne_zero [IsDomain B] [UniqueFactorizationMonoid B] {g : B⟦X⟧} (i : Irreducible g) (n : g.map (residue B) ≠ 0) : Prime g := by
  obtain ⟨f, h, H⟩ := g.exists_isWeierstrassFactorization n
  have d := H.isDistinguishedAt
  rw [H.eq_mul, irreducible_mul_isUnit H.isUnit] at i
  have k : ∀ a : Polynomial B, a.Monic → a ∣ f → IsUnit (a : B⟦X⟧) → a = 1 := fun a m v u => by
    have v := Polynomial.map_dvd (residue B) v
    rw [show f.map (residue B) = _ from d.map_eq_X_pow] at v
    obtain ⟨j, -, w⟩ := (dvd_prime_pow Polynomial.prime_X _).1 v
    replace w := Polynomial.eq_of_monic_of_associated (m.map _) (Polynomial.monic_X_pow _) w
    rcases j with _ | j
    · rw [← m.natDegree_eq_zero, ← m.natDegree_map (residue B), w, pow_zero, Polynomial.natDegree_one]
    · have := congrArg (·.coeff 0) w
      exact absurd (by simpa using isUnit_iff_constantCoeff.1 u) (show ¬ IsUnit (a.coeff 0) by simpa using this)
  have p : Prime f := ((Polynomial.irreducible_of_monic d.monic (by rintro rfl; simp at i)).2 fun a b u v e =>
    (i.isUnit_or_isUnit (by rw [← e, Polynomial.coe_mul])).imp (k a u ⟨b, e.symm⟩) (k b v (Dvd.intro_left a e))).prime
  have := (Ideal.span_singleton_prime p.ne_zero).2 p
  exact (Ideal.span_singleton_prime fun z => n (by simp [z])).1 ((Ideal.Quotient.isDomain_iff_prime _).1 (H.algEquivQuotient.symm.toMulEquiv.isDomain _))
end
theorem exists_weights_unique_minimizer (n : ℕ) (S : Set (Fin n → ℕ)) (h : S.Nonempty) : ∃ w : Fin n → ℕ, (∀ i, w i ≠ 0 ∧ (i.1 = 0 → w i = 1)) ∧ ∃ c ∈ S, ∀ d ∈ S, ∑ i, w i * d i ≤ ∑ i, w i * c i → d = c := by
  induction n with
  | zero => exact ⟨0, (·.elim0), h.imp fun c m => ⟨m, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨w, w1, c, m', k⟩ := ih (Fin.tail '' S) (h.image _)
    obtain ⟨c, ⟨m, rfl⟩, l⟩ := (measure fun d : Fin (n + 1) → ℕ => d 0).wf.has_min {d ∈ S | Fin.tail d = c} m'
    refine ⟨Fin.cons 1 fun i => (c 0 + 1) * w i, fun i => i.cases (by simp) fun i => by simp [(w1 i).1], c, m, fun d a b => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, mul_assoc, ← Finset.mul_sum] at b
    have e := k _ ⟨d, a, rfl⟩ (show ∑ i, w i * d i.succ ≤ ∑ i, w i * c i.succ by nlinarith)
    have e' : ∀ i : Fin n, d i.succ = c i.succ := congrFun e
    simp only [e'] at b
    have : ¬ d 0 < c 0 := l d ⟨a, e⟩
    exact funext fun i => i.cases (by omega) e'
open MvPowerSeries
theorem exists_ringEquiv_map_residue_ne_zero {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) A) (h : g.map (residue A) ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n + 1)) A ≃+* PowerSeries (MvPowerSeries (Fin n) A), (e g).map (residue _) ≠ 0 := by
  obtain ⟨w, w1, c, m, k⟩ := exists_weights_unique_minimizer (n + 1) {d | coeff (Finsupp.equivFunOnFinite.symm d) (g.map (residue A)) ≠ 0} (by
    obtain ⟨d, a⟩ := not_forall.1 (mt MvPowerSeries.ext h)
    exact ⟨d, by simpa using a⟩)
  obtain ⟨a, a0, a1⟩ : ∃ a : ℤ → Fin (n + 1) → MvPowerSeries (Fin (n + 1)) A, (∀ s, a s 0 = X 0) ∧ ∀ s (i : Fin n), a s i.succ = X i.succ + Int.cast s * X 0 ^ w i.succ :=
    ⟨fun s => Fin.cons (X 0) fun i => X i.succ + Int.cast s * X 0 ^ w i.succ, fun _ => rfl, fun _ _ => rfl⟩
  have ha : ∀ s, HasSubst (a s) := fun s => hasSubst_of_constantCoeff_zero fun i => i.cases (by simp [a0]) fun i => by simp [a1, (w1 _).1]
  have cp : ∀ s t : ℤ, s + t = 0 → (substAlgHom (ha s)).comp (substAlgHom (ha t)) = .id A (MvPowerSeries (Fin (n + 1)) A) := fun s t z => AlgHom.ext fun f => by
    have : (fun i => substAlgHom (ha s) (a t i)) = X := funext fun i => i.cases (by rw [a0, substAlgHom_X, a0]) fun i => by
      rw [a1, map_add, map_mul, map_pow, map_intCast, substAlgHom_X, substAlgHom_X, a0, a1, add_assoc, ← add_mul, ← Int.cast_add, z, Int.cast_zero, zero_mul, add_zero]
    rw [AlgHom.comp_apply, substAlgHom_comp_substAlgHom_apply, substAlgHom_apply, this, subst_self]
    rfl
  refine ⟨((AlgEquiv.ofAlgHom _ _ (cp 1 (-1) rfl) (cp (-1) 1 rfl)).trans (finSuccEquiv A n)).toRingEquiv, fun z => ?_⟩
  have z := congrArg (PowerSeries.coeff (∑ i, w i * c i)) z
  rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply] at z
  refine z ?_
  show IsUnit (coeff 0 (PowerSeries.coeff _ (finSuccEquiv A n (substAlgHom (ha (1 : ℤ)) g))))
  rw [coeff_coeff_finSuccEquiv, ← residue_ne_zero_iff_isUnit, substAlgHom_apply, coeff_subst (ha _), map_finsum _ (coeff_subst_finite (ha _) _ _)]
  let θ := (PowerSeries.map constantCoeff).comp (finSuccEquiv A n).toAlgHom.toRingHom
  have t : ∀ (d : Fin (n + 1) →₀ ℕ) N, coeff (Finsupp.cons N 0) (d.prod fun s e => a (1 : ℤ) s ^ e) = if N = ∑ i, w i * d i then 1 else 0 := fun d N => by
    have : ∀ i, θ (a (1 : ℤ) i) = .X ^ w i := fun i => i.cases (by simp [θ, a0, (w1 0).2 rfl]) fun i => by simp [θ, a1]
    rw [← coeff_coeff_finSuccEquiv, coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, ← PowerSeries.coeff_X_pow, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    refine congrArg _ ((map_prod θ _ _).trans ?_)
    simp only [map_pow, this, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [finsum_eq_single _ (Finsupp.equivFunOnFinite.symm c) fun d u => ?_]
  · rw [t]
    simpa using m
  · rw [t]
    split_ifs with v
    · by_contra y
      exact u (by rw [← k d (by simpa using y) v.ge]; simp)
    · simp
end ProPGrothendieck.IR
