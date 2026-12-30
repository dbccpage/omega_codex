import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.CommutingPermutations

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem invPrimePow_le_of_exponent_le {m m' : ℕ} (h : m ≤ m') : InvPrimePow₂ p m' ≤ InvPrimePow₂ p m :=
  zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

theorem invPrimePow_add (m k : ℕ) : InvPrimePow₂ p (m + k) = InvPrimePow₂ p m * InvPrimePow₂ p k := by
  simp only [InvPrimePow₂]
  rw [← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
  congr 1
  push_cast
  ring

theorem orb_norm_pmul (m k : ℕ) (c : ℤ_[p]) (hc : ‖c‖ ≤ InvPrimePow₂ p k) :
    ‖(p : ℤ_[p]) ^ m * c‖ ≤ InvPrimePow₂ p (m + k) := by
  rw [norm_mul, PadicInt.norm_p_pow, invPrimePow_add]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem orb_norm_pmul' (m : ℕ) (c : ℤ_[p]) : ‖(p : ℤ_[p]) ^ m * c‖ ≤ InvPrimePow₂ p m := by
  rw [norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem orb_dvd_of_norm (x : ℤ_[p]) (m : ℕ) (h : ‖x‖ ≤ InvPrimePow₂ p m) :
    ∃ w, x = (p : ℤ_[p]) ^ m * w := by
  have := (PadicInt.norm_le_pow_iff_mem_span_pow x m).1 h
  rw [Ideal.mem_span_singleton] at this
  obtain ⟨w, hw⟩ := this
  exact ⟨w, hw⟩

theorem orb_vec_dvd {ι : Type} (z : Lat p ι) (m : ℕ) (h : ∀ i, ‖z i‖ ≤ InvPrimePow₂ p m) :
    ∃ w : Lat p ι, z = (p : ℤ_[p]) ^ m • w := by
  choose w hw using fun i => orb_dvd_of_norm p (z i) m (h i)
  exact ⟨w, funext fun i => by simp [hw i]⟩

theorem orb_form_cong {ι : Type} (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (z : Lat p ι) (m : ℕ)
    (h : ∀ i, ‖z i‖ ≤ InvPrimePow₂ p m) : ‖l z‖ ≤ InvPrimePow₂ p m := by
  obtain ⟨w, rfl⟩ := orb_vec_dvd p z m h
  rw [map_smul, smul_eq_mul]
  exact orb_norm_pmul' p m _

theorem orb_map_cong {ι : Type} (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (z : Lat p ι) (m : ℕ)
    (h : ∀ i, ‖z i‖ ≤ InvPrimePow₂ p m) (i : ι) : ‖A z i‖ ≤ InvPrimePow₂ p m := by
  have := orb_form_cong p ((LinearMap.proj i).comp A) z m h
  simpa using this

theorem orb_norm_sum_le_gen {E α : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset α) (g : α → E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖g i‖ ≤ C) :
    ‖∑ i ∈ s, g i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hC]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

theorem orb_pow_cong {ι : Type} (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (hA : ∀ x i, ‖A x i - x i‖ < 1) :
    ∀ (k : ℕ) (x : Lat p ι) (i : ι), ‖(A ^ p ^ k) x i - x i‖ ≤ InvPrimePow₂ p (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro x i
    simp only [pow_zero, pow_one, zero_add]
    obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (hA x i)
    rw [hw]
    simpa using orb_norm_pmul' p 1 w
  | succ k ih =>
    set B := A ^ p ^ k with hBdef
    have hB : ∀ (j : ℕ) (x : Lat p ι) (i : ι), ‖(B ^ j) x i - x i‖ ≤ InvPrimePow₂ p (k + 1) := by
      intro j
      induction j with
      | zero =>
        intro x i
        simp only [pow_zero, Module.End.one_apply, sub_self, norm_zero]
        positivity
      | succ j ihj =>
        intro x i
        rw [pow_succ', Module.End.mul_apply]
        have : B ((B ^ j) x) i - x i = (B ((B ^ j) x) i - (B ^ j) x i) + ((B ^ j) x i - x i) := by
          ring
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih _ i) (ihj x i))
    intro x i
    have hpow : A ^ p ^ (k + 1) = B ^ p := by rw [hBdef, pow_succ, pow_mul]
    have hgeom : B ^ p - 1 = (B - 1) * ∑ j ∈ Finset.range p, B ^ j := (mul_geom_sum B p).symm
    set y := (∑ j ∈ Finset.range p, B ^ j) x with hydef
    have hy : ∀ i, ‖y i‖ ≤ InvPrimePow₂ p 1 := by
      intro i
      have h1 : y i = ∑ j ∈ Finset.range p, ((B ^ j) x i - x i) + (p : ℤ_[p]) ^ 1 * x i := by
        rw [hydef, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_one]
        ring
      rw [h1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (orb_norm_pmul' p 1 _))
      exact orb_norm_sum_le_gen _ _ _ (by positivity)
        (fun j _ => (hB j x i).trans (invPrimePow_le_of_exponent_le p (by omega)))
    obtain ⟨w, hw⟩ := orb_vec_dvd p y 1 hy
    have hx : (A ^ p ^ (k + 1)) x - x = (p : ℤ_[p]) ^ 1 • ((B - 1) w) := by
      have e1 : (A ^ p ^ (k + 1)) x - x = (B ^ p - 1) x := by rw [hpow]; simp
      rw [e1, hgeom, Module.End.mul_apply, ← hydef, hw, map_smul]
    have hi : (A ^ p ^ (k + 1)) x i - x i = (p : ℤ_[p]) ^ 1 * (B w i - w i) := by
      have := congrFun hx i
      simpa using this
    rw [hi]
    have := orb_norm_pmul p 1 (k + 1) (B w i - w i) (ih w i)
    rwa [add_comm 1 (k + 1)] at this

section Red
variable {ι : Type}

def orb_red (n : ℕ) (x : Lat p ι) : ι → ZMod (p ^ n) := fun i => PadicInt.toZModPow n (x i)

def orb_lift (n : ℕ) (a : ι → ZMod (p ^ n)) : Lat p ι := fun i => (((a i).val : ℕ) : ℤ_[p])

theorem orb_neZero (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩

theorem orb_red_lift (n : ℕ) (a : ι → ZMod (p ^ n)) : orb_red p n (orb_lift p n a) = a := by
  have := orb_neZero p n
  funext i
  simp [orb_red, orb_lift]

theorem orb_red_eq_iff (n : ℕ) (x y : Lat p ι) :
    orb_red p n x = orb_red p n y ↔ ∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n := by
  simp only [funext_iff, orb_red]
  refine forall_congr' fun i => ?_
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).symm

theorem orb_mem_cell_iff (n : ℕ) (a : ι → ZMod (p ^ n)) (x : Lat p ι) :
    x ∈ cell p n (orb_lift p n a) ↔ orb_red p n x = a := by
  conv_rhs => rw [← orb_red_lift p n a]
  rw [orb_red_eq_iff]
  exact Iff.rfl

theorem orb_lift_red (n : ℕ) (x : Lat p ι) :
    ∀ i, ‖orb_lift p n (orb_red p n x) i - x i‖ ≤ InvPrimePow₂ p n :=
  (orb_red_eq_iff p n _ _).1 (by rw [orb_red_lift])

def orb_ind (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (a : ι → ZMod (p ^ n)) : ι → ZMod (p ^ n) :=
  orb_red p n (A (orb_lift p n a))

theorem orb_ind_red (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (x : Lat p ι) :
    orb_ind p n A (orb_red p n x) = orb_red p n (A x) := by
  unfold orb_ind
  rw [orb_red_eq_iff]
  intro i
  have := orb_map_cong p A (orb_lift p n (orb_red p n x) - x) n
    (fun j => by simpa using orb_lift_red p n x j) i
  simpa [map_sub] using this

theorem orb_ind_iter (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (x : Lat p ι) :
    ∀ k : ℕ, (orb_ind p n A)^[k] (orb_red p n x) = orb_red p n ((A ^ k) x)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', orb_ind_iter n A x k, orb_ind_red, pow_succ',
      Module.End.mul_apply]

theorem orb_ind_period (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (hA : ∀ x i, ‖A x i - x i‖ < 1) (a : ι → ZMod (p ^ n)) :
    (orb_ind p n A)^[p ^ n] a = a := by
  have h := orb_ind_iter p n A (orb_lift p n a) (p ^ n)
  rw [orb_red_lift] at h
  rw [h]
  conv_rhs => rw [← orb_red_lift p n a]
  rw [orb_red_eq_iff]
  intro i
  exact (orb_pow_cong p A hA n _ i).trans (invPrimePow_le_of_exponent_le p (by omega))

theorem orb_ind_inj (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (hA : ∀ x i, ‖A x i - x i‖ < 1) : Function.Injective (orb_ind p n A) := by
  have hleft : Function.LeftInverse (orb_ind p n A)^[p ^ n - 1] (orb_ind p n A) := by
    intro a
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), orb_ind_period p n A hA]
  exact hleft.injective

def orb_perm [Finite ι] (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (hA : ∀ x i, ‖A x i - x i‖ < 1) : Equiv.Perm (ι → ZMod (p ^ n)) :=
  Equiv.ofBijective (orb_ind p n A) (by
    have := orb_neZero p n
    exact Finite.injective_iff_bijective.1 (orb_ind_inj p n A hA))

theorem orb_perm_apply [Finite ι] (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (hA : ∀ x i, ‖A x i - x i‖ < 1) (a : ι → ZMod (p ^ n)) :
    orb_perm p n A hA a = orb_ind p n A a := rfl

theorem orb_perm_pow [Finite ι] (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (hA : ∀ x i, ‖A x i - x i‖ < 1) (k : ℕ) (a : ι → ZMod (p ^ n)) :
    (orb_perm p n A hA ^ k) a = (orb_ind p n A)^[k] a := by
  rw [Equiv.Perm.coe_pow]
  rfl

theorem orb_perm_period [Finite ι] (n : ℕ) (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (hA : ∀ x i, ‖A x i - x i‖ < 1) : orb_perm p n A hA ^ (p ^ n) = 1 :=
  Equiv.ext fun a => by rw [orb_perm_pow, orb_ind_period p n A hA]; rfl

end Red

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
