import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.CompactGeneration

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Rho
variable {R : Type} [CommRing R] {g : ℕ}

def ac_mk (u : Rˣ) (a : R) : ProPSurfaceGroupDuality.TwistedHeisenbergMatrix R := ⟨u, a, 0, 0⟩

theorem ac_hs_prod (l : List (ProPSurfaceGroupDuality.TwistedHeisenbergMatrix R)) (hl : ∀ x ∈ l, x.u = 1 ∧ x.b = 0) :
    l.prod.u = 1 ∧ l.prod.b = 0 ∧ l.prod.a = (l.map ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.a).sum := by
  induction l with
  | nil => simp [ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.one_def]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := hl x List.mem_cons_self
    obtain ⟨i1, i2, i3⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [List.prod_cons, ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.mul_def]
    simp [h1, h2, i1, i2, i3]

theorem ac_comm_hs (u1 u2 : Rˣ) (a1 a2 : R) :
    (ac_mk u1 a1 * ac_mk u2 a2 * (ac_mk u1 a1)⁻¹ * (ac_mk u2 a2)⁻¹).u = 1 ∧
    (ac_mk u1 a1 * ac_mk u2 a2 * (ac_mk u1 a1)⁻¹ * (ac_mk u2 a2)⁻¹).b = 0 ∧
    (ac_mk u1 a1 * ac_mk u2 a2 * (ac_mk u1 a1)⁻¹ * (ac_mk u2 a2)⁻¹).a =
      (1 - (u2 : R)) * a1 + ((u1 : R) - 1) * a2 := by
  simp only [ac_mk, ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.mul_def, ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.inv_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_right_comm u1 u2, mul_inv_cancel, one_mul, mul_inv_cancel]
  · simp
  · have i1 := u1.mul_inv
    have i2 := u2.mul_inv
    simp only [Units.val_mul]
    linear_combination (-((u2 : R) * a1) - a2 * ((u2 : R) * ((u2⁻¹ : Rˣ) : R))) * i1 - a2 * i2

theorem fox_eq_sum_surface_generators (u : ProPSurfaceGroupDuality.Gen g 0 → Rˣ) (a : ProPSurfaceGroupDuality.Gen g 0 → R) :
    ProPSurfaceGroupDuality.foxRelatorValue u a = ∑ i : Fin g, ((1 - (u (ProPSurfaceGroupDuality.gb i) : R)) * a (ProPSurfaceGroupDuality.ga i) + ((u (ProPSurfaceGroupDuality.ga i) : R) - 1) * a (ProPSurfaceGroupDuality.gb i)) := by
  have e : ProPSurfaceGroupDuality.ev u a 0 = (List.ofFn fun i : Fin g => ac_mk (u (ProPSurfaceGroupDuality.ga i)) (a (ProPSurfaceGroupDuality.ga i)) *
      ac_mk (u (ProPSurfaceGroupDuality.gb i)) (a (ProPSurfaceGroupDuality.gb i)) * (ac_mk (u (ProPSurfaceGroupDuality.ga i)) (a (ProPSurfaceGroupDuality.ga i)))⁻¹ *
      (ac_mk (u (ProPSurfaceGroupDuality.gb i)) (a (ProPSurfaceGroupDuality.gb i)))⁻¹).prod := by
    simp only [ProPSurfaceGroupDuality.ev, ProPSurfaceGroupDuality.surfaceRelator₄, List.ofFn_zero, List.prod_nil, mul_one]
    rfl
  unfold ProPSurfaceGroupDuality.foxRelatorValue
  rw [e]
  have hl := ac_hs_prod (List.ofFn fun i : Fin g => ac_mk (u (ProPSurfaceGroupDuality.ga i)) (a (ProPSurfaceGroupDuality.ga i)) *
      ac_mk (u (ProPSurfaceGroupDuality.gb i)) (a (ProPSurfaceGroupDuality.gb i)) * (ac_mk (u (ProPSurfaceGroupDuality.ga i)) (a (ProPSurfaceGroupDuality.ga i)))⁻¹ *
      (ac_mk (u (ProPSurfaceGroupDuality.gb i)) (a (ProPSurfaceGroupDuality.gb i)))⁻¹) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨(ac_comm_hs _ _ _ _).1, (ac_comm_hs _ _ _ _).2.1⟩)
  rw [hl.2.2, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (ac_comm_hs _ _ _ _).2.2

theorem ac_rho_a (u : ProPSurfaceGroupDuality.Gen g 0 → Rˣ) (i : Fin g) : ProPSurfaceGroupDuality.rho u (ProPSurfaceGroupDuality.ga i) = 1 - (u (ProPSurfaceGroupDuality.gb i) : R) := by
  classical
  unfold ProPSurfaceGroupDuality.rho
  rw [fox_eq_sum_surface_generators]
  simp [Pi.single_apply]

theorem ac_rho_b (u : ProPSurfaceGroupDuality.Gen g 0 → Rˣ) (i : Fin g) : ProPSurfaceGroupDuality.rho u (ProPSurfaceGroupDuality.gb i) = (u (ProPSurfaceGroupDuality.ga i) : R) - 1 := by
  classical
  unfold ProPSurfaceGroupDuality.rho
  rw [fox_eq_sum_surface_generators]
  simp [Pi.single_apply]
end Rho

section Aug
variable {h : ℕ}

theorem ac_X_grp (k : Fin h) : (X k : padicIntMvPowerSeries p h) = grp p (Pi.single k 1) - 1 := by
  rw [(w64_GR p h).2.2.2.1 k]; ring

theorem ac_grp_smul (a : Fin h → ℤ_[p]) (c : ℤ_[p]) :
    ∃ q : padicIntMvPowerSeries p h, grp p (c • a) - 1 = (grp p a - 1) * q := by
  obtain ⟨R, hR⟩ := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => a)).1
  have hpush := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => a)).2.1
  obtain ⟨q0, hq0⟩ : (X 0 : padicIntMvPowerSeries p 1) ∣ grp p ![c] - 1 := by
    rw [X_dvd_iff]; intro m hm
    have : m = 0 := Finsupp.ext fun i => by fin_cases i; simpa using hm
    subst this
    rw [coeff_zero_eq_constantCoeff]; simp [((w64_GR p 1).2.2.1 ![c]).1]
  refine ⟨R q0, ?_⟩
  have e1 : R (grp p ![c]) = grp p (c • a) := by
    rw [hR, hpush]; congr 1; funext j; simp [Matrix.vecMul, dotProduct]
  have e2 : R (X 0) = grp p a - 1 := by
    rw [ac_X_grp, map_sub, map_one, hR, hpush]; congr 2; funext j; simp [Matrix.vecMul, dotProduct]
  rw [← e1, ← e2, ← map_one R, ← map_sub, hq0, map_mul]

theorem ac_X_mem {ι : Type} [Fintype ι] (δ : ι → Fin h → ℤ_[p])
    (hsp : ∀ a : Fin h → ℤ_[p], ∃ c : ι → ℤ_[p], a = ∑ r, c r • δ r) (k : Fin h) :
    (X k : padicIntMvPowerSeries p h) ∈ Ideal.span (Set.range fun r => th p (δ r) - 1) := by
  set S := Ideal.span (Set.range fun r => th p (δ r) - 1)
  have hP : ∀ c : ι → ℤ_[p], grp p (∑ r, c r • δ r) - 1 ∈ S := by
    intro c
    refine Finset.sum_induction _ (fun a => grp p a - 1 ∈ S) (fun a b ha hb => ?_) ?_ (fun r _ => ?_)
    · rw [(w64_GR p h).2.1]
      have : grp p a * grp p b - 1 = (grp p a - 1) * grp p b + (grp p b - 1) := by ring
      rw [this]; exact S.add_mem (S.mul_mem_right _ ha) hb
    · rw [(w64_GR p h).1, sub_self]; exact S.zero_mem
    · obtain ⟨q, hq⟩ := ac_grp_smul (δ r) (c r)
      rw [hq]; exact S.mul_mem_right _ (Ideal.subset_span ⟨r, rfl⟩)
  obtain ⟨c, hc⟩ := hsp (Pi.single k 1)
  rw [ac_X_grp, hc]; exact hP c
end Aug

section Kos
variable {K : Type} [CommRing K] [IsDomain K] {h : ℕ}

theorem coeff_add_single_X_mul₂ (c : Fin h) (f : MvPowerSeries (Fin h) K) (m : Fin h →₀ ℕ) :
    coeff (m + Finsupp.single c 1) (X c * f) = coeff m f := by
  rw [mul_comm, X, coeff_add_mul_monomial, mul_one]

theorem ac_dvd_cancel {a b : Fin h} (hab : a ≠ b) (f : MvPowerSeries (Fin h) K)
    (hd : X a ∣ X b * f) : X a ∣ f := by
  rw [X_dvd_iff] at hd ⊢
  intro m hm
  have := hd (m + Finsupp.single b 1) (by simp [hm, hab])
  rwa [coeff_add_single_X_mul₂] at this

theorem ac_X_ne (a : Fin h) : (X a : MvPowerSeries (Fin h) K) ≠ 0 := by
  intro e
  have := congrArg (coeff (Finsupp.single a 1)) e
  simp [coeff_X] at this

theorem exists_eq_smul_of_koszul_degree_one {ι : Type} [Fintype ι] (ρ : ι → MvPowerSeries (Fin h) K) {a b : Fin h} (hab : a ≠ b)
    (hg : ∀ k : Fin h, ∃ g : ι → MvPowerSeries (Fin h) K, ∑ r, g r * ρ r = X k) (x : ι → MvPowerSeries (Fin h) K)
    (hx : ∀ i j, ρ i * x j = ρ j * x i) : ∃ c : MvPowerSeries (Fin h) K, x = c • ρ := by
  obtain ⟨ga, ea⟩ := hg a
  obtain ⟨gb, eb⟩ := hg b
  have kk : ∀ (k : Fin h) (g : ι → MvPowerSeries (Fin h) K), ∑ r, g r * ρ r = X k →
      ∀ j, X k * x j = ρ j * ∑ r, g r * x r := by
    intro k g e j
    rw [← e, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hx r j]; ring
  obtain ⟨j, hj⟩ : ∃ j, ρ j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ac_X_ne (K := K) a
    rw [← ea]; simp [hc]
  have hab' : X b * ∑ r, ga r * x r = X a * ∑ r, gb r * x r := by
    apply mul_left_cancel₀ hj
    have h1 := kk a ga ea j
    have h2 := kk b gb eb j
    linear_combination (X a) * h2 - (X b) * h1
  obtain ⟨c, hc⟩ := ac_dvd_cancel hab _ (Dvd.intro _ hab'.symm)
  refine ⟨c, funext fun i => ?_⟩
  have h1 := kk a ga ea i
  rw [hc] at h1
  apply mul_left_cancel₀ (ac_X_ne (K := K) a)
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination h1
end Kos

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
