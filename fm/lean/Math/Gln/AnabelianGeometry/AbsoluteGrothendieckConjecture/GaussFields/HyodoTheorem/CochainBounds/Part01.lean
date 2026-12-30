import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

section ultra

variable {R : Type*} [NormedRing R] [IsUltrametricDist R]

theorem ultrametric_norm_add_le_of_le₆ {x y : R} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x + y‖ ≤ e :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem ultrametric_norm_sub_le_of_le₅ {x y : R} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x - y‖ ≤ e := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₆ hx (by rwa [norm_neg])

theorem ultrametric_norm_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → R) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ s, ‖f i‖ ≤ e) : ‖∑ i ∈ s, f i‖ ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ultrametric_norm_add_le_of_le₆ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_mul_le_of_norm_le_one_left {x y : R} {e : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ e) (he : 0 ≤ e) :
    ‖x * y‖ ≤ e :=
  (norm_mul_le x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])

end ultra

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def rootsAdjoinSubfield (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Subfield CC :=
  Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))

def rootsAdjoinClosureSubring (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Subring CC :=
  (rootsAdjoinSubfield S r).toSubring.topologicalClosure

theorem mem_rootsAdjoinClosure_iff_mem_subring {S : gaussFieldSetting p CC} {r : Fin S.g → ℕ → CC} {a : CC} :
    a ∈ rootsAdjoinClosure S r ↔ a ∈ rootsAdjoinClosureSubring S r := Iff.rfl

theorem rootsAdjoinClosure_sub {S : gaussFieldSetting p CC} {r : Fin S.g → ℕ → CC} {a b : CC}
    (ha : a ∈ rootsAdjoinClosure S r) (hb : b ∈ rootsAdjoinClosure S r) : a - b ∈ rootsAdjoinClosure S r :=
  mem_rootsAdjoinClosure_iff_mem_subring.2 ((rootsAdjoinClosureSubring S r).sub_mem (mem_rootsAdjoinClosure_iff_mem_subring.1 ha) (mem_rootsAdjoinClosure_iff_mem_subring.1 hb))

theorem mem_rootsAdjoinClosure_of_mem_FF {S : gaussFieldSetting p CC} {r : Fin S.g → ℕ → CC} {a : CC} (ha : a ∈ S.FF) :
    a ∈ rootsAdjoinClosure S r :=
  subset_closure (Subfield.subset_closure (Or.inl ha))

theorem continuous_isometricAutFixing₂ {K : Subfield CC} (σ : isometricAutFixing K) : Continuous σ.1 := by
  have : Isometry σ.1 := by
    refine AddMonoidHomClass.isometry_of_norm σ.1 ?_
    intro a; exact isometricAutFixing_norm σ a
  exact this.continuous

theorem galois_apply_mem_towerLimit [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ) (σ : isometricAutFixing S.FF) {a : CC}
    (ha : a ∈ rootsAdjoinClosure S r) : σ.1 a ∈ rootsAdjoinClosure S r := by
  have hle : rootsAdjoinSubfield S r ≤ (rootsAdjoinSubfield S r).comap (σ.1 : CC →+* CC) := by
    rw [rootsAdjoinSubfield, Subfield.closure_le]
    rintro b (hb | ⟨⟨i, n⟩, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap]
      change σ.1 b ∈ rootsAdjoinSubfield S r
      rw [isometricAutFixing_fix σ hb]
      exact Subfield.subset_closure (Or.inl hb)
    · rw [SetLike.mem_coe, Subfield.mem_comap]
      change σ.1 (r i n) ∈ rootsAdjoinSubfield S r
      rw [(hK.2 i).2 σ n]
      refine (rootsAdjoinSubfield S r).mul_mem ((rootsAdjoinSubfield S r).pow_mem ?_ _)
        (Subfield.subset_closure (Or.inr ⟨(i, n), rfl⟩))
      exact Subfield.subset_closure (Or.inl (constants_mem_FF S _ (eps_mem_C' S hK.1 n)))
  exact map_mem_closure (continuous_isometricAutFixing₂ σ) ha (fun b hb => hle hb)

theorem gaussFieldSetting_y_ne_zero (S : gaussFieldSetting p CC) (i : Fin S.g) : S.y i ≠ 0 := by
  have h := S.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  have h1 : mvPolynomialGaussNorm (MvPolynomial.X i : MvPolynomial (Fin S.g) S.C') = 1 := by
    simp [mvPolynomialGaussNorm, MvPolynomial.support_X, MvPolynomial.coeff_X]
  intro h0
  rw [h0, norm_zero, h1] at h
  exact zero_ne_one h

theorem isKummerData_root_ne_zero {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ) (i : Fin S.g) (n : ℕ) :
    r i n ≠ 0 := by
  have hr := (hK.2 i).1
  have hpow : ∀ n, r i n ^ (p ^ n) = S.y i := by
    intro n
    induction n with
    | zero => simpa using hr.1
    | succ n ih => rw [pow_succ', pow_mul, hr.2 n, ih]
  intro h0
  apply gaussFieldSetting_y_ne_zero S i
  rw [← hpow n, h0, zero_pow (pow_pos (Fact.out : p.Prime).pos n).ne']

section kappa

variable [CharZero CC] {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]}

theorem kummerData_map_mul (hK : isKummerData S ε r κ) (i : Fin S.g) (σ τ : isometricAutFixing S.FF) :
    κ i (σ * τ) = κ i σ + κ i τ :=
  kummer_add S hK.1 (isKummerData_root_ne_zero hK i) (hK.2 i).2 σ τ

theorem kappa_one_eq_zero_of_isKummerData (hK : isKummerData S ε r κ) (i : Fin S.g) : κ i 1 = 0 := by
  have h := kummerData_map_mul hK i 1 1
  rw [mul_one] at h
  linear_combination -h

theorem kappa_inv_eq_neg_of_isKummerData (hK : isKummerData S ε r κ) (i : Fin S.g) (σ : isometricAutFixing S.FF) :
    κ i σ⁻¹ = -κ i σ := by
  have h := kummerData_map_mul hK i σ⁻¹ σ
  rw [inv_mul_cancel, kappa_one_eq_zero_of_isKummerData hK i] at h
  linear_combination -h

theorem mem_Goo {σ : isometricAutFixing S.FF} : σ ∈ kummerKernel S κ ↔ ∀ i, κ i σ = 0 := Iff.rfl

theorem kummerKernel_mul (hK : isKummerData S ε r κ) {σ τ : isometricAutFixing S.FF} (hσ : σ ∈ kummerKernel S κ)
    (hτ : τ ∈ kummerKernel S κ) : σ * τ ∈ kummerKernel S κ :=
  mem_Goo.2 fun i => by rw [kummerData_map_mul hK i, mem_Goo.1 hσ i, mem_Goo.1 hτ i, add_zero]

theorem kummerKernel_inv (hK : isKummerData S ε r κ) {σ : isometricAutFixing S.FF} (hσ : σ ∈ kummerKernel S κ) :
    σ⁻¹ ∈ kummerKernel S κ :=
  mem_Goo.2 fun i => by rw [kappa_inv_eq_neg_of_isKummerData hK i, mem_Goo.1 hσ i, neg_zero]

theorem kummerKernel_conj (hK : isKummerData S ε r κ) (σ : isometricAutFixing S.FF) {τ : isometricAutFixing S.FF}
    (hτ : τ ∈ kummerKernel S κ) : σ⁻¹ * τ * σ ∈ kummerKernel S κ :=
  mem_Goo.2 fun i => by
    rw [kummerData_map_mul hK i, kummerData_map_mul hK i, kappa_inv_eq_neg_of_isKummerData hK i, mem_Goo.1 hτ i]; ring

theorem kummerKernel_comm (hK : isKummerData S ε r κ) (σ τ : isometricAutFixing S.FF) :
    (τ * σ)⁻¹ * (σ * τ) ∈ kummerKernel S κ :=
  mem_Goo.2 fun i => by
    rw [kummerData_map_mul hK i, kappa_inv_eq_neg_of_isKummerData hK i, kummerData_map_mul hK i, kummerData_map_mul hK i]; ring

end kappa

theorem gaussFieldSetting_de_ne_zero [CharZero CC] (S : gaussFieldSetting p CC) : S.de ≠ 0 := by
  intro h0
  have hdeg : S.F.natDegree ≠ 0 := by
    intro hd
    have h1 : S.F = 1 := (Polynomial.Monic.natDegree_eq_zero S.F_monic).1 hd
    have := S.F_root
    rw [h1, Polynomial.eval_one] at this
    exact one_ne_zero this
  have hne : Polynomial.derivative S.F ≠ 0 := by
    intro hd
    exact hdeg (Polynomial.derivative_eq_zero.1 hd)
  have hlt := Polynomial.natDegree_derivative_lt hdeg
  have hle := S.F_min _ hne (fun n => by
    rw [Polynomial.coeff_derivative]
    exact S.FF0.mul_mem (S.F_coeff (n + 1)).1
      (S.FF0.add_mem (natCast_mem S.FF0 n) S.FF0.one_mem)) h0
  omega

theorem hasComponentMap_sub {K : Set CC} (hsub : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K) {R : CC → CC}
    (hadd : ∀ a ∈ K, ∀ b ∈ K, R (a + b) = R a + R b) {a b : CC} (ha : a ∈ K) (hb : b ∈ K) :
    R (a - b) = R a - R b := by
  have h := hadd (a - b) (hsub a ha b hb) b hb
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
