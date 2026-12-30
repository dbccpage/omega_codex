import Gln.ForMathlib.NumberTheory.SphericalFunctions.Cartan
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Eigen
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Hecke.Basic
import Gln.ForMathlib.NumberTheory.SphericalFunctions.LaurentBasis

open Finset Matrix MvPolynomial

noncomputable section

namespace Science.SphericalFunctions

private theorem qFactorial_pos {t : ℚ} (ht : 0 ≤ t) (m : ℕ) : 0 < qFactorial t m :=
  prod_pos fun i _ => sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩

private theorem qFactorial_inv_ne_zero (q m : ℕ) : qFactorial (q : ℂ)⁻¹ m ≠ 0 := by
  have := map_qFactorial (Rat.castHom ℂ) (q : ℚ)⁻¹ m
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast] at this
  rw [← this]
  exact_mod_cast (qFactorial_pos (by positivity) m).ne'

private theorem stabilizerFactor_inv_ne_zero {α : Type*} [DecidableEq α] {n : ℕ} (q : ℕ) (l : Fin n → α) :
    stabilizerFactor (q : ℂ)⁻¹ l ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => qFactorial_inv_ne_zero _ _

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private theorem sphericalVector_eq (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) {u k : GL (Fin n) K}
    (hu : u ∈ upperUnipotent K n) (hk : k ∈ maximalCompact R K n) (m : Fin n → ℤ) :
    sphericalVector R ϖ z (u * torus ϖ m * k) =
      sqrtCard R ^ (-twoRho m) • ((∏ i, z i ^ m i : Aˣ) : A) := by
  rw [sphericalVector, iwasawaExponent_eq hϖ hu hk]

theorem sphericalVector_torus (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) (m : Fin n → ℤ) :
    sphericalVector R ϖ z (torus ϖ m) =
      sqrtCard R ^ (-twoRho m) • ((∏ i, z i ^ m i : Aˣ) : A) := by
  rw [← sphericalVector_eq hϖ z (one_mem _) (one_mem _), one_mul, mul_one]

theorem sphericalVector_one (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) :
    sphericalVector R ϖ z 1 = 1 := by
  rw [← torus_zero (ϖ := ϖ), sphericalVector_torus hϖ]
  simp [twoRho_zero]

theorem sphericalVector_mul_right (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) :
    ∀ k ∈ maximalCompact R K n, ∀ g, sphericalVector R ϖ z (g * k) = sphericalVector R ϖ z g := by
  intro k hk g
  obtain ⟨u, hu, k', hk', h⟩ := iwasawaExponent_spec hϖ g
  generalize iwasawaExponent R ϖ g = m at h
  rw [h, mul_assoc, sphericalVector_eq hϖ z hu hk', sphericalVector_eq hϖ z hu (mul_mem hk' hk)]

variable [Finite (IsLocalRing.ResidueField R)]

theorem sphericalVector_mul_left (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) {u : GL (Fin n) K}
    (hu : u ∈ upperUnipotent K n) (m : Fin n → ℤ) (g : GL (Fin n) K) :
    sphericalVector R ϖ z (u * torus ϖ m * g) =
      sphericalVector R ϖ z (torus ϖ m) * sphericalVector R ϖ z g := by
  obtain ⟨u', hu', k, hk, h⟩ := iwasawaExponent_spec hϖ g
  generalize iwasawaExponent R ϖ g = m' at h
  have : u * torus ϖ m * (u' * torus ϖ m' * k) =
      u * (torus ϖ m * u' * (torus ϖ m)⁻¹) * torus ϖ (m + m') * k := by
    rw [torus_add]; group
  rw [h, this, sphericalVector_eq hϖ z (mul_mem hu (torus_conj_mem m hu')) hk,
    sphericalVector_eq hϖ z hu' hk, sphericalVector_torus hϖ, twoRho_add, neg_add,
    zpow_add₀ sqrtCard_ne_zero, smul_mul_smul_comm, ← Units.val_mul, ← prod_mul_distrib]
  simp only [Pi.add_apply, _root_.zpow_add]

theorem heckeOperator_sphericalVector_eq_mul (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ)
    (a g : GL (Fin n) K) :
    heckeOperator (maximalCompact R K n) a (sphericalVector R ϖ z) g =
      heckeOperator (maximalCompact R K n) a (sphericalVector R ϖ z) 1 *
        sphericalVector R ϖ z g := by
  obtain ⟨u, hu, k, hk, h⟩ := iwasawaExponent_spec hϖ g
  generalize iwasawaExponent R ϖ g = m at h
  rw [h, heckeOperator_mul_right (sphericalVector_mul_right hϖ z) _ _ hk,
    sphericalVector_mul_right hϖ z k hk, ← mul_one (u * torus ϖ m),
    heckeOperator_mul_left _ _ (sphericalVector_mul_left hϖ z hu m),
    sphericalVector_mul_left hϖ z hu, sphericalVector_one hϖ, mul_one, mul_comm]

theorem isHeckeEigenfunction_sphericalVector (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) :
    IsHeckeEigenfunction R ϖ z (sphericalVector R ϖ z) := by
  intro r _ hr g
  rw [heckeOperator_sphericalVector_eq_mul hϖ, ← smul_mul_assoc]
  congr 1
  have := (heckeOperator_torus_iff hϖ (sphericalVector_mul_right hϖ z) (l := 0)
    (fun u hu _ g => by
      simpa [torus_zero, sphericalVector_one hϖ] using sphericalVector_mul_left hϖ z hu 0 g) hr
    (eval (fun i => (z i : A)) (esymm (Fin n) A r))).2 (by
      simp only [sphericalVector_torus hϖ, smul_smul, _root_.zpow_neg,
        mul_inv_cancel₀ (zpow_ne_zero _ (sqrtCard_ne_zero (R := R))), one_smul, esymm, map_sum,
        map_prod, eval_X, zero_add]
      simp [apply_ite, prod_ite_mem])
  simpa [torus_zero, sphericalVector_one hϖ] using this

theorem sphericalFunction_spec (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) :
    (∀ k ∈ maximalCompact R K n, ∀ k' ∈ maximalCompact R K n, ∀ g,
      sphericalFunction R ϖ z (k * g * k') = sphericalFunction R ϖ z g) ∧
    sphericalFunction R ϖ z 1 = 1 ∧ IsHeckeEigenfunction R ϖ z (sphericalFunction R ϖ z) := by
  refine ⟨fun k hk k' hk' g => SplitGroups.mean_mul_mul hk hk' g, ?_, fun r h1 hr g => ?_⟩
  · have : MulAction.orbit (maximalCompact R K n) ((1 : GL (Fin n) K) : _ ⧸ maximalCompact R K n) =
        {((1 : GL (Fin n) K) : _ ⧸ maximalCompact R K n)} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact QuotientGroup.eq.2 (by simp)
    simp [sphericalFunction, heckeOperator, this, apply_out (sphericalVector_mul_right hϖ z),
      sphericalVector_one hϖ]
  · rw [← smul_mul_assoc]
    exact heckeOperator_mean finite_orbit (sphericalVector_mul_right hϖ z) (fun x => by
      rw [isHeckeEigenfunction_sphericalVector hϖ z r h1 hr, smul_mul_assoc]) g

theorem sphericalFunction_eq_integral [TopologicalSpace R] [IsTopologicalRing R]
    (hR : ∀ N : ℕ, IsOpen (IsLocalRing.maximalIdeal R ^ N : Ideal R).carrier)
    [MeasurableSpace (GL (Fin n) R)] [BorelSpace (GL (Fin n) R)]
    (μ : MeasureTheory.Measure (GL (Fin n) R)) [MeasureTheory.IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (hϖ : IsUniformizer R ϖ) (z : Fin n → ℂˣ) (g : GL (Fin n) K) :
    sphericalFunction R ϖ z g =
      ∫ k, sphericalVector R ϖ z (GeneralLinearGroup.map (algebraMap R K) k * g) ∂μ := by
  exact (integral_eq_heckeOperator hR μ (sphericalVector_mul_right hϖ z) g).symm

private theorem torus_value_of_biInvariant (hϖ : IsUniformizer R ϖ) {z : Fin n → Aˣ}
    {ω : GL (Fin n) K → A}
    (hω : ∀ k ∈ maximalCompact R K n, ∀ k' ∈ maximalCompact R K n, ∀ g, ω (k * g * k') = ω g)
    (he : IsHeckeEigenfunction R ϖ z ω) {l : Fin n → ℤ} (hl : Antitone l) {q : ℂ}
    (hq : q = Nat.card (IsLocalRing.ResidueField R)) :
    ω (torus ϖ l) = (sqrtCard R ^ (-twoRho l) * (qFactorial q⁻¹ n)⁻¹) •
      (symmetrizeLaurent (algebraMap ℂ A q⁻¹) l z * ω 1) := by
  have hs := sqrtCard_ne_zero (R := R)
  have h := torus_value (τ := (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹) hϖ (by positivity)
    (fun k hk g => by simpa using hω 1 (one_mem _) k hk g)
    (fun l hl u hu hk g => by
      rw [← hω _ (torus_conj_mem_maximalCompact hϖ hl hu hk) 1 (one_mem _) (torus ϖ l * g)]
      congr 1
      group)
    (fun m i j _ _ => by
      obtain ⟨k, hk, h⟩ := exists_torus_comp_perm (R := R) (ϖ := ϖ) m (Equiv.swap i j)
      rw [h, hω k hk _ (inv_mem hk), Complex.ofReal_inv, Complex.ofReal_natCast, ← sqrtCard_sq,
        inv_mul_cancel₀ (pow_ne_zero _ hs), one_smul]) he hl
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, ← hq] at h
  rw [← h, ← map_qFactorial, ← Algebra.smul_def, smul_smul, smul_smul, _root_.zpow_neg,
    inv_mul_cancel_right₀ (hq ▸ qFactorial_inv_ne_zero _ n), inv_mul_cancel₀ (zpow_ne_zero _ hs),
    one_smul]

theorem macdonald_formula_of_isHeckeEigenfunction (hϖ : IsUniformizer R ϖ) {z : Fin n → ℂˣ}
    {ω : GL (Fin n) K → ℂ}
    (hω : ∀ k ∈ maximalCompact R K n, ∀ k' ∈ maximalCompact R K n, ∀ g, ω (k * g * k') = ω g)
    (he : IsHeckeEigenfunction R ϖ z ω) {l : Fin n → ℤ} (hl : Antitone l) {q : ℂ}
    (hq : q = Nat.card (IsLocalRing.ResidueField R)) :
    ω (torus ϖ l) = sqrtCard R ^ (-twoRho l) * (stabilizerFactor q⁻¹ l / qFactorial q⁻¹ n) *
      hallLittlewoodLaurent q⁻¹ l z * ω 1 := by
  rw [torus_value_of_biInvariant hϖ hω he hl hq, symmetrizeLaurent_of_antitone _ hl, smul_eq_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem macdonald_formula (hϖ : IsUniformizer R ϖ) {z : Fin n → ℂˣ} (hz : Function.Injective z)
    {l : Fin n → ℤ} (hl : Antitone l) {q : ℂ} (hq : q = Nat.card (IsLocalRing.ResidueField R)) :
    sphericalFunction R ϖ z (torus ϖ l) = sqrtCard R ^ (-twoRho l) * (qFactorial q⁻¹ n)⁻¹ *
      ∑ w : Equiv.Perm (Fin n), (∏ i, (z (w i) : ℂ) ^ l i) *
        ∏ i, ∏ j ∈ Ioi i, (1 - q⁻¹ * (z (w j) / z (w i))) / (1 - z (w j) / z (w i)) := by
  obtain ⟨h1, h2, h3⟩ := sphericalFunction_spec hϖ z
  rw [torus_value_of_biInvariant hϖ h1 h3 hl hq, h2, mul_one, symmetrizeLaurent_eq_sum _ _ hz,
    smul_eq_mul]
  rfl

private theorem heckeOperator_one (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) {l : Fin n → ℤ}
    (hl : Antitone l) {q : ℂ} (hq : q = Nat.card (IsLocalRing.ResidueField R)) :
    heckeOperator (maximalCompact R K n) (torus ϖ l) (sphericalVector R ϖ z) 1 =
      (Nat.card (MulAction.orbit (maximalCompact R K n) (torus ϖ l : _ ⧸ maximalCompact R K n)) *
        (sqrtCard R ^ (-twoRho l) * (qFactorial q⁻¹ n)⁻¹ * stabilizerFactor q⁻¹ l)) •
        hallLittlewoodLaurent (algebraMap ℂ A q⁻¹) l z := by
  obtain ⟨h1, h2, h3⟩ := sphericalFunction_spec hϖ z
  have h := torus_value_of_biInvariant hϖ h1 h3 hl hq
  rw [h2, mul_one, symmetrizeLaurent_of_antitone _ hl, ← map_stabilizerFactor, ← Algebra.smul_def,
    smul_smul, sphericalFunction, inv_smul_eq_iff₀ (SplitGroups.card_orbit_ne_zero (finite_orbit _))] at h
  rw [h, smul_smul]

private theorem card_mul_eq (hϖ : IsUniformizer R ϖ) {l : Fin n → ℤ} (hl : Antitone l) {q : ℂ}
    (hq : q = Nat.card (IsLocalRing.ResidueField R)) :
    Nat.card (MulAction.orbit (maximalCompact R K n) (torus ϖ l : _ ⧸ maximalCompact R K n)) *
      (sqrtCard R ^ (-twoRho l) * (qFactorial q⁻¹ n)⁻¹ * stabilizerFactor q⁻¹ l) =
      sqrtCard R ^ twoRho l := by
  classical
  have h := congrArg (fun f => f.coeff (l ∘ Fin.rev)) (heckeOperator_one hϖ (laurentX n) hl hq)
  simp only [AddMonoidAlgebra.coeff_smul_apply,
    coeff_hallLittlewoodLaurent_rev q⁻¹ (x := laurentX n) (fun _ => rfl) hl, smul_eq_mul,
    mul_one] at h
  obtain ⟨k, hk, hk'⟩ := exists_torus_comp_perm (R := R) (ϖ := ϖ) l Fin.revPerm
  have ho : MulAction.orbit (maximalCompact R K n) (torus ϖ l : _ ⧸ maximalCompact R K n) =
      MulAction.orbit (maximalCompact R K n) (torus ϖ (l ∘ Fin.rev) : _ ⧸ maximalCompact R K n) :=
    ((congrArg _ (congrArg _ hk')).trans (orbit_mul_mul hk (inv_mem hk) _)).symm
  rw [← h, heckeOperator, ho, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit _),
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    sum_eq_single (torus ϖ (l ∘ Fin.rev) : _ ⧸ maximalCompact R K n)]
  · rw [one_mul, apply_out (sphericalVector_mul_right hϖ _), sphericalVector_torus hϖ,
      prod_zpow_eq_single fun _ => rfl, twoRho_comp_rev]
    simp
  · intro y hy hne
    rw [one_mul, sphericalVector, prod_zpow_eq_single fun _ => rfl,
      AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne',
      smul_zero]
    exact fun h => hne (eq_torus_of_monotone hϖ (fun i j hij => hl (Fin.rev_le_rev.2 hij))
      ((finite_orbit _).mem_toFinset.1 hy) h)
  · exact fun h => absurd ((finite_orbit _).mem_toFinset.2 (MulAction.mem_orbit_self _)) h

theorem card_orbit_torus (hϖ : IsUniformizer R ϖ) {l : Fin n → ℤ} (hl : Antitone l) {q : ℚ}
    (hq : q = Nat.card (IsLocalRing.ResidueField R)) :
    (Nat.card (MulAction.orbit (maximalCompact R K n) (torus ϖ l : _ ⧸ maximalCompact R K n)) : ℚ) =
      q ^ twoRho l * qFactorial q⁻¹ n / stabilizerFactor q⁻¹ l := by
  have h := card_mul_eq hϖ hl rfl
  have hs := sqrtCard_ne_zero (R := R)
  have h1 := qFactorial_inv_ne_zero (Nat.card (IsLocalRing.ResidueField R)) n
  have h2 := stabilizerFactor_inv_ne_zero (Nat.card (IsLocalRing.ResidueField R)) l
  apply (Rat.castHom ℂ).injective
  rw [map_div₀, map_mul, map_qFactorial, map_stabilizerFactor, map_zpow₀, map_inv₀, hq,
    map_natCast, map_natCast, eq_div_iff h2]
  conv_rhs => rw [← sqrtCard_sq, sq, mul_zpow, ← sq (sqrtCard R), sqrtCard_sq]
  rw [_root_.zpow_neg] at h
  have := zpow_ne_zero (twoRho l) hs
  generalize (Nat.card (IsLocalRing.ResidueField R) : ℂ)⁻¹ = t at *
  field_simp at h
  linear_combination h

theorem heckeOperator_sphericalVector (hϖ : IsUniformizer R ϖ) (z : Fin n → Aˣ) {l : Fin n → ℤ}
    (hl : Antitone l) {q : ℂ} (hq : q = Nat.card (IsLocalRing.ResidueField R))
    (g : GL (Fin n) K) :
    heckeOperator (maximalCompact R K n) (torus ϖ l) (sphericalVector R ϖ z) g =
      sqrtCard R ^ twoRho l •
        (hallLittlewoodLaurent (algebraMap ℂ A q⁻¹) l z * sphericalVector R ϖ z g) := by
  rw [heckeOperator_sphericalVector_eq_mul hϖ, heckeOperator_one hϖ z hl hq, card_mul_eq hϖ hl hq,
    smul_mul_assoc]

end Science.SphericalFunctions
