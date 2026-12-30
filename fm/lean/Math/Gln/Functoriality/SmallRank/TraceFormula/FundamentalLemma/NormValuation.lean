import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LatticeQuotientRepresentatives
import Gln.ForMathlib.Compatibility.Statements
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl Polynomial
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {A : Type} [CommRing A] [Algebra F A]

theorem norm_of_integral [IsUltrametricDist F] {x : F} (hx : IsIntegral (oF F) x) : ‖x‖ ≤ 1 := by
  by_contra hlt
  have h1 : 1 < ‖x‖ := not_le.1 hlt
  obtain ⟨p, hp, hev⟩ := hx
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at hev
  rcases hn : p.natDegree with _ | m
  · rw [hn] at hev
    simp at hev
  · rw [hn] at hev
    have h2 : x ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), (algebraMap (oF F) F) (p.coeff i) * x ^ i := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hev
    have h3 : ‖∑ i ∈ Finset.range (m + 1), (algebraMap (oF F) F) (p.coeff i) * x ^ i‖ ≤ ‖x‖ ^ m := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      rw [norm_mul, norm_pow]
      have h4 : ‖(algebraMap (oF F) F) (p.coeff i)‖ ≤ 1 := norm_of_mem (p.coeff i).2
      have h5 : ‖x‖ ^ i ≤ ‖x‖ ^ m := pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega)
      calc _ ≤ 1 * ‖x‖ ^ m := mul_le_mul h4 h5 (by positivity) zero_le_one
        _ = _ := one_mul _
    have h6 : ‖x‖ ^ (m + 1) ≤ ‖x‖ ^ m := by
      rw [← norm_pow, h2, norm_neg]; exact h3
    rw [pow_succ] at h6
    have h7 : 0 < ‖x‖ ^ m := by positivity
    nlinarith

theorem norm_det_le [FiniteDimensional F A] [IsUltrametricDist F] {w : A} (hw : IsIntegral (oF F) w) :
    ‖Algebra.norm F w‖ ≤ 1 := by
  apply norm_of_integral
  let K := AlgebraicClosure F
  let b := Module.finBasis F A
  let φ : A →+* Matrix _ _ K := ((algebraMap F K).mapMatrix).comp (Algebra.leftMulMatrix b).toRingHom
  have hcomp : (algebraMap (oF F) (Matrix _ _ K)).comp (RingHom.id (oF F)) = φ.comp (algebraMap (oF F) A) := by
    ext c i j
    have e1 : algebraMap (oF F) A c = algebraMap F A (c : F) := rfl
    simp only [RingHom.comp_apply, RingHom.id_apply, e1, φ]
    have e2 : (Algebra.leftMulMatrix b).toRingHom (algebraMap F A (c : F)) = algebraMap F _ (c : F) :=
      (Algebra.leftMulMatrix b).commutes _
    rw [e2]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
    rfl
  have hM : IsIntegral (oF F) (φ w) := hw.map_of_comp_eq (RingHom.id (oF F)) φ hcomp
  set M' := φ w with hMdef
  have hroot : ∀ μ ∈ M'.charpoly.roots, IsIntegral (oF F) μ := by
    intro μ hμ
    obtain ⟨p, mon, hp⟩ := hM
    have h0 : aeval M' (p.map (algebraMap (oF F) K)) = 0 := by
      rw [aeval_map_algebraMap]; exact hp
    have h1 : μ ∈ spectrum K M' := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hμ)
    have h2 := spectrum.subset_polynomial_aeval M' (p.map (algebraMap (oF F) K)) ⟨μ, h1, rfl⟩
    rw [h0] at h2
    have h3 : eval μ (p.map (algebraMap (oF F) K)) = 0 := by
      by_contra h4
      apply spectrum.mem_iff.1 h2
      simpa using (IsUnit.mk0 _ h4).map (algebraMap K (Matrix _ _ K))
    refine ⟨p, mon, ?_⟩
    rwa [eval_map] at h3
  have h1 : algebraMap F K (Algebra.norm F w) = M'.det := by
    rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]; rfl
  rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F K).injective, h1, Matrix.det_eq_prod_roots_charpoly]
  exact IsIntegral.multiset_prod hroot

theorem exists_zpow (lf : LF F q ϖ) {x : F} (hx : x ≠ 0) : ∃ m : ℤ, ‖x‖ = ‖ϖ‖ ^ m := by
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 lf.ne
  have hy : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hp).2 lf.lt
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 hx) hy
  refine ⟨-(n + 1), ?_⟩
  have hz : 0 < ‖ϖ‖ ^ (n + 1) := by positivity
  have e1 : ‖x * ϖ ^ (n + 1)‖ = ‖x‖ * ‖ϖ‖ ^ (n + 1) := by rw [norm_mul, norm_zpow]
  have e2 : ‖ϖ‖⁻¹ ^ (n + 1) * ‖ϖ‖ ^ (n + 1) = 1 := by
    rw [← mul_zpow, inv_mul_cancel₀ hp.ne', one_zpow]
  have e3 : ‖ϖ‖⁻¹ ^ n * ‖ϖ‖ ^ (n + 1) = ‖ϖ‖ := by
    rw [zpow_add₀ hp.ne', ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hp.ne', one_zpow]; simp
  have h3 : ‖x * ϖ ^ (n + 1)‖ ≤ 1 := by
    rw [e1, ← e2]; exact mul_le_mul_of_nonneg_right h2 hz.le
  have h4 : ‖ϖ‖ < ‖x * ϖ ^ (n + 1)‖ := by
    have h7 := mul_lt_mul_of_pos_right h1 hz
    rw [e3] at h7
    rw [e1]; exact h7
  have h5 : ‖x * ϖ ^ (n + 1)‖ = 1 := by
    by_contra h6
    exact absurd (lf.disc _ (lt_of_le_of_ne h3 h6)) (not_le.2 h4)
  rw [e1] at h5
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left h5

theorem normValuation_spec (lf : LF F q ϖ) [FiniteDimensional F A] (t : Aˣ) : ‖Algebra.norm F (t : A)‖ = ‖ϖ‖ ^ algebraNormValuation ϖ t := by
  have h : Algebra.norm F (t : A) ≠ 0 := (t.isUnit.map (Algebra.norm F)).ne_zero
  exact Classical.epsilon_spec (exists_zpow lf h)

theorem zpow_inj (lf : LF F q ϖ) {a b : ℤ} (h : ‖ϖ‖ ^ a = ‖ϖ‖ ^ b) : a = b :=
  zpow_right_injective₀ (norm_pos_iff.2 lf.ne) lf.lt.ne h

theorem normValuation_mul_units (lf : LF F q ϖ) [FiniteDimensional F A] (t t' : Aˣ) : algebraNormValuation ϖ (t * t') = algebraNormValuation ϖ t + algebraNormValuation ϖ t' := by
  apply zpow_inj lf
  rw [← normValuation_spec lf, zpow_add₀ (norm_pos_iff.2 lf.ne).ne', ← normValuation_spec lf, ← normValuation_spec lf, Units.val_mul, map_mul, norm_mul]

theorem normValuation_OAu (lf : LF F q ϖ) [FiniteDimensional F A] {w : Aˣ} (hw : w ∈ OAu (F := F) A) : algebraNormValuation ϖ w = 0 := by
  have := lf.ultra
  apply zpow_inj lf
  rw [← normValuation_spec lf, zpow_zero]
  refine Subgroup.closure_induction (p := fun (w : Aˣ) _ => ‖Algebra.norm F (w : A)‖ = 1) ?_ ?_ ?_ ?_ hw
  · rintro x ⟨h1, h2⟩
    have a1 := norm_det_le h1
    have a2 := norm_det_le h2
    have a3 : ‖Algebra.norm F (x : A)‖ * ‖Algebra.norm F ((x⁻¹ : Aˣ) : A)‖ = 1 := by
      rw [← norm_mul, ← map_mul]; simp
    nlinarith [norm_nonneg (Algebra.norm F (x : A)), norm_nonneg (Algebra.norm F ((x⁻¹ : Aˣ) : A))]
  · simp
  · intro x y _ _ hx hy
    rw [Units.val_mul, map_mul, norm_mul, hx, hy, one_mul]
  · intro x _ hx
    have a3 : ‖Algebra.norm F (x : A)‖ * ‖Algebra.norm F ((x⁻¹ : Aˣ) : A)‖ = 1 := by
      rw [← norm_mul, ← map_mul]; simp
    rwa [hx, one_mul] at a3

end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {X : A}

theorem adjoin_toSubmodule_eq_monogenicOrder : (Algebra.adjoin (oF F) {X}).toSubmodule = MonogenicOrder (F := F) X := by
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]; rfl

theorem mem_monogenicOrder {x : A} : x ∈ MonogenicOrder (F := F) X ↔ x ∈ Algebra.adjoin (oF F) {X} := by
  rw [← adjoin_toSubmodule_eq_monogenicOrder]; rfl

theorem integral_of_mem_RX (hX : IsIntegral (oF F) X) {x : A} (hx : x ∈ MonogenicOrder (F := F) X) : IsIntegral (oF F) x :=
  IsIntegral.of_mem_of_fg _ hX.fg_adjoin_singleton x (mem_monogenicOrder.1 hx)

theorem one_mem_RX₂ : (1 : A) ∈ MonogenicOrder (F := F) X := mem_monogenicOrder.2 (Subalgebra.one_mem _)

theorem monogenicOrder_mul_mem₂ {x y : A} (hx : x ∈ MonogenicOrder (F := F) X) (hy : y ∈ MonogenicOrder (F := F) X) : x * y ∈ MonogenicOrder (F := F) X :=
  mem_monogenicOrder.2 (Subalgebra.mul_mem _ (mem_monogenicOrder.1 hx) (mem_monogenicOrder.1 hy))

variable (S : IsSelfDualLatticeData q ϖ ψ (b0 lam) (MonogenicOrder (F := F) X))
include S

theorem mul_mem_Lk_RX {a b : ℤ} {x y : A} (hx : x ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) a) (hy : y ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) b) :
    x * y ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (a + b) := by
  rw [mem_uniformizerPowerLattice] at *
  have e : ϖ ^ (-(a + b)) • (x * y) = (ϖ ^ (-a) • x) * (ϖ ^ (-b) • y) := by
    rw [smul_mul_smul_comm, S.zpow_mul_self, neg_add]
  rw [e]
  exact monogenicOrder_mul_mem₂ hx hy

theorem ratio {C N : ℕ} {c t₁ t₂ : Aˣ} (hc : ((c⁻¹ : Aˣ) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-C))
    (h1 : (c : A) * ((t₁⁻¹ : Aˣ) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-N))
    (hm : (t₁ : A) - t₂ ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) ((N + C : ℕ) : ℤ)) : (t₂ : A) * ((t₁⁻¹ : Aˣ) : A) ∈ MonogenicOrder (F := F) X := by
  have e : (t₂ : A) * ((t₁⁻¹ : Aˣ) : A) = 1 - ((t₁ : A) - t₂) * ((c : A) * ((t₁⁻¹ : Aˣ) : A)) * ((c⁻¹ : Aˣ) : A) := by
    have e1 : (c : A) * ((c⁻¹ : Aˣ) : A) = 1 := Units.mul_inv c
    have e2 : (t₁ : A) * ((t₁⁻¹ : Aˣ) : A) = 1 := Units.mul_inv t₁
    linear_combination (-((t₁ : A) - t₂) * ((t₁⁻¹ : Aˣ) : A)) * e1 * (-1) + (-1 : A) * e2 * (-1)
  have h2 := mul_mem_Lk_RX S (mul_mem_Lk_RX S hm h1) hc
  have e3 : (((N + C : ℕ) : ℤ) + -(N : ℤ) + -(C : ℤ)) = 0 := by push_cast; ring
  rw [e3, IsSelfDualLatticeData.Lk_zero_eq_self] at h2
  rw [e]
  exact Submodule.sub_mem _ one_mem_RX₂ h2

theorem ratio_mem_integralUnits (hX : IsIntegral (oF F) X) {C N : ℕ} {c t₁ t₂ : Aˣ} (hc : ((c⁻¹ : Aˣ) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-C))
    (h1 : (c : A) * ((t₁⁻¹ : Aˣ) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-N))
    (h2 : (c : A) * ((t₂⁻¹ : Aˣ) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-N))
    (hm : (t₁ : A) - t₂ ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) ((N + C : ℕ) : ℤ)) : t₁⁻¹ * t₂ ∈ OAu (F := F) A := by
  have a1 := ratio S hc h1 hm
  have a2 := ratio S hc h2 (t₁ := t₂) (t₂ := t₁) (by
    have := Submodule.neg_mem _ hm
    rwa [neg_sub] at this)
  apply Subgroup.subset_closure
  refine ⟨?_, ?_⟩
  · have : ((t₁⁻¹ * t₂ : Aˣ) : A) = (t₂ : A) * ((t₁⁻¹ : Aˣ) : A) := by rw [Units.val_mul, mul_comm]
    rw [this]; exact integral_of_mem_RX hX a1
  · have : (((t₁⁻¹ * t₂)⁻¹ : Aˣ) : A) = (t₁ : A) * ((t₂⁻¹ : Aˣ) : A) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
    rw [this]; exact integral_of_mem_RX hX a2

omit S in
def oo (ϖ : F) (Φ : A × A → ℂ) (c : A) (t : Aˣ) : ℂ :=
  (-1 : ℂ) ^ algebraNormValuation ϖ t * Φ ((t : A), c * ((t⁻¹ : Aˣ) : A))

omit S in
theorem Orb_eq (Φ : A × A → ℂ) (c : A) :
    GeneralLinearOrbitalIntegral ϖ Φ c = ∑ᶠ t : Aˣ ⧸ OAu (F := F) A, oo ϖ Φ c (Quotient.out (s := QuotientGroup.leftRel _) t) := rfl

theorem orb_fin (hX : IsIntegral (oF F) X) {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ ((MonogenicOrder (F := F) X).prod (MonogenicOrder (F := F) X)) N Φ) (c : Aˣ) :
    (Function.support fun t : Aˣ ⧸ OAu (F := F) A => oo ϖ Φ c (Quotient.out (s := QuotientGroup.leftRel _) t)).Finite := by
  obtain ⟨C, -, hC⟩ := S.exists_K 0 ((c⁻¹ : Aˣ) : A)
  obtain ⟨T, hT⟩ := S.rep_ex (2 * N + C) (-N)
  have e : -(N : ℤ) + ((2 * N + C : ℕ) : ℤ) = ((N + C : ℕ) : ℤ) := by push_cast; ring
  rw [e] at hT
  set o : Aˣ ⧸ OAu (F := F) A → Aˣ := fun t => Quotient.out (s := QuotientGroup.leftRel _) t with ho
  have hsup : ∀ t ∈ (Function.support fun t : Aˣ ⧸ OAu (F := F) A => oo ϖ Φ c (o t)),
      ((o t : Aˣ) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-N) ∧ (c : A) * (((o t)⁻¹ : Aˣ) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-N) := by
    intro t ht
    by_contra h1
    apply ht
    simp only [oo]
    rw [h.2 _ fun h2 => h1 (mem_uniformizerPowerLattice_prod.1 h2), mul_zero]
  have hex : ∀ t ∈ (Function.support fun t : Aˣ ⧸ OAu (F := F) A => oo ϖ Φ c (o t)),
      ∃ r ∈ T, ((o t : Aˣ) : A) - r ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) ((N + C : ℕ) : ℤ) := fun t ht => hT.2.1 _ (hsup t ht).1
  choose! f hf hf' using hex
  refine Set.Finite.of_finite_image (f := f) (T.finite_toSet.subset ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact hf t ht
  · intro t₁ h1 t₂ h2 he
    have h3 : ((o t₁ : Aˣ) : A) - (o t₂ : Aˣ) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) ((N + C : ℕ) : ℤ) := by
      have := Submodule.sub_mem _ (hf' t₁ h1) (hf' t₂ h2)
      rw [he] at this
      simpa using this
    have h4 := ratio_mem_integralUnits S hX hC (hsup t₁ h1).2 (hsup t₂ h2).2 h3
    have h5 : (QuotientGroup.mk (o t₁) : Aˣ ⧸ OAu (F := F) A) = QuotientGroup.mk (o t₂) := QuotientGroup.eq.2 h4
    rwa [show (QuotientGroup.mk (o t₁) : Aˣ ⧸ OAu (F := F) A) = t₁ from QuotientGroup.out_eq' t₁,
      show (QuotientGroup.mk (o t₂) : Aˣ ⧸ OAu (F := F) A) = t₂ from QuotientGroup.out_eq' t₂] at h5

theorem orb_sub (hX : IsIntegral (oF F) X) {N : ℕ} {Φ Φ' : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ ((MonogenicOrder (F := F) X).prod (MonogenicOrder (F := F) X)) N Φ)
    (h' : IsPeriodicSupportedAtLevel ϖ ((MonogenicOrder (F := F) X).prod (MonogenicOrder (F := F) X)) N Φ') (c : Aˣ) :
    GeneralLinearOrbitalIntegral ϖ (fun p => Φ p - Φ' p) c = GeneralLinearOrbitalIntegral ϖ Φ c - GeneralLinearOrbitalIntegral ϖ Φ' c := by
  simp only [Orb_eq]
  rw [← finsum_sub_distrib (orb_fin S hX h c) (orb_fin S hX h' c)]
  refine finsum_congr fun t => ?_
  simp only [oo]; ring

omit S in
theorem orb_mul (k : ℂ) (Φ : A × A → ℂ) (c : A) :
    GeneralLinearOrbitalIntegral ϖ (fun p => k * Φ p) c = k * GeneralLinearOrbitalIntegral ϖ Φ c := by
  simp only [Orb_eq]
  rw [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun t => ?_
  simp only [oo, smul_eq_mul]; ring

omit S in
theorem orb_nn (s : F) (Φ : A × A → ℂ) (c : Aˣ) :
    GeneralLinearOrbitalIntegral ϖ (nn lam ψ s Φ) c = ψ (s * lam c) * GeneralLinearOrbitalIntegral ϖ Φ c := by
  simp only [Orb_eq]
  rw [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun t => ?_
  simp only [oo, nn, smul_eq_mul]
  have : ((Quotient.out (s := QuotientGroup.leftRel (OAu (F := F) A)) t : Aˣ) : A) *
      ((c : A) * (((Quotient.out (s := QuotientGroup.leftRel (OAu (F := F) A)) t)⁻¹ : Aˣ) : A)) = c := by
    rw [mul_left_comm, Units.mul_inv, mul_one]
  rw [this]; ring

end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}

theorem IsSelfDualLatticeData.Sn_of_schwartz {β : V → V → F} {L₀ : Submodule (oF F) V} (S : IsSelfDualLatticeData q ϖ ψ β L₀) {Φ : V → ℂ} (h : IsSchwartzBruhat₄ (F := F) Φ) :
    ∃ N, IsPeriodicSupportedAtLevel ϖ L₀ N Φ := by
  obtain ⟨M, M', hM, hM', -, h1, h2⟩ := h
  obtain ⟨N₁, a1⟩ := S.lat_bounds hM
  obtain ⟨N₂, a2⟩ := S.lat_bounds hM'
  refine ⟨max N₁ N₂, fun x m hm => h1 x m ((a1 _ (by omega)).1 hm), fun x hx => h2 x fun h3 => hx ?_⟩
  exact (a2 _ (by omega)).2 h3

theorem IsSelfDualLatticeData.schwartzBruhat_of_isPeriodicSupportedAtLevel {β : V → V → F} {L₀ : Submodule (oF F) V} (S : IsSelfDualLatticeData q ϖ ψ β L₀) {N : ℕ} {Φ : V → ℂ} (h : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) :
    IsSchwartzBruhat₄ (F := F) Φ :=
  ⟨_, _, S.isLattice_uniformizerPowerLattice N, S.isLattice_uniformizerPowerLattice (-N), S.Lk_natCast_le_Lk_neg N, h.1, h.2⟩

variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {X : A}

def gt (F : Type) [NormedField F] [Algebra F A] (t : Aˣ) : (A × A) ≃ₗ[F] (A × A) where
  toFun p := ((t : A) * p.1, ((t⁻¹ : Aˣ) : A) * p.2)
  invFun p := (((t⁻¹ : Aˣ) : A) * p.1, (t : A) * p.2)
  map_add' p p' := by simp [mul_add]
  map_smul' c p := by simp
  left_inv p := by simp
  right_inv p := by simp

theorem gt_iso (t : Aˣ) (x y : A × A) : splitPairing lam (gt F t x) (gt F t y) = splitPairing lam x y := by
  have e : (t : A) * ((t⁻¹ : Aˣ) : A) = 1 := Units.mul_inv t
  simp only [splitPairing, gt, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  linear_combination (x.1 * y.2 + y.1 * x.2) * e

theorem inv_four {R : Submodule (oF F) A} (S : IsSelfDualLatticeData q ϖ ψ (b0 lam) R) {N : ℕ} {Ψ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Ψ)
    (hI : IsIntegralUnitInvariant (F := F) Ψ) : IsIntegralUnitInvariant (F := F) (four (splitPairing lam) ψ Ψ) := by
  intro t ht x y
  exact (S2 S).four_iso (gt F t) (gt_iso t) h (fun p => hI t ht p.1 p.2) (x, y)

theorem inv_nn {Ψ : A × A → ℂ} (s : F) (hI : IsIntegralUnitInvariant (F := F) Ψ) : IsIntegralUnitInvariant (F := F) (nn lam ψ s Ψ) := by
  intro t ht x y
  have e : (t : A) * ((t⁻¹ : Aˣ) : A) = 1 := Units.mul_inv t
  have e1 : (t : A) * x * (((t⁻¹ : Aˣ) : A) * y) = x * y := by linear_combination (x * y) * e
  simp only [nn]
  rw [hI t ht x y, e1]

theorem inv_sub {Ψ Ψ' : A × A → ℂ} (hI : IsIntegralUnitInvariant (F := F) Ψ) (hI' : IsIntegralUnitInvariant (F := F) Ψ') :
    IsIntegralUnitInvariant (F := F) (fun p => Ψ p - Ψ' p) := by
  intro t ht x y
  simp only
  rw [hI t ht x y, hI' t ht x y]

theorem oo_inv_of_invGL (lf : LF F q ϖ) [FiniteDimensional F A] {Φ : A × A → ℂ} (hI : IsIntegralUnitInvariant (F := F) Φ) (c : A) (t : Aˣ)
    {w : Aˣ} (hw : w ∈ OAu (F := F) A) : oo ϖ Φ c (t * w) = oo ϖ Φ c t := by
  simp only [oo]
  rw [normValuation_mul_units lf, normValuation_OAu lf hw, add_zero]
  congr 1
  have := hI w hw (t : A) (c * ((t⁻¹ : Aˣ) : A))
  rw [← this]
  congr 2
  · rw [Units.val_mul, mul_comm]
  · rw [mul_inv_rev, Units.val_mul]; ring

def uU (A : Type) [CommRing A] [Algebra F A] (u : F) (hu : u ≠ 0) : Aˣ := Units.map (algebraMap F A).toMonoidHom (Units.mk0 u hu)

theorem coe_algebraMapUnit {u : F} (hu : u ≠ 0) : ((uU A u hu : Aˣ) : A) = algebraMap F A u := rfl

theorem orb_scale (lf : LF F q ϖ) [FiniteDimensional F A] {Φ : A × A → ℂ} (hI : IsIntegralUnitInvariant (F := F) Φ) {u : F} (hu : u ≠ 0) (c : Aˣ) :
    GeneralLinearOrbitalIntegral ϖ (fun p : A × A => Φ (u • p)) (c : A) =
      ((-1 : ℂ) ^ algebraNormValuation ϖ (uU A u hu))⁻¹ * GeneralLinearOrbitalIntegral ϖ Φ ((uU A u hu * uU A u hu * c : Aˣ) : A) := by
  set U := uU A u hu with hU
  have hmk : (QuotientGroup.mk U : Aˣ ⧸ OAu (F := F) A) = QuotientGroup.mk U := rfl
  simp only [Orb_eq]
  have hR := finsum_comp_equiv (Equiv.mulLeft (QuotientGroup.mk U : Aˣ ⧸ OAu (F := F) A))
    (f := fun t => oo ϖ Φ ((U * U * c : Aˣ) : A) (Quotient.out (s := QuotientGroup.leftRel _) t))
  rw [← hR, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun t => ?_
  simp only [Equiv.coe_mulLeft, smul_eq_mul]
  set r := (Quotient.out (s := QuotientGroup.leftRel (OAu (F := F) A)) t : Aˣ) with hr
  have e1 : (QuotientGroup.mk U : Aˣ ⧸ OAu (F := F) A) * t = QuotientGroup.mk (U * r) := by
    rw [QuotientGroup.mk_mul]
    congr 1
    exact (QuotientGroup.out_eq' t).symm
  rw [e1]
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (OAu (F := F) A) (U * r)
  have e2 : Quotient.out (s := QuotientGroup.leftRel (OAu (F := F) A)) (QuotientGroup.mk (U * r) : Aˣ ⧸ OAu (F := F) A) = U * r * w := hw
  rw [e2, oo_inv_of_invGL lf hI _ _ w.2]
  simp only [oo]
  have hne : ((-1 : ℂ) ^ algebraNormValuation ϖ U) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [normValuation_mul_units lf, zpow_add₀ (by norm_num)]
  have e3 : u • (((r : A), (c : A) * ((r⁻¹ : Aˣ) : A)) : A × A) =
      (((U * r : Aˣ) : A), ((U * U * c : Aˣ) : A) * (((U * r)⁻¹ : Aˣ) : A)) := by
    have e4 : (U : A) * ((U⁻¹ : Aˣ) : A) = 1 := Units.mul_inv U
    have e5 : ∀ x : A, u • x = (U : A) * x := fun x => by rw [Algebra.smul_def]; rfl
    rw [Prod.smul_mk, e5, e5, Units.val_mul, mul_inv_rev, Units.val_mul, Units.val_mul, Units.val_mul]
    congr 1
    linear_combination (-(U : A) * c * ((r⁻¹ : Aˣ) : A)) * e4
  rw [e3]
  field_simp

theorem orb_bdd {R : Submodule (oF F) A} (hmul : ∀ {a b : ℤ} {x y : A}, x ∈ UniformizerPowerLattice ϖ R a → y ∈ UniformizerPowerLattice ϖ R b → x * y ∈ UniformizerPowerLattice ϖ R (a + b))
    {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) {c : Aˣ} (hc : GeneralLinearOrbitalIntegral ϖ Φ c ≠ 0) :
    (c : A) ∈ UniformizerPowerLattice ϖ R (-N + -N) := by
  by_contra h1
  apply hc
  rw [Orb_eq]
  apply finsum_eq_zero_of_forall_eq_zero
  intro t
  simp only [oo]
  set r := (Quotient.out (s := QuotientGroup.leftRel (OAu (F := F) A)) t : Aˣ)
  rw [h.2 _, mul_zero]
  intro h2
  obtain ⟨h3, h4⟩ := mem_uniformizerPowerLattice_prod.1 h2
  apply h1
  have := hmul h3 h4
  simp only at this
  have e : (r : A) * ((c : A) * ((r⁻¹ : Aˣ) : A)) = c := by
    rw [mul_left_comm, Units.mul_inv, mul_one]
  rwa [e] at this

theorem no_big [Nontrivial A] (lf : LF F q ϖ) (hX : IsIntegral (oF F) X) : ¬ ((ϖ⁻¹) • (1 : A)) ∈ MonogenicOrder (F := F) X := by
  intro h
  have := lf.ultra
  have h1 := integral_of_mem_RX hX h
  rw [← Algebra.algebraMap_eq_smul_one, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F A).injective] at h1
  have h2 := norm_of_integral h1
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 lf.ne
  rw [norm_inv] at h2
  exact absurd ((one_lt_inv₀ hp).2 lf.lt) (not_lt.2 h2)

end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {X : A}

theorem core {a b : F} [Nontrivial A] (D : Dat F q ϖ a b A X lam) (hψ : HasUnitConductor₂ ϖ ψ)
    (W : ∀ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ → IsIntegralUnitInvariant (F := F) Ψ → (∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Ψ c = 0) →
      ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) c = 0)
    {Ψ : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Ψ) (hI : IsIntegralUnitInvariant (F := F) Ψ)
    (hF : ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) c = GeneralLinearOrbitalIntegral ϖ Ψ c)
    (hv : ∀ c : Aˣ, 1 ≤ ‖lam c‖ → GeneralLinearOrbitalIntegral ϖ Ψ c = 0) (c : Aˣ) : GeneralLinearOrbitalIntegral ϖ Ψ c = 0 := by
  have S := selfDualLatticeData_order D hψ
  have S2' := S2 S
  have lf := S.lf
  have hult := lf.ultra
  have fd : FiniteDimensional F A := D.2.2.1
  have hX : IsIntegral (oF F) X := D.2.2.2.2.1
  have hne := lf.ne
  have hpos : 0 < ‖ϖ‖ := norm_pos_iff.2 hne
  obtain ⟨N, h⟩ := S2'.Sn_of_schwartz hS
  have nstep : ∀ (Φ : A × A → ℂ) (s : F), ‖s‖ ≤ ‖ϖ‖⁻¹ → (∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Φ c = GeneralLinearOrbitalIntegral ϖ Ψ c) →
      ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (nn lam ψ s Φ) c = GeneralLinearOrbitalIntegral ϖ Ψ c := by
    intro Φ s hs hΦ c
    rw [orb_nn, hΦ]
    by_cases h0 : GeneralLinearOrbitalIntegral ϖ Ψ c = 0
    · rw [h0, mul_zero]
    · have h1 : ‖lam c‖ ≤ ‖ϖ‖ := lf.disc _ (not_le.1 fun h2 => h0 (hv c h2))
      have h2 : ‖s * lam c‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖s‖ * ‖lam c‖ ≤ ‖ϖ‖⁻¹ * ‖ϖ‖ := mul_le_mul hs h1 (norm_nonneg _) (by positivity)
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      rw [S.addChar_eq_one_of_norm_le_one₂ h2, one_mul]
  have fstep : ∀ (K : ℕ) (Φ : A × A → ℂ), IsPeriodicSupportedAtLevel ϖ ((MonogenicOrder (F := F) X).prod (MonogenicOrder (F := F) X)) K Φ → IsIntegralUnitInvariant (F := F) Φ →
      (∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Φ c = GeneralLinearOrbitalIntegral ϖ Ψ c) → ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Φ) c = GeneralLinearOrbitalIntegral ϖ Ψ c := by
    intro K Φ hK hIΦ hΦ c
    have a1 := S2'.Sn_of_le (le_max_left K N) hK
    have a2 := S2'.Sn_of_le (le_max_right K N) h
    have a3 := S2'.Sn_sub_fun a1 a2
    have a4 := W _ (S2'.schwartzBruhat_of_isPeriodicSupportedAtLevel a3) (inv_sub hIΦ hI) (fun c => by
      rw [orb_sub S hX a1 a2, hΦ, sub_self]) c
    have a5 : four (splitPairing lam) ψ (fun p => Φ p - Ψ p) = fun y => four (splitPairing lam) ψ Φ y - four (splitPairing lam) ψ Ψ y := by
      funext y; exact S2'.four_sub a1 a2 y
    rw [a5, orb_sub S hX (S2'.isPeriodicSupportedAtLevel_fourier a1) (S2'.isPeriodicSupportedAtLevel_fourier a2), hF, sub_eq_zero] at a4
    exact a4
  have ha : ‖ϖ⁻¹‖ ≤ ‖ϖ‖⁻¹ := by rw [norm_inv]
  have hs : ‖ϖ‖ ≤ ‖ϖ‖⁻¹ := lf.lt.le.trans ((one_le_inv₀ hpos).2 lf.lt.le)
  have h1 := Sn_succ_nn (ψ := ψ) S h ha
  have i1 := inv_nn (lam := lam) (ψ := ψ) ϖ⁻¹ hI
  have o1 := nstep Ψ ϖ⁻¹ ha fun _ => rfl
  have o2 := fstep _ _ h1 i1 o1
  have g1 := S2'.isPeriodicSupportedAtLevel_fourier (ψ := ψ) h1
  have h2 := Sn_succ_nn (ψ := ψ) S g1 hs
  have i2 := inv_nn (lam := lam) (ψ := ψ) ϖ (inv_four S h1 i1)
  have o3 := nstep _ ϖ hs o2
  have o4 := fstep _ _ h2 i2 o3
  have o5 := nstep _ ϖ⁻¹ ha o4
  have hrel := funext (rel (ψ := ψ) S h)
  rw [hrel] at o5
  have hu : -ϖ⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hne)
  set U : Aˣ := uU A (-ϖ⁻¹) hu with hU
  have hstep : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Ψ c = κ * GeneralLinearOrbitalIntegral ϖ Ψ ((U * U * c : Aˣ) : A) := by
    refine ⟨S.e * ((-1 : ℂ) ^ algebraNormValuation ϖ U)⁻¹, ?_, fun c => ?_⟩
    · have he : (S.e : ℂ) ≠ 0 := by exact_mod_cast S.e_pos.ne'
      exact mul_ne_zero he (inv_ne_zero (zpow_ne_zero _ (by norm_num)))
    · have hs2 := orb_scale lf (inv_four S h hI) hu c
      rw [← hU] at hs2
      rw [← o5 c, orb_mul, hs2, hF (U * U * c), ← mul_assoc]
  obtain ⟨κ, hκ0, step⟩ := hstep
  have iter : ∀ (k : ℕ) (c : Aˣ), GeneralLinearOrbitalIntegral ϖ Ψ c = κ ^ k * GeneralLinearOrbitalIntegral ϖ Ψ (((U * U) ^ k * c : Aˣ) : A) := by
    intro k
    induction k with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      have e : U * U * ((U * U) ^ k * c) = (U * U) ^ (k + 1) * c := by rw [pow_succ']; simp only [mul_assoc]
      rw [ih c, step ((U * U) ^ k * c), e, pow_succ κ, mul_assoc]
  by_contra hc
  have hb : ∀ k : ℕ, ((((U * U) ^ k * c : Aˣ)) : A) ∈ UniformizerPowerLattice ϖ (MonogenicOrder (F := F) X) (-N + -N) := by
    intro k
    refine orb_bdd (fun hx hy => mul_mem_Lk_RX S hx hy) h (c := (U * U) ^ k * c) fun h0 => hc ?_
    rw [iter k c, h0, mul_zero]
  obtain ⟨C, -, hC⟩ := S.exists_K 0 ((c⁻¹ : Aˣ) : A)
  set k := N + N + C + 1 with hk
  have h3 := mul_mem_Lk_RX S (hb k) hC
  have e1 : (((U * U) ^ k * c : Aˣ) : A) * ((c⁻¹ : Aˣ) : A) = ϖ ^ (-((2 * k : ℕ) : ℤ)) • (1 : A) := by
    have e2 : (((U * U) ^ k * c : Aˣ) : A) * ((c⁻¹ : Aˣ) : A) = (((U * U) ^ k : Aˣ) : A) := by
      rw [Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
    rw [e2, Units.val_pow_eq_pow_val, Units.val_mul, coe_algebraMapUnit, ← map_mul, ← map_pow, Algebra.algebraMap_eq_smul_one]
    congr 1
    rw [neg_mul_neg, zpow_neg, zpow_natCast, pow_mul, ← inv_pow, sq, mul_inv]
  rw [e1] at h3
  apply no_big (X := X) lf hX
  rw [mem_uniformizerPowerLattice] at h3
  rw [S.smul_smul_z] at h3
  set m : ℤ := -(-(N : ℤ) + -(N : ℤ) + -(C : ℤ)) + -((2 * k : ℕ) : ℤ) with hm
  have hm1 : m ≤ -1 := by
    rw [hm, hk]; push_cast; omega
  have h4 : ϖ ^ (-1 - m) • ϖ ^ m • (1 : A) ∈ MonogenicOrder (F := F) X :=
    smul_mem' _ (S.norm_zpow_le (by omega)) h3
  rw [S.smul_smul_z] at h4
  have e3 : -1 - m + m = -1 := by ring
  rwa [e3, zpow_neg_one] at h4

end UnitaryTraceFormula.LatticeQuotientRepresentatives

namespace UnitaryTraceFormula.Fl
theorem w4 : W4 := by
  intro F _ q ϖ a b A _ _ X lam ψ hW W1h hnt Ψ hS hI hF hv c
  exact UnitaryTraceFormula.LatticeQuotientRepresentatives.core hW.1 hW.2.2 (W1h F q ϖ a b A X lam ψ hW) hS hI hF hv c
end UnitaryTraceFormula.Fl
end
end
