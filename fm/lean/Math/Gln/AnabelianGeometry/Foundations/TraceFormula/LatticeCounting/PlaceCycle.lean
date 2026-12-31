import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Colength
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V W : P X.kb X.L}

theorem valuation_map_eq_iff_of_comap_eq {F L : Type} [Field F] [Field L] (f : F →+* L) {A : ValuationSubring L} {B : ValuationSubring F} (h : A.comap f = B)
    (a b : F) : A.valuation (f a) = A.valuation (f b) ↔ B.valuation a = B.valuation b := by
  have : (A.valuation.comap f).IsEquiv B.valuation := Valuation.isEquiv_iff_val_le_one.2 fun {y} => by
    rw [Valuation.comap_apply, A.valuation_le_one_iff, B.valuation_le_one_iff, ← h]; rfl
  exact this.eq_iff

structure IsPlaceCycleAbove (X : Ce ka K) (x : P ka K) (t : K) (V : P X.kb X.L) : Prop where
  H : LocalExtensionProperties X x t
  hV : liesOverPlace₄ X x V
  pc : ∀ W, (pl X W).1 = W.1.comap (X.θ : X.L →+* X.L)
  orb : ∀ W, liesOverPlace₄ X x W → ∃ i, (pl X)^[i] W = V
  per : minimalPeriod (pl X) V = Nat.gcd X.n x.deg
  n1 : 1 ≤ X.n
  deg : V.deg * Nat.gcd X.n x.deg = x.deg

theorem ov_pl_iterate_of_comap (pc : ∀ W, (pl X W).1 = W.1.comap (X.θ : X.L →+* X.L)) (h : liesOverPlace₄ X x W) (i : ℕ) : liesOverPlace₄ X x ((pl X)^[i] W) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [iterate_succ_apply', liesOverPlace₄, pc, ← ih]
    ext a; simp

theorem mem_iterate_placeTwist_iff (pc : ∀ W, (pl X W).1 = W.1.comap (X.θ : X.L →+* X.L)) (i : ℕ) (W) (a) :
    a ∈ ((pl X)^[i] W).1 ↔ (X.θ ^ i) a ∈ W.1 := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', pc, pow_succ]; exact ih _

theorem exists_isPlaceCycleAbove (h : E0) (hX : X.IsValidConstantExtension) (hV : liesOverPlace₄ X x V) : ∃ t, IsPlaceCycleAbove X x t V := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX.2.1 x
  have H := localExtensionProperties_of_isUnif h hX ht
  obtain ⟨-, h1, -, -, -, h3, h4⟩ := h ka K X ℚ 1 hX le_rfl
  obtain ⟨h5, h6, -⟩ := h4 x
  have pc := fun W => (h3 W).2
  refine ⟨t, H, hV, pc, fun W hW => (h6 W hW).2.2 V hV, ?_, h1, (h6 V hV).1⟩
  have hp : IsPeriodicPt (pl X) X.n V := Subtype.ext (by ext a; rw [mem_iterate_placeTwist_iff pc, H.ord]; rfl)
  have h0 := hp.minimalPeriod_pos h1
  rw [← h5, ← Set.ncard_Iio_nat (minimalPeriod (pl X) V), ← (iterate_injOn_Iio_minimalPeriod (f := pl X) (x := V)).ncard_image]
  congr 1
  ext W
  refine ⟨?_, fun hW => ?_⟩
  · rintro ⟨i, -, rfl⟩; exact ov_pl_iterate_of_comap pc hV i
  · obtain ⟨i, hi⟩ := (h6 V hV).2.2 W hW
    exact ⟨_, Nat.mod_lt i h0, iterate_mod_minimalPeriod_eq.trans hi⟩

variable (H : IsPlaceCycleAbove X x t V) {δ c d u : G X k}
include H

theorem gcd_degree_pos : 0 < Nat.gcd X.n x.deg := Nat.gcd_pos_of_pos_left _ H.n1
theorem pl_iterate_gcd_mul (a : ℕ) : (pl X)^[Nat.gcd X.n x.deg * a] V = V := by
  rw [← H.per]; exact (isPeriodicPt_minimalPeriod _ _).mul_const a

theorem isIntegralAtPlace_tg_iff : IsIntegralMatrixAtPlace W (tg X u) ↔ IsIntegralMatrixAtPlace (pl X W) u := by
  rw [IsIntegralMatrixAtPlace, IsIntegralMatrixAtPlace, H.pc]; rfl
theorem tg_mem_kx_iff : tg X u ∈ Kx k W ↔ u ∈ Kx k (pl X W) := by
  rw [mem_kx_iff_isIntegralAtPlace, mem_kx_iff_isIntegralAtPlace, ← map_inv, isIntegralAtPlace_tg_iff H, isIntegralAtPlace_tg_iff H]
theorem iterate_twist_mem_maximalCompact_iff (i : ℕ) : (tg X)^[i] u ∈ Kx k W ↔ u ∈ Kx k ((pl X)^[i] W) := by
  induction i generalizing W with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', tg_mem_kx_iff H, ih]; rfl
theorem it_tg (h : IsIntegralAbove₂ X x u) : IsIntegralAbove₂ X x (tg X u) := fun _ hW => (isIntegralAtPlace_tg_iff H).2 (h _ (ov_pl_iterate_of_comap H.pc hW 1))
theorem tg_mem_kb_zero (h : u ∈ Kb X x 0) : tg X u ∈ Kb X x 0 :=
  mem_level_zero_iff_forall_over.2 fun _ hW => (tg_mem_kx_iff H).2 (mem_level_zero_iff_forall_over.1 h _ (ov_pl_iterate_of_comap H.pc hW 1))

theorem valuation_det_iterate_eq_iff_pl_iterate (i : ℕ) (r : ℤ) : W.1.valuation ((tg X)^[i] u).val.det = W.1.valuation (algebraMap K X.L t) ^ r ↔
    ((pl X)^[i] W).1.valuation u.val.det = ((pl X)^[i] W).1.valuation (algebraMap K X.L t) ^ r := by
  induction i generalizing W with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply, ← ih, ← map_zpow₀ (pl X W).1.valuation, ← valuation_map_eq_iff_of_comap_eq _ (H.pc W).symm, RingHom.map_det]
    simp only [map_zpow₀, RingHom.coe_coe, AlgEquiv.commutes]; rfl

omit H in
theorem twist_iterate_eq_norm_mul (i : ℕ) : (fun g => δ * tg X g)^[i] c = nm (tg X) i δ * (tg X)^[i] c := by
  induction i generalizing c with
  | zero => simp [nm]
  | succ i ih => rw [iterate_succ_apply, ih, twistedNorm_succ, iterate_map_mul, mul_assoc]; rfl

omit H in
theorem iterate_twistedMul_inv_mul (i : ℕ) : ((fun g => δ * tg X g)^[i] c)⁻¹ * (fun g => δ * tg X g)^[i] d = (tg X)^[i] (c⁻¹ * d) := by
  rw [twist_iterate_eq_norm_mul, twist_iterate_eq_norm_mul, iterate_map_mul, iterate_map_inv]; group

theorem iterate_mul_tg_eq_nm_mul : (fun g => δ * tg X g)^[X.n] c = TwistedNorm₃ X δ * c := by rw [twist_iterate_eq_norm_mul, iterate_tg_degree_eq_self H.H]; rfl

omit H in
theorem theta_comp_mulVec (v : Fin k → X.L) : X.θ ∘ (u.val *ᵥ v) = (tg X u).val *ᵥ (X.θ ∘ v) :=
  funext fun i => RingHom.map_mulVec (X.θ : X.L →+* X.L) _ _ i

theorem iterate_semilinear_mem_columnLattice_iff (i : ℕ) (v : Fin k → X.L) : (fun w => δ.val *ᵥ (X.θ ∘ w))^[i] v ∈ ColumnLattice W ((fun g => δ * tg X g)^[i] c) ↔
    v ∈ ColumnLattice ((pl X)^[i] W) c := by
  induction i generalizing W with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply' _ _ v, iterate_succ_apply, ← ih, mulVec_mem_columnLattice_mul_iff, mem_columnLattice_iff, mem_columnLattice_iff,
      ← map_inv, ← theta_comp_mulVec, H.pc]
    rfl

omit H in
def IsUnitAwayFromPlace (X : Ce ka K) (x : P ka K) (δ : G X k) (V : P X.kb X.L) (c : G X k) : Prop :=
  ∀ W, liesOverPlace₄ X x W → W ≠ V → c⁻¹ * δ * tg X c ∈ Kx k W

theorem inv_mul_twist_iterate_mem_integralGL (h : IsUnitAwayFromPlace X x δ V c) : (δ * tg X c)⁻¹ * (fun g => δ * tg X g)^[Nat.gcd X.n x.deg] c ∈ Kx k V := by
  have : ∀ i, i < Nat.gcd X.n x.deg → (δ * tg X c)⁻¹ * (fun g => δ * tg X g)^[i + 1] c ∈ Kx k V := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := (iterate_twist_mem_maximalCompact_iff H (i + 1)).2 (h _ (ov_pl_iterate_of_comap H.pc H.hV (i + 1))
        (not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (H.per ▸ hi)))
      rw [mul_assoc, ← iterate_twistedMul_inv_mul (δ := δ)] at h1
      have := mul_mem (ih (by omega)) h1
      rwa [mul_assoc, mul_inv_cancel_left] at this
  have h0 := gcd_degree_pos H
  have := this (Nat.gcd X.n x.deg - 1) (by omega)
  rwa [Nat.sub_add_cancel h0] at this

theorem iterate_gcd_mem_columnLattice_iff (h : IsUnitAwayFromPlace X x δ V c) (v : Fin k → X.L) :
    (fun w => δ.val *ᵥ (X.θ ∘ w))^[Nat.gcd X.n x.deg] v ∈ ColumnLattice V (δ * tg X c) ↔ v ∈ ColumnLattice V c := by
  have := pl_iterate_gcd_mul H 1
  rw [mul_one] at this
  rw [columnLattice_eq_of_inv_mul_mem (inv_mul_twist_iterate_mem_integralGL H h), iterate_semilinear_mem_columnLattice_iff H, this]

omit H in
theorem valuation_det_eq_one_of_mem_kx {V : P ka K} {g : GL (Fin k) K} (h : g ∈ Kx k V) : V.1.valuation g.val.det = 1 := by
  obtain ⟨u, rfl⟩ := h
  exact (congrArg V.1.valuation (V.1.subtype.map_det u.val)).symm.trans
    ((V.1.valuation_eq_one_iff _).1 (Matrix.isUnits_det_units u))

theorem valuation_det_twistedConj_eq_zpow (h : IsUnitAwayFromPlace X x δ V c) {γ} {j j₀ : ℤ} (hP : IsEllipticNormPair X γ δ) (hd : HasIntegralCharpolyDetValuation x γ j₀) (hj : j₀ * x.deg = j * X.n * V.deg)
    (hx : x.deg ≠ 0) : V.1.valuation (c⁻¹ * δ * tg X c).val.det = V.1.valuation (algebraMap K X.L t) ^ j := by
  have hu := H.H.up V H.hV
  have h0 := valuation_unif_pos₃ hu
  obtain ⟨r, hr⟩ := IdeleDivisorExistence.ord_ex H.H.ok.2.2.1 V _ (Matrix.isUnits_det_units (c⁻¹ * δ * tg X c)).ne_zero
  have hr := hr _ hu
  have h1 : V.1.valuation (c⁻¹ * (fun g => δ * tg X g)^[Nat.gcd X.n x.deg] c).val.det = V.1.valuation (algebraMap K X.L t) ^ r := by
    rw [← hr, ← mul_one (V.1.valuation (c⁻¹ * δ * tg X c).val.det), ← valuation_det_eq_one_of_mem_kx (inv_mul_twist_iterate_mem_integralGL H h), ← map_mul, ← det_mul, ← Units.val_mul]
    congr 3; group
  have h2 : ∀ a : ℕ, V.1.valuation (c⁻¹ * (fun g => δ * tg X g)^[Nat.gcd X.n x.deg * a] c).val.det =
      V.1.valuation (algebraMap K X.L t) ^ (r * a) := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      have := (valuation_det_iterate_eq_iff_pl_iterate H (Nat.gcd X.n x.deg * a) r).2 ((pl_iterate_gcd_mul H a).symm ▸ h1)
      rw [Nat.cast_succ, mul_add_one r, zpow_add₀ h0.ne', ← ih, ← this, ← map_mul, ← det_mul, ← Units.val_mul,
        ← iterate_twistedMul_inv_mul (δ := δ), mul_add_one, iterate_add_apply, mul_assoc, mul_inv_cancel_left]
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left X.n x.deg
  have h3 := h2 a
  have h4 : (c⁻¹ * (io X γ * c)).val.det = algebraMap K X.L γ.val.det := by
    rw [← mul_assoc, Units.val_mul, Units.val_mul, det_units_conj', RingHom.map_det]; rfl
  have h5 := hd.2 t H.H.un
  rw [← map_zpow₀, ← valuation_map_eq_iff_of_comap_eq _ H.hV, map_zpow₀, map_zpow₀] at h5
  rw [← ha, iterate_mul_tg_eq_nm_mul H, hP.2.2, h4, h5] at h3
  have h6 := zpow_right_injective₀ h0 hu.1.ne h3
  have h7 : ((V.deg * Nat.gcd X.n x.deg : ℕ) : ℤ) = x.deg := by rw [H.deg]
  have h8 : (X.n : ℤ) = (Nat.gcd X.n x.deg * a : ℕ) := by rw [← ha]
  have h9 : (a : ℤ) ≠ 0 := by have := H.n1; rintro e; obtain rfl : a = 0 := by exact_mod_cast e
                              omega
  have : r = j := by
    refine mul_right_cancel₀ (mul_ne_zero h9 (Int.natCast_ne_zero.2 hx)) ?_
    push_cast at h7 h8
    rw [← mul_assoc, ← h6, hj]
    linear_combination j * V.deg * h8 + j * a * h7
  rw [← this, hr]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
