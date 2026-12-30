import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TangentMaps

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B
variable {p : ℕ} [Fact p.Prime] {M G : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [Group G]
variable (p) in
def conjugationRepresentation {M : Type} [Ring M] [Algebra ℚ_[p] M] (ρ : G →* M) : G →* End ℚ_[p] M :=
  ⟨⟨fun x => LinearMap.mulLeft _ (ρ x) * LinearMap.mulRight _ (ρ x⁻¹), by ext; simp⟩, fun x y => by ext; simp [mul_assoc]⟩
theorem gm_ap {M : Type} [Ring M] [Algebra ℚ_[p] M] (ρ : G →* M) (x Y) : conjugationRepresentation p ρ x Y = ρ x * Y * ρ x⁻¹ := (mul_assoc _ _ _).symm
theorem gm_mu {M : Type} [Ring M] [Algebra ℚ_[p] M] (ρ : G →* M) (x A B) : conjugationRepresentation p ρ x (A * B) = conjugationRepresentation p ρ x A * conjugationRepresentation p ρ x B := by
  simp only [gm_ap, mul_assoc]; rw [← mul_assoc (ρ x⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
theorem tendsto_pow_prime_pow_of_unipotent [IsUltrametricDist M] {u : M} (h : IsNilpotent (u - 1)) : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, u = N + 1 := ⟨u - 1, by simp⟩
  obtain ⟨d, h⟩ := h
  rw [add_sub_cancel_right] at h
  obtain ⟨C, hC⟩ := (tendsto_const_nhds.congr' ((eventually_ge_atTop d).mono fun i l => by beta_reduce; rw [pow_eq_zero_of_le (l.trans i.le_succ) h, smul_zero, norm_zero]) :
    Tendsto (fun i : ℕ => ‖((i + 1 : ℕ) : ℚ_[p])⁻¹ • N ^ (i + 1)‖) atTop (𝓝 0)).bddAbove_range
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (g := fun k => ‖(p : ℚ_[p])‖ ^ k * C) (fun k => ?_) (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).mul_const C))
  obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  rw [← norm_pow, ← Nat.cast_pow, e, (Commute.one_right N).add_pow, Finset.sum_range_succ', pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  have : ((m.succ.choose (i + 1) : ℕ) : ℚ_[p]) = m.choose i * (m.succ * ((i + 1 : ℕ) : ℚ_[p])⁻¹) := by
    rw [← mul_assoc, mul_comm _ (m.succ : ℚ_[p]), ← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul, mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 i.succ_ne_zero)]
  rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[p], this, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  exact (IsUltrametricDist.norm_nsmul_le _ _).trans ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hC ⟨i, rfl⟩) (norm_nonneg _)))
variable [FiniteDimensional ℚ_[p] M]
theorem gm_op {T : End ℚ_[p] M} {l : M → M} (h : ∀ y, Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • ((T ^ p ^ k) y - y)) atTop (𝓝 (l y))) (n : IsNilpotent (T - 1)) {S : Submodule ℚ_[p] M} (s : ∀ y ∈ S, T y ∈ S) (y : M) :
    (l y ∈ S → T y - y ∈ S) ∧ (l (l y) ∈ S → l y - (T y - y) ∈ S) := by
  have c : ∀ y, l ((T - 1) y) = (T - 1) (l y) := fun y => tendsto_nhds_unique (h _) ((((T - 1).continuous_of_finiteDimensional.tendsto _).comp (h y)).congr fun k => by
    rw [Function.comp, map_smul, map_sub, ← End.mul_apply, ← End.mul_apply, (((Commute.refl T).sub_left (Commute.one_left T)).pow_right _).eq])
  have a : ∀ y, (T - 1) ((T - 1) y) ∈ S → l y - (T - 1) y ∈ S := fun y m => by
    have : ∀ k : ℕ, (T ^ k) y - y - (k : ℚ_[p]) • (T - 1) y ∈ S := fun k => by
      induction k with
      | zero => simp
      | succ k i =>
        convert add_mem (s _ i) (S.smul_mem (k : ℚ_[p]) m) using 1
        simp only [pow_succ', End.mul_apply, map_sub, map_smul, LinearMap.sub_apply, End.one_apply, Nat.cast_succ]
        module
    refine S.closed_of_finiteDimensional.mem_of_tendsto ((h y).sub_const _) (.of_forall fun k => ?_)
    have := S.smul_mem ((p : ℚ_[p]) ^ k)⁻¹ (this (p ^ k))
    rwa [smul_sub, Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero k padic_prime_ne_zero)] at this
  have b : ∀ (r : ℕ) y, l y ∈ S → ((T - 1) ^ (r + 1)) y ∈ S → (T - 1) y ∈ S := fun r => by
    induction r with
    | zero => exact fun y _ o => by rwa [zero_add, pow_one] at o
    | succ r i => exact fun y m o => by simpa only [sub_sub_cancel] using sub_mem m (a y (i _ (c y ▸ sub_mem (s _ m) m) (by rwa [pow_succ] at o)))
  obtain ⟨d, n⟩ := n
  replace b := fun y m => b d y m (by rw [pow_succ, n, zero_mul]; exact S.zero_mem)
  exact ⟨b y, fun m => a y (b _ (c y ▸ b _ m))⟩
variable {ρ : G →* M} {x : G} {X : M}
theorem gm_df (a : laL p (ρ x) X) (Y : M) : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • ((conjugationRepresentation p ρ x ^ p ^ k) Y - Y)) atTop (𝓝 (X * Y - Y * X)) := by
  have := FiniteDimensional.complete ℚ_[p] M
  have i : Tendsto (fun n : ℕ => ρ (x ^ p ^ n)⁻¹) atTop (𝓝 1) := by
    have := (NormedRing.inverse_continuousAt (1 : Mˣ)).tendsto.comp (tendsto_pow_prime_pow_one_of_isLog a)
    rw [Units.val_one, Ring.inverse_one] at this
    exact this.congr fun n => by rw [Function.comp, ← map_pow]; exact Ring.inverse_unit (ρ.toHomUnits _)
  rw [← mul_one (_ - _)]
  refine (((Tendsto.mul_const Y a).sub (Tendsto.const_mul Y a)).mul i).congr fun n => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, ← map_pow, ← map_pow, gm_ap,
    show ∀ u v : M, ((u - 1) * Y - Y * (u - 1)) * v = u * Y * v - Y * (u * v) from fun u v => by noncomm_ring, ← map_mul, mul_inv_cancel, map_one, mul_one]
theorem gm_in (a : laL p (ρ x) X) (n : IsNilpotent (ρ x - 1)) (n' : IsNilpotent (ρ x⁻¹ - 1)) {S : Submodule ℚ_[p] M} (s : ∀ y ∈ S, conjugationRepresentation p ρ x y ∈ S) (Y : M) :
    (X * Y - Y * X ∈ S → conjugationRepresentation p ρ x Y - Y ∈ S) ∧ (X * (X * Y - Y * X) - (X * Y - Y * X) * X ∈ S → X * Y - Y * X - (conjugationRepresentation p ρ x Y - Y) ∈ S) := gm_op (gm_df a) (by
  rw [show conjugationRepresentation p ρ x - 1 = LinearMap.mulLeft ℚ_[p] (ρ x - 1) * LinearMap.mulRight ℚ_[p] (ρ x⁻¹) + LinearMap.mulRight ℚ_[p] (ρ x⁻¹ - 1) by ext; simp [gm_ap, sub_mul, mul_sub, mul_assoc]]
  refine Commute.isNilpotent_add (by ext; simp [sub_mul, mul_sub, mul_assoc]) ((LinearMap.commute_mulLeft_right _ _).isNilpotent_mul_right ((LinearMap.isNilpotent_mulLeft_iff _ _).2 n))
    ((LinearMap.isNilpotent_mulRight_iff _ _).2 n')) s Y
variable [IsUltrametricDist M] [TopologicalSpace G] (c : Continuous ρ) (D : Subgroup G) [CompactSpace D]
include c
theorem commutator_mem_of_mem_tangentCone {S : Submodule ℚ_[p] M} (s : ∀ x, ∀ y ∈ S, conjugationRepresentation p ρ x y ∈ S) {A Y} (h : A ∈ tangentConeSubmodule p (ρ.comp D.subtype)) (m : Y ∈ S) : A * Y - Y * A ∈ S := by
  obtain ⟨t, x, t0, -, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) h
  rw [← S.smul_mem_iff t0, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
  exact S.closed_of_finiteDimensional.mem_of_tendsto (gm_df (ρ := ρ) (x := x) a Y) (.of_forall fun n => S.smul_mem _ (sub_mem (map_pow (conjugationRepresentation p ρ) _ _ ▸ s _ _ m) m))
theorem gm_st [n : D.Normal] (y : G) (B) (h : B ∈ tangentConeSubmodule p (ρ.comp D.subtype)) : conjugationRepresentation p ρ y B ∈ tangentConeSubmodule p (ρ.comp D.subtype) := by
  obtain ⟨s, x, s0, -, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) h
  rw [← Submodule.smul_mem_iff _ s0, gm_ap, ← smul_mul_assoc, ← mul_smul_comm]
  refine log_mem_tangentCone (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) (x := ⟨y * x * y⁻¹, n.conj_mem _ x.2 y⟩) (((Tendsto.const_mul (ρ y) a).mul_const (ρ y⁻¹)).congr fun k => ?_)
  show ρ y * _ • (ρ x ^ _ - 1) * _ = _ • (ρ (y * x * y⁻¹) ^ _ - 1)
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, ← map_pow, ← map_pow, conj_pow, map_mul, map_mul]
end ProPGrothendieck.SO.F
