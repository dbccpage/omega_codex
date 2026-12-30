import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.PairingOfForms

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {χ : Z.E →* ℤ_[p]ˣ} (cχ : Continuous χ) (hm : ∀ e, HasMultiplier₂ (Z.κ e) (χ e))
include cχ hm
theorem tendsto_log_character {s : Z.E} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s)) : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (zC p (χ s) ^ p ^ i - 1)) atTop (𝓝 (lm p (zC p (χ s)))) ∧ (IsOfFinOrder (χ s) → lm p (zC p (χ s)) = 0) := by
  let χ' : Z.E →* ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp ((Units.coeHom _).comp χ)
  obtain ⟨A, -, -, t⟩ := k_lm (ρ := (scalar (Fin 1)).toMonoidHom.comp χ') ((continuous_pi fun _ => continuous_subtype_val.comp (show Continuous fun e => (χ e : ℤ_[p]) from Units.continuous_val.comp cχ)).matrix_diagonal) (fun e m => by
    have := multiplier_unique_of_form_scaling (hm e) (v := 1) (by rw [show Z.κ e = 1 from m]; simp)
    exact (congrArg (fun z : ℤ_[p] => scalar (Fin 1) (algebraMap ℤ_[p] ℚ_[p] z)) this).trans (by simp)) sm
  have e : bc (((scalar (Fin 1)).toMonoidHom.comp χ') s) = scalar (Fin 1) (zC p (χ s)) := diagonal_map (map_zero _)
  rw [e] at t
  have t' : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (zC p (χ s) ^ p ^ i - 1)) atTop (𝓝 (bc A 0 0)) := (((continuous_id.matrix_elem 0 0).tendsto _).comp t).congr fun i => by simp [diagonal_pow]
  rw [show lm p (zC p (χ s)) = _ from t'.limUnder_eq]
  refine ⟨t', fun o => ?_⟩
  obtain ⟨k, k0, o⟩ := o.exists_pow_eq_one
  refine tendsto_nhds_unique t' (tendsto_const_nhds.congr' ((eventually_pow_prime_pow_sub_one_pow_eq_zero (tendsto_matrix_pow_prime_pow_one t) k0.ne' (m := 1) (by rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, o]; simp)).mono fun i u => ?_))
  have := congrFun (congrFun u 0) 0
  simp [diagonal_pow] at this
  simp [this]
theorem lg_iterate_comp_sub_eq_zero_and_invariant {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) {S : Set (MulAut Y.Q)} {s : Z.E} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s)) (sm' : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s⁻¹)) (mo : OnlyWeightsMoveOn S (Z.κ s) (lm p (zC p (χ s))) {1} O) (R : Set Z.E)
    (hR : ∀ e ∈ R, Z.κ e ∈ S ∧ χ e = 1 ∧ HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) ∧ ∃ N, IsUnipotentLogarithm O (Z.κ e) N) : ∃ N, ∀ e ∈ R, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → (lg (Z.κ s))^[N] (l ∘ Z.κ e - l) = 0 ∧
      (lm p (zC p (χ s)) ≠ 0 → ∀ e' ∈ R, (l ∘ Z.κ e - l) ∘ Z.κ e' = l ∘ Z.κ e - l) := by
  obtain ⟨n, ρ, φ, r, li, w, d⟩ := k_ho (Z := Z) o
  obtain ⟨ω, hω⟩ := exists_pairing_of_forms o
  have w' := fun x => (w _).2 ⟨x, rfl⟩
  obtain ⟨J, hJ⟩ := (toLinearMap₂' ℂ_[p]).surjective (ω.compl₁₂ (lgF φ) (lgF φ))
  replace hJ : ∀ x y, x ⬝ᵥ J *ᵥ y = ω (lgF φ x) (lgF φ y) := fun x y => (toLinearMap₂'_apply' ..).symm.trans (LinearMap.congr_fun₂ hJ x y)
  have tr : ∀ (X : Matrix (Fin n) (Fin n) ℂ_[p]) x y, x ⬝ᵥ (Xᵀ * J) *ᵥ y = ω (lgF φ (X *ᵥ x)) (lgF φ y) := fun X x y => by rw [← hJ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have eq : ∀ e, (bc (ρ e⁻¹))ᵀ * J * bc (ρ e⁻¹) = zC p (χ e) • J := fun e => (toLinearMap₂' ℂ_[p] (S₁ := ℂ_[p]) (S₂ := ℂ_[p])).injective (LinearMap.ext₂ fun x y => by
    rw [toLinearMap₂'_apply', toLinearMap₂'_apply', ← mulVec_mulVec, tr, (d e _).1, (d e _).1, (hω _ (w' x)).2 _ _ _ (hm e) (w' y), smul_mulVec, dotProduct_smul, hJ, smul_eq_mul])
  obtain ⟨L, -, a, t⟩ := k_lm r.1 r.2.1 sm'
  have dl : ∀ x, lgF φ (bc L *ᵥ x) = lg (Z.κ s) (lgF φ x) := fun x => a ▸ (d s x).2 sm'
  have fx : ∀ e ∈ R, ∀ β ≠ lm p (zC p (χ s)), ∀ (m : ℕ) y, (bc L - β • 1) ^ m *ᵥ y = 0 → bc (ρ e⁻¹) *ᵥ y = y := fun e u β b m y z => by
    obtain ⟨u1, -, u3, _, j, u4, -⟩ := hR e u
    obtain ⟨L', -, a', t'⟩ := k_lm r.1 r.2.1 u3
    have := sub_one_mulVec_eq_zero_of_log_mulVec_eq_zero t' j y (by rw [pow_succ', ← pow_one (bc _), (pb_pow_sub_one_pow_eq_zero_iff li (fun x => (d e x).1) 1 j).1 fun x => (pow_one (Z.κ e)).symm ▸ u4 _ (w' x), mul_zero, zero_mulVec])
      (eq_zero_of_scalarCombination_eq_zero φ li ((a' ▸ (d e y).2 u3).trans (by_contra fun c => by
        obtain ⟨_, rfl, c⟩ := mo _ u1 β _ (w' y) ⟨m, (apply_pow_mulVec_eq_iterate (A := bc L - β • 1) (fun x => by rw [sub_mulVec, smul_mulVec, one_mulVec, map_sub, map_smul, dl]) m y).symm.trans (by rw [z, map_zero])⟩ c
        exact b (by simpa using c))))
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨n, fun e u l v => ?_⟩
  obtain ⟨x, rfl⟩ := (w l).1 v
  have z := pow_card_mul_sub_one_eq_zero t (tendsto_log_character cχ hm sm).1 (eq s) (by simpa [(hR e u).2.1] using eq e) (fun X c => toLin'.injective (LinearMap.ext fun x => (eq_zero_of_scalarCombination_eq_zero φ li ((hω _ (w' _)).1 fun m v => by
    obtain ⟨y, rfl⟩ := (w m).1 v
    rw [toLin'_apply, ← tr, c, zero_mulVec, dotProduct_zero])).trans (by simp))) (fx e u)
  rw [Fintype.card_fin] at z
  rw [show lgF φ x ∘ Z.κ e - lgF φ x = lgF φ ((bc (ρ e⁻¹) - 1) *ᵥ x) by rw [sub_mulVec, one_mulVec, map_sub, (d e x).1]]
  exact ⟨by rw [← apply_pow_mulVec_eq_iterate dl, mulVec_mulVec, z, zero_mulVec, map_zero], fun c e' u' => by rw [← (d e' _).1, fx e' u' 0 c.symm n _ (by rw [zero_smul, sub_zero, mulVec_mulVec, z, zero_mulVec])]⟩
end ProPGrothendieck.SO.S
