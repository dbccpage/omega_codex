import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Topology Module
open ProPGrothendieck.HyperbolicCurves (lg lw)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [hp : Fact p.Prime]
theorem m2_p : (p : ℂ_[p]) ≠ 0 ∧ ‖(p : ℂ_[p])‖ < 1 := ⟨Nat.cast_ne_zero.2 hp.1.ne_zero, by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one⟩
theorem block_sub_one_eq_zero_of_log_block_eq_zero {B : Type} [NormedRing B] [NormedAlgebra ℂ_[p] B] [IsUltrametricDist B] (π : B) : ∃ ε > 0, ∀ A L : B, ‖A - 1‖ ≤ ε →
    Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (A ^ p ^ n - 1)) atTop (𝓝 L) → (1 - π) * L * π = 0 → (1 - π) * (A - 1) * π = 0 := by
  obtain ⟨c, c1, c2, c3⟩ : ∃ c, 1 ≤ c ∧ ‖π‖ ≤ c ∧ ‖1 - π‖ ≤ c := ⟨max 1 (max ‖π‖ ‖1 - π‖), by simp⟩
  have q0 := norm_pos_iff.2 (m2_p (p := p)).1
  have q1 := (m2_p (p := p)).2
  obtain ⟨ε, e0, e1⟩ : ∃ ε > 0, c * ε < ‖(p : ℂ_[p])‖ := exists_pos_mul_lt q0 c
  have e2 : ε ≤ 1 := by nlinarith
  have um := IsUltrametricDist.norm_add_le_max (S := B)
  have k : ∀ A : B, ‖A - 1‖ ≤ ε → ∀ m : ℕ, ‖A ^ m - 1‖ ≤ ε ∧ ‖(1 - π) * (A ^ m - 1) * π‖ ≤ ‖(1 - π) * (A - 1) * π‖ ∧
      ‖(1 - π) * (A ^ m - 1) * π - (m : ℂ_[p]) • ((1 - π) * (A - 1) * π)‖ ≤ c * ε * ‖(1 - π) * (A - 1) * π‖ := fun A h m => by
    induction m with
    | zero => simp; exact ⟨e0.le, by positivity⟩
    | succ m ih =>
      have e : A ^ (m + 1) - 1 = A ^ m - 1 + (A - 1) + (A ^ m - 1) * (A - 1) := by rw [pow_succ]; noncomm_ring
      have d : ‖(1 - π) * ((A ^ m - 1) * (A - 1)) * π‖ ≤ c * ε * ‖(1 - π) * (A - 1) * π‖ := by
        rw [show (1 - π) * ((A ^ m - 1) * (A - 1)) * π = (1 - π) * (A ^ m - 1) * π * ((A - 1) * π) + (1 - π) * (A ^ m - 1) * ((1 - π) * (A - 1) * π) by noncomm_ring]
        exact (um _ _).trans (max_le ((norm_mul_le_of_le ih.2.1 (norm_mul_le_of_le h c2)).trans_eq (by ring)) (norm_mul_le_of_le (norm_mul_le_of_le c3 ih.1) le_rfl))
      rw [e, mul_add, mul_add, add_mul, add_mul, Nat.cast_succ, add_smul, one_smul, add_right_comm _ (_ * π), add_sub_add_right_eq_sub, add_sub_right_comm]
      exact ⟨(um _ _).trans (max_le ((um _ _).trans (max_le ih.1 h)) ((norm_mul_le_of_le ih.1 (h.trans e2)).trans_eq (mul_one _))),
        (um _ _).trans (max_le ((um _ _).trans (max_le ih.2.1 (d.trans (mul_le_of_le_one_left (norm_nonneg _) (e1.trans q1).le)))) le_rfl), (um _ _).trans (max_le ih.2.2 d)⟩
  refine ⟨ε, e0, fun A L h t z => by_contra fun n => ?_⟩
  have s : ∀ m : ℕ, ‖(1 - π) * (A ^ p ^ m - 1) * π‖ = ‖(p : ℂ_[p])‖ ^ m * ‖(1 - π) * (A - 1) * π‖ := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := ((k _ (k A h (p ^ m)).1 p).2.2.trans_lt (mul_lt_mul_of_pos_right e1 (by rw [ih]; positivity))).trans_eq (norm_smul _ _).symm
      rw [pow_succ, pow_mul, ← sub_add_cancel (_ * π) ((p : ℂ_[p]) • ((1 - π) * (A ^ p ^ m - 1) * π)), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, norm_smul, ih]
      ring
  have u := ((t.const_mul (1 - π)).mul_const π).norm
  simp only [z, mul_smul_comm, smul_mul_assoc, norm_smul, s, norm_inv, norm_pow, inv_mul_cancel_left₀ (pow_pos q0 _).ne', norm_zero] at u
  exact n (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds u))
theorem m2_op {Q E : Type} [TopologicalSpace E] {X : Submodule ℂ_[p] (Q → ℂ_[p])} [FiniteDimensional ℂ_[p] X] (ρ Λ : E → End ℂ_[p] X) {o : E} (h1 : ρ o = 1) (c : ∀ φ, Continuous fun g => (ρ g φ).1)
    (t : ∀ g φ, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (((ρ g ^ p ^ n) φ).1 - φ.1)) atTop (𝓝 (Λ g φ).1)) (S : Submodule ℂ_[p] X) (hS : ∀ g, ∀ φ ∈ S, Λ g φ ∈ S) : ∀ᶠ g in 𝓝 o, ∀ φ ∈ S, ρ g φ ∈ S := by
  obtain ⟨B, _, _, _, ⟨T⟩⟩ : ∃ (B : Type) (_ : NormedRing B) (_ : NormedAlgebra ℂ_[p] B), IsUltrametricDist B ∧ Nonempty (End ℂ_[p] X ≃ₐ[ℂ_[p]] B) :=
    ⟨(Fin (finrank ℂ_[p] X) → ℂ_[p]) →L[ℂ_[p]] Fin (finrank ℂ_[p] X) → ℂ_[p], inferInstance, inferInstance, IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (a.le_of_opNorm_le (le_max_left _ _) v) (b.le_of_opNorm_le (le_max_right _ _) v)), ⟨((finBasis ℂ_[p] X).equivFun.conjAlgEquiv ℂ_[p]).trans (End.toContinuousLinearMap _)⟩⟩
  have : FiniteDimensional ℂ_[p] B := Module.Finite.equiv ((LinearMap.toMatrix (finBasis ℂ_[p] X) (finBasis ℂ_[p] X)).symm.trans T.toLinearEquiv)
  have e : ∀ π A, (1 - T π) * T A * T π = 0 ↔ (1 - π) * A * π = 0 := fun π A => by rw [← map_eq_zero_iff T T.injective, map_mul, map_mul, map_sub, map_one]
  let J := (LinearMap.pi fun φ : X => X.subtype ∘ₗ LinearMap.applyₗ φ) ∘ₗ T.symm.toLinearMap
  have j : ∀ A φ, J (T A) φ = (A φ).1 := fun A φ => by simp [J]
  have i := (J.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot'.2 (T.surjective.forall.2 fun A h => by
    rw [show A = 0 from LinearMap.ext fun φ => Subtype.ext ((j A φ).symm.trans (congrFun h φ)), map_zero]))).isInducing
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (LinearMap.id : S →ₗ[ℂ_[p]] S)
  have r1 : ∀ φ ∈ S, (r φ).1 = φ := fun φ h => congrArg Subtype.val (DFunLike.congr_fun hr ⟨φ, h⟩)
  obtain ⟨ε, e0, h⟩ := block_sub_one_eq_zero_of_log_block_eq_zero (p := p) (T (S.subtype ∘ₗ r))
  have cT : Continuous fun g => T (ρ g) := i.continuous_iff.2 (continuous_pi fun φ => (c φ).congr fun g => (j _ _).symm)
  filter_upwards [(cT.tendsto o).eventually (Metric.closedBall_mem_nhds _ e0)] with g hg φ m
  have := h _ (T (Λ g)) (by simpa [h1, dist_eq_norm] using hg) (i.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun φ => by
      simp only [Function.comp_apply, ← map_pow, ← map_one T, ← map_sub, ← map_smul, j]
      exact t g φ)) ((e _ _).2 (LinearMap.ext fun φ => by simp [r1 _ (hS g _ (r φ).2)]))
  rw [show T (ρ g) - 1 = T (ρ g - 1) by simp, e] at this
  have := DFunLike.congr_fun this φ
  simp only [End.mul_apply, LinearMap.comp_apply, Submodule.subtype_apply, r1 φ m, LinearMap.sub_apply, End.one_apply, LinearMap.zero_apply, sub_eq_iff_eq_add, zero_add] at this
  exact this ▸ add_mem (r _).2 m
section
variable {C V : Type} [Field C] [AddCommGroup V] [Module C V]
def m2g {I : Type} (Λ : I → End C V) (h : ∀ k k', Λ k * Λ k' - Λ k' * Λ k ∈ Submodule.span C (Set.range Λ)) : LieSubalgebra C (End C V) where
  __ := Submodule.span C (Set.range Λ)
  lie_mem' {a b} u v := by
    induction u, v using Submodule.span_induction₂ with
    | mem_mem a b u v => obtain ⟨k, rfl⟩ := u; obtain ⟨k', rfl⟩ := v; exact h k k'
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ u v => rw [add_lie]; exact Submodule.add_mem _ u v
    | add_right _ _ _ _ _ _ u v => rw [lie_add]; exact Submodule.add_mem _ u v
    | smul_left _ _ _ _ _ u => rw [smul_lie]; exact Submodule.smul_mem _ _ u
    | smul_right _ _ _ _ _ u => rw [lie_smul]; exact Submodule.smul_mem _ _ u
variable [CharZero C] [FiniteDimensional C V]
theorem m2_s2 (s2 : S2) {e f : End C V} (h1 : ⁅⁅e, f⁆, e⁆ = 2 • e) (h2 : ⁅⁅e, f⁆, f⁆ = -(2 • f)) (S : Submodule C V) (hf : ∀ v ∈ S, f v ∈ S) (he : ∀ v (j : ℕ), e v = 0 → ⁅e, f⁆ v = j • v → v ∈ S) : S = ⊤ := by
  let β := finBasis C V
  let T := LinearMap.toMatrixAlgEquiv β
  have m : ∀ (A : End C V) v, (T A).mulVec (β.equivFun v) = β.equivFun (A v) := fun A v => LinearMap.toMatrix_mulVec_repr β β A v
  obtain ⟨w, -, -, -, h⟩ := s2 C _ (T e) (T f) (T ⁅e, f⁆) (by simp [Ring.lie_def]) (by simpa [Ring.lie_def ⁅e, f⁆, map_ofNat] using congrArg T h1) (by simpa [Ring.lie_def ⁅e, f⁆, map_ofNat] using congrArg T h2)
  have := h (S.map β.equivFun.toLinearMap) (by rintro _ ⟨v, o, rfl⟩; exact ⟨_, hf v o, (m f v).symm⟩) (β.equivFun.surjective.forall.2 fun v j a b => ⟨v, he v j
    (β.equivFun.injective (by rw [← m, a, map_zero])) (β.equivFun.injective (by rw [← m, b, map_nsmul, Nat.cast_smul_eq_nsmul])), rfl⟩)
  simpa using this
theorem exists_highest_weight_vector_of_isSl2Triple (s2 : S2) {e f : End C V} (t : IsSl2Triple ⁅e, f⁆ e f) : ∃ (v : V) (j : ℕ), v ≠ 0 ∧ j ≠ 0 ∧ e v = 0 ∧ ⁅e, f⁆ v = j • v := by
  by_contra! n
  have := m2_s2 s2 t.3 t.4 (LinearMap.ker e ⊓ LinearMap.ker ⁅e, f⁆) (fun v o => by
    suffices f v = 0 by simp [this]
    by_contra z
    have a : e v = 0 := o.1
    have b : ⁅e, f⁆ v = 0 := o.2
    obtain ⟨j, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t) (m := f v) (μ := (-2 : C)) ⟨z, by simpa [Ring.lie_def ⁅e, f⁆, b, two_smul] using DFunLike.congr_fun t.4 v, by simpa [Ring.lie_def, a] using b⟩
    have : (-2 : ℤ) = j := by exact_mod_cast h
    omega) fun v j a b => ⟨a, by
      by_cases v0 : v = 0
      · simp [v0]
      · obtain rfl : j = 0 := by_contra fun j0 => n v j v0 j0 a b
        simpa using b⟩
  exact t.e_ne_zero (LinearMap.ker_eq_top.1 (top_le_iff.1 (this.ge.trans inf_le_left)))
end
end ProPGrothendieck.VirtuallySolubleAction
