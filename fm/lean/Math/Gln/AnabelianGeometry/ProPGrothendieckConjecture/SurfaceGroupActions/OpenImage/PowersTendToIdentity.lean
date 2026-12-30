import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasisExpansion

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C Matrix
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_one_add_prime_sq_smul_pow_eq (B : Matrix ι ι ℤ_[p]) (n : ℕ) : ∃ C : Matrix ι ι ℤ_[p], (1 + (p : ℤ_[p]) ^ 2 • B) ^ n = 1 + (p : ℤ_[p]) ^ 2 • C := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n h =>
    obtain ⟨C, h⟩ := h
    refine ⟨C + B + (p : ℤ_[p]) ^ 2 • (C * B), ?_⟩
    rw [pow_succ, h]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
    abel
theorem torsion_one_add_sq_smul_eq_one_of_pow_eq_one (k : ℕ) : ∀ B : Matrix ι ι ℤ_[p], (1 + (p : ℤ_[p]) ^ 2 • B) ^ p ^ k = 1 → 1 + (p : ℤ_[p]) ^ 2 • B = 1 := by
  induction k with
  | zero => intro B h; simpa using h
  | succ k ih =>
    intro B h
    obtain ⟨C, c⟩ := exists_one_add_prime_sq_smul_pow_eq B p
    rw [pow_succ' p, pow_mul, c] at h
    rw [ih C h] at c
    choose D d using exists_one_add_prime_sq_smul_pow_eq B
    have s := mul_geom_sum (1 + (p : ℤ_[p]) ^ 2 • B) p
    have e : ∑ i ∈ Finset.range p, (1 + (p : ℤ_[p]) ^ 2 • B) ^ i = (p : ℤ_[p]) • (1 + (p : ℤ_[p]) • ∑ i ∈ Finset.range p, D i) := by
      simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, smul_smul, ← Finset.smul_sum, ← sq, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    set M := 1 + (p : ℤ_[p]) • ∑ i ∈ Finset.range p, D i with hM
    have n : M.det ≠ 0 := fun z => by
      have := congrArg PadicInt.toZMod z
      rw [RingHom.map_det, map_zero, hM, map_add, map_one, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, add_zero, det_one] at this
      exact one_ne_zero this
    rw [c, e, sub_self] at s
    have t := congrArg (· * M.adjugate) s
    simp only [zero_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_adjugate, mul_one, smul_smul] at t
    exact sub_eq_zero.1 ((smul_eq_zero.1 t).resolve_left (mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero) n))
theorem eventually_eq_one_of_pow_prime_pow_eq_one : ∀ᶠ A : Matrix ι ι ℚ_[p] in 𝓝 1, ∀ k, A ^ p ^ k = 1 → A = 1 := by
  have hp : (p : ℚ_[p]) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have : ∀ᶠ A : Matrix ι ι ℚ_[p] in 𝓝 1, ∀ i j, ‖(A - 1) i j / (p : ℚ_[p]) ^ 2‖ < 1 := eventually_all.2 fun i => eventually_all.2 fun j =>
    (Continuous.tendsto' (f := fun A : Matrix ι ι ℚ_[p] => ‖(A - 1) i j / (p : ℚ_[p]) ^ 2‖) (by fun_prop) 1 0 (by simp)).eventually_lt_const one_pos
  refine this.mono fun A h k e => ?_
  let B : Matrix ι ι ℤ_[p] := of fun i j => ⟨_, (h i j).le⟩
  let f := (PadicInt.Coe.ringHom (p := p)).mapMatrix (m := ι)
  have i : Function.Injective f := Matrix.map_injective Subtype.val_injective
  have a : f (1 + (p : ℤ_[p]) ^ 2 • B) = A := by
    rw [map_add, map_one, ← eq_sub_iff_add_eq']
    ext i j
    change (((p : ℤ_[p]) ^ 2 * B i j : ℤ_[p]) : ℚ_[p]) = _
    push_cast
    exact mul_div_cancel₀ _ hp
  rw [← a, torsion_one_add_sq_smul_eq_one_of_pow_eq_one k B (i (by rw [map_pow, a, e, map_one])), map_one]
end
variable {X : Fr p}
theorem fixes_homs_of_pow_fixes_homs {O : Subgroup X.Q} (h : IsOpenActionStableSubgroup O) : ∀ᶠ d in 𝓝 (1 : X.E), ∀ k, (∀ f : X.F, IsZeroExtendedHom O f → ∀ q, f (X.κ (d ^ p ^ k) q) = f q) → ∀ f : X.F, IsZeroExtendedHom O f → ∀ q, f (X.κ d q) = f q := by
  have hA := layerCohomology_of_basisDualToPoints basisDualToPoints_holds
  obtain ⟨-, n, ρ, φ, tf, hm⟩ := (hA.1 p X O).2 h
  obtain ⟨-, -, -, -, -, -, b, -⟩ := hA.2 p X _ ρ φ O tf hm
  filter_upwards [(tf.1.tendsto' 1 1 (map_one _)).eventually eventually_eq_one_of_pow_prime_pow_eq_one] with d u k v f w q
  have r : ρ d = 1 := u k (by
    rw [← map_pow]
    ext j i
    have s (q) : φ i (X.κ (d ^ p ^ k) q) = φ i q := by
      have := v _ ((b _).1 ⟨Pi.single i 1, rfl⟩) q
      simp only [cb, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Algebra.algebraMap_eq_smul_one] at this
      exact (algebraMap ℚ_[p] ℂ_[p]).injective this
    refine Fintype.linearIndependent_iffₛ.1 hm.2.1 (ρ (d ^ p ^ k) · i) ((1 : Matrix _ _ ℚ_[p]) · i) (funext fun q => ?_) j
    have := (tf.2 i).2 (d ^ p ^ k) q
    rw [← s, map_inv, MulAut.apply_inv_self] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← this]
    simp [one_apply])
  obtain ⟨c, rfl⟩ := (b f).2 w
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (tf.2 i).2 d (X.κ d q)
  rw [map_inv, MulAut.inv_apply_self, r] at this
  simp [this, one_apply]
theorem tendsto_action_prime_pow_nhds (e : X.E) (q : X.Q) : Tendsto (fun k : ℕ => X.κ (e ^ p ^ k) q) atTop (𝓝 q) := by
  classical
  have : Tendsto (fun k : ℕ => X.κ (e ^ p ^ k) q * q⁻¹) atTop (𝓝 1) := fun V hV => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior V) isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
    let f : X.F := fun y => (N : Set X.Q).indicator 1 (y * q⁻¹)
    have pl : SurfaceGroupOuterActions.IsKilledByAugmentationPower N.toSubgroup 1 f := ⟨((N.toOpenSubgroup.isClopen).continuous_indicator continuous_const).comp (by fun_prop), fun l u v => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
      funext y
      have : x * y * q⁻¹ ∈ (N : Set X.Q) ↔ y * q⁻¹ ∈ (N : Set X.Q) := by rw [mul_assoc]; exact mul_mem_cancel_left (v x (by simp))
      simp only [IteratedDifference₂, f, Set.indicator_apply, this, Pi.one_apply, sub_self, Pi.zero_apply]⟩
    obtain ⟨M, δ, h, an⟩ := A.hasGeometricDifferenceBound_of_polynomial N.isOpen pl
    obtain ⟨_, -, _, b⟩ := A.logarithm_bound_and_tendstoUniformly (X := X) A.padicCharacterCoordinates_holds δ h
    have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).2).mul ((b e M f an).2.tendsto_at q)
    simp only [zero_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).1)] at t
    rw [mem_map]
    filter_upwards [t.eventually_ne (show (0 : ℂ_[p]) ≠ -1 by simp)] with k u
    refine interior_subset (s := V) (hN (a := X.κ (e ^ p ^ k) q * q⁻¹) ?_)
    by_contra n
    exact u (by simp only [f, Set.indicator_of_notMem n, mul_inv_cancel, Set.indicator_of_mem (show (1 : X.Q) ∈ (N : Set X.Q) from one_mem N)]; simp)
  simpa using this.mul_const q
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
