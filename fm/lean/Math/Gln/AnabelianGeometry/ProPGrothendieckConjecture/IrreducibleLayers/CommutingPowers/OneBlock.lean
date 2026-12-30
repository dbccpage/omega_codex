import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module Polynomial IsUltrametricDist
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {ε : ℝ} {a b : C}
theorem norm_mul_sub_one_lt₂ (e : ε ≤ 1) (h : ‖a - 1‖ < ε) (k : ‖b - 1‖ < ε) : ‖a * b - 1‖ < ε := by
  rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by ring]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((norm_add_le_max _ _).trans_lt (max_lt ?_ h)) k)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (k.le.trans e)).trans_lt h
theorem norm_pow_sub_one_lt₂ (e : ε ≤ 1) (h : ‖a - 1‖ < ε) (n : ℕ) : ‖a ^ n - 1‖ < ε := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt h
  | succ n ih => exact pow_succ a n ▸ norm_mul_sub_one_lt₂ e ih h
theorem eq_of_pow_eq_of_norm_sub_one_lt {n : ℕ} (h : ‖a - 1‖ < ‖(n : C)‖) (k : ‖b - 1‖ < ‖(n : C)‖) (e : a ^ n = b ^ n) : a = b := by
  have := (Commute.all a b).geom_sum₂_mul n
  rw [e, sub_self] at this
  refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun o => ?_)
  have n0 : n ≠ 0 := by
    rintro rfl
    simpa using (norm_nonneg _).trans_lt h
  obtain ⟨i, -, l⟩ := exists_norm_finsetSum_le_of_nonempty (Finset.nonempty_range_iff.2 n0) fun i => a ^ i * b ^ (n - 1 - i) - 1
  rw [Finset.sum_sub_distrib, o] at l
  have u := norm_natCast_le_one C n
  simpa using l.trans_lt (norm_mul_sub_one_lt₂ u (norm_pow_sub_one_lt₂ u h _) (norm_pow_sub_one_lt₂ u k _))
theorem eq_of_pow_pow_eq_of_norm_sub_one_lt {n : ℕ} (m : ℕ) : ∀ {a b : C}, ‖a - 1‖ < ‖(n : C)‖ → ‖b - 1‖ < ‖(n : C)‖ → a ^ n ^ m = b ^ n ^ m → a = b := by
  induction m with
  | zero => exact fun _ _ e => by simpa using e
  | succ m ih => exact fun h k e => eq_of_pow_eq_of_norm_sub_one_lt h k (ih (norm_pow_sub_one_lt₂ (norm_natCast_le_one C n) h n) (norm_pow_sub_one_lt₂ (norm_natCast_le_one C n) k n) (by rwa [← pow_mul, ← pow_mul, ← pow_succ']))
theorem norm_charpoly_root_sub_one_lt {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I C) (h : ∀ i j, ‖(A - 1) i j‖ < ε) (r : A.charpoly.IsRoot a) : ‖a - 1‖ < ε := by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly A a).symm.trans r)
  obtain ⟨k, k0⟩ := Function.ne_iff.1 v0
  obtain ⟨i, -, m⟩ := Finset.exists_max_image Finset.univ (‖v ·‖) ⟨k, by simp⟩
  obtain ⟨j, -, l⟩ := exists_norm_finsetSum_le_of_nonempty ⟨k, Finset.mem_univ k⟩ fun j => (A - 1) i j * v j
  have p := (norm_pos_iff.2 k0).trans_le (m k (by simp))
  have : ∑ j, (A - 1) i j * v j = (a - 1) * v i := by
    have := congrFun e i
    rw [sub_mulVec, scalar_apply, Pi.sub_apply, mulVec_diagonal, Pi.zero_apply] at this
    change ((A - 1) *ᵥ v) i = _
    rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    linear_combination -this
  rw [this, norm_mul, norm_mul] at l
  exact lt_of_mul_lt_mul_right ((l.trans (mul_le_mul_of_nonneg_left (m j (by simp)) (norm_nonneg _))).trans_lt (mul_lt_mul_of_pos_right (h i j) p)) p.le
end
theorem exists_eq_scalar_of_pow_eq_scalar {C W : Type} [Field C] [CharZero C] [IsAlgClosed C] [AddCommGroup W] [Module C W] [FiniteDimensional C W] [Nontrivial W] {B : End C W} {n : ℕ} {s : C} (n0 : n ≠ 0) (s0 : s ≠ 0)
    (e : B ^ n = algebraMap C _ s) (h : ∀ a b, B.HasEigenvalue a → B.HasEigenvalue b → a ^ n = b ^ n → a = b) : ∃ c, B = algebraMap C _ c := by
  have k a (m : B.HasEigenvalue a) : a ^ n = s := by
    obtain ⟨v, m⟩ := m.exists_hasEigenvector
    exact smul_left_injective C m.2 ((m.pow_apply n).symm.trans (by rw [e]; rfl))
  obtain ⟨c, m⟩ := B.exists_eigenvalue
  have := (End.isSemisimple_of_squarefree_aeval_eq_zero (f := B) (separable_X_pow_sub_C s (Nat.cast_ne_zero.2 n0) s0).squarefree (by simp [e])).iSup_eigenspace_eq_top
  refine ⟨c, LinearMap.ext fun v => End.mem_eigenspace_iff.1 ((this.ge.trans (iSup_le fun a => ?_)) (Submodule.mem_top (x := v)))⟩
  by_cases z : B.eigenspace a = ⊥
  · exact z ▸ bot_le
  · rw [h a c z m ((k a z).trans (k c m).symm)]
variable {p : ℕ} [Fact p.Prime]
theorem commute_pow_of_pow_eq_scalar (jb : ProjectivePGroupCommutingPowers) (r : ℕ) : ∃ m ≠ 0, ∀ (W N : Type) [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W] [Nontrivial W] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (ρ : N →* End ℂ_[p] W), finrank ℂ_[p] W = r → (∀ (φ : W →ₗ[ℂ_[p]] ℂ_[p]) v, Continuous fun u => φ (ρ u v)) → (∀ u a, (ρ u).HasEigenvalue a → ‖a - 1‖ < 1) →
    (∀ u, ∃ n ≠ 0, ∃ s, ρ u ^ n = algebraMap ℂ_[p] _ s) → ∀ u v, Commute (ρ u ^ m) (ρ v ^ m) := by
  obtain ⟨m, m0, jb⟩ := jb p r
  refine ⟨m, m0, fun W N _ _ _ _ _ _ _ _ ρ hr c g t u v => ?_⟩
  classical
  have s0 {u s} (e : ρ u = algebraMap ℂ_[p] _ s) : s ≠ 0 := by
    rintro rfl
    exact ((Group.isUnit u).map ρ).ne_zero (e.trans (map_zero _))
  let Z : Subgroup N :=
    { carrier := {u | ∃ s, ρ u = algebraMap ℂ_[p] _ s}
      mul_mem' := fun ⟨s, e⟩ ⟨s', e'⟩ => ⟨s * s', by rw [map_mul, map_mul, e, e']⟩
      one_mem' := ⟨1, by simp⟩
      inv_mem' := fun {u} ⟨s, e⟩ => ⟨s⁻¹, by rw [← one_mul (ρ _), ← map_one (algebraMap ℂ_[p] _), ← inv_mul_cancel₀ (s0 e), map_mul, ← e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩ }
  have : Z.Normal := ⟨fun u ⟨s, e⟩ w => ⟨s, by rw [map_mul, map_mul, e, ← Algebra.commutes, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩⟩
  have pg u : ∃ k : ℕ, u ^ p ^ k ∈ Z := by
    obtain ⟨n, n0, s, e⟩ := t u
    obtain ⟨k, n, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p (Fact.out : p.Prime).ne_one
    have : ‖(n : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
      exact (PadicComplex.norm_extends' p _).trans (Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 d))
    exact ⟨k, exists_eq_scalar_of_pow_eq_scalar (right_ne_zero_of_mul n0) (s0 ((map_pow ..).trans e)) (by rwa [map_pow, ← pow_mul]) fun a b x y => eq_of_pow_eq_of_norm_sub_one_lt (this ▸ g _ a x) (this ▸ g _ b y)⟩
  let β := finBasisOfFinrankEq ℂ_[p] W hr
  have p0 := (Fact.out : p.Prime).ne_zero
  have o : IsOpen (Z : Set N) := by
    refine Z.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (x := ⋂ i, ⋂ j, {u | ‖(LinearMap.toMatrix β β (ρ u) - 1) i j‖ < ‖(p : ℂ_[p])‖}) (IsOpen.mem_nhds ?_ (by simp [p0])) fun u m => ?_)
    · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt (Continuous.norm ?_) continuous_const
      simp only [Matrix.sub_apply, LinearMap.toMatrix_apply]
      exact (c (β.coord i) (β j)).sub continuous_const
    · simp only [Set.mem_iInter] at m
      have l a (x : (ρ u).HasEigenvalue a) := norm_charpoly_root_sub_one_lt _ m (a := a) (by rw [LinearMap.charpoly_toMatrix]; exact (End.hasEigenvalue_iff_isRoot_charpoly _ _).1 x)
      obtain ⟨k, s, e⟩ := pg u
      exact exists_eq_scalar_of_pow_eq_scalar (pow_ne_zero k p0) (s0 e) (by rwa [← map_pow]) fun a b x y => eq_of_pow_pow_eq_of_norm_sub_one_lt k (l a x) (l b y)
  have := Z.quotient_finite_of_isOpen o
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 (show IsPGroup p (N ⧸ Z) from QuotientGroup.mk_surjective.forall.2 fun u => (pg u).imp fun k m => (QuotientGroup.eq_one_iff _).2 m)
  have := jb ℂ_[p] N ((LinearMap.toMatrixAlgEquiv β).toMonoidHom.comp ρ) Z e inferInstance he (fun z ⟨s, e⟩ => ⟨s, (congrArg _ e).trans ((LinearMap.toMatrixAlgEquiv β).commutes s)⟩) u v
  exact (LinearMap.toMatrixAlgEquiv β).injective (by simpa using this.eq)
end ProPGrothendieck.IR
