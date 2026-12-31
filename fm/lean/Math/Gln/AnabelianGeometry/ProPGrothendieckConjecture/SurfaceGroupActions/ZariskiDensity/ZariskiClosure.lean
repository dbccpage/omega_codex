import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.AdditiveCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceZariskiDensity
open ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.A (tv)
open scoped Matrix Topology Classical
section
variable {R : Type} [CommRing R] {g : ℕ}
theorem mem_symplecticGroup_iff_symplecticAdjoint_mul {A : Matrix (Ix g) (Ix g) R} : A ∈ Matrix.symplecticGroup (Fin g) R ↔ symplecticAdjoint₂ A * A = 1 := by
  refine ⟨fun h => by simpa [symplecticAdjoint₂] using SymplecticGroup.inv_left_mul_aux h, fun h => SymplecticGroup.mem_iff'.2 ?_⟩
  have := congrArg (Matrix.J (Fin g) R * ·) h
  simpa [symplecticAdjoint₂, ← Matrix.mul_assoc, Matrix.J_squared] using this
theorem mem_sp_iff_symplecticAdjoint_add_eq_zero_for_lie {A : Matrix (Ix g) (Ix g) R} : A ∈ LieAlgebra.Symplectic.sp (Fin g) R ↔ symplecticAdjoint₂ A + A = 0 := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Aᵀ * Matrix.J (Fin g) R = Matrix.J (Fin g) R * -A ↔ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [symplecticAdjoint₂, Matrix.mul_assoc, h]; simp [← Matrix.mul_assoc, Matrix.J_squared]
  · have := congrArg (Matrix.J (Fin g) R * ·) (eq_neg_of_add_eq_zero_left h)
    simpa [symplecticAdjoint₂, ← Matrix.mul_assoc, Matrix.J_squared] using this
theorem symplecticForm_antisymm₂ (u v : Ix g → R) : sy u v = -sy v u := by simp [sy, mul_comm]
theorem symplecticForm_add_left (u v w : Ix g → R) : sy (u + v) w = sy u w + sy v w := by simp [sy_eq_neg_dotProduct_J_mulVec, add_comm]
theorem sy_sub_left (u v w : Ix g → R) : sy (u - v) w = sy u w - sy v w := by simp [sy_eq_neg_dotProduct_J_mulVec]; ring
theorem exists_one_add_smul_pow_eq_add_sq_smul {M : Type} [Ring M] [Algebra R M] (q : R) (X : M) (n : ℕ) : ∃ W : M, (1 + q • X) ^ n = 1 + (n * q) • X + q ^ 2 • W := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨W, h⟩ := ih
    refine ⟨W + (n : R) • (X * X) + q • (W * X), ?_⟩
    rw [pow_succ, h]
    simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    push_cast
    module
end
section
variable {F : Type} [Field F] [CharZero F] {g : ℕ}
omit [CharZero F] in
theorem one_add_smul_tv_mulVec (c : F) (u x : Ix g → F) : (1 + c • tv u) *ᵥ x = x + (c * sy u x) • u := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, tv, Matrix.vecMulVec_mulVec, symplecticForm_antisymm₂, sy_eq_neg_dotProduct_J_mulVec, dotProduct_comm]
  simp [smul_smul]
theorem transvection_neg_mul_transvection (c : F) (u : Ix g → F) : (1 + (-c) • tv u) * (1 + c • tv u) = 1 := by
  simp [add_mul, mul_add, ((sp_holds₃ F g fun _ => True).1 u).2.1]
theorem mem_of_symplectic_of_closed_under_transvections (Z : Set (Matrix (Ix g) (Ix g) F)) (h1 : 1 ∈ Z) (h2 : ∀ (c : F) u, ∀ B ∈ Z, (1 + c • tv u) * B ∈ Z) (W : Submodule F (Ix g → F)) :
    ∀ A ∈ Matrix.symplecticGroup (Fin g) F, (∀ w ∈ W, A *ᵥ w = w) → A ∈ Z := by
  induction W using WellFoundedGT.induction with
  | ind W ih =>
  have bk : ∀ (c : F) u A, (1 + c • tv u) * A ∈ Z → A ∈ Z := fun c u A h => by simpa only [← Matrix.mul_assoc, transvection_neg_mul_transvection, Matrix.one_mul] using h2 (-c) u _ h
  have fx : ∀ A ∈ Matrix.symplecticGroup (Fin g) F, (∀ w ∈ W, A *ᵥ w = w) → ∀ (c : F) v, (1 + c • tv (A *ᵥ v - v)) * A ∈ Matrix.symplecticGroup (Fin g) F ∧
      ∀ w ∈ W, ((1 + c • tv (A *ᵥ v - v)) * A) *ᵥ w = w := fun A a b c v => ⟨mul_mem (((sp_holds₃ F g fun _ => True).1 _).2.2 c) a, fun w m => by
    rw [← Matrix.mulVec_mulVec, one_add_smul_tv_mulVec, sy_sub_left, preserves_symplecticForm_iff_adjoint_mul_eq_one.2 (mem_symplecticGroup_iff_symplecticAdjoint_mul.1 a), b w m]; simp⟩
  have st : ∀ A ∈ Matrix.symplecticGroup (Fin g) F, (∀ w ∈ W, A *ᵥ w = w) → ∀ v, sy (A *ᵥ v) v ≠ 0 → A ∈ Z := fun A a b v n => by
    obtain ⟨c, d⟩ := fx A a b (-(sy (A *ᵥ v) v)⁻¹) v
    refine bk _ _ _ (ih (W ⊔ Submodule.span F {v}) (left_lt_sup.2 fun l => n (by rw [b v (l (Submodule.mem_span_singleton_self v)), symplecticForm_self])) _ c fun w m => ?_)
    obtain ⟨w, m₁, _, m', rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m'
    rw [Matrix.mulVec_add, d w m₁, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, one_add_smul_tv_mulVec, sy_sub_left, symplecticForm_self, symplecticForm_antisymm₂ v, zero_sub, neg_neg, neg_mul, inv_mul_cancel₀ n]
    simp
  intro A a b
  by_cases e : ∀ v, sy (A *ᵥ v) v = 0
  · by_contra n
    obtain ⟨x, y, hy⟩ : ∃ x y, sy (A *ᵥ x - x) y ≠ 0 := by
      by_contra! c
      exact n (matrix_ext_of_symplecticForm_mulVec (A := A) (B := 1) (fun v w => by rw [Matrix.one_mulVec, symplecticForm_antisymm₂, symplecticForm_antisymm₂ v, ← sub_eq_zero.1 ((sy_sub_left _ _ _).symm.trans (c w v))]) ▸ h1)
    obtain ⟨c, d⟩ := fx A a b 1 x
    have k : ∀ v, sy (A *ᵥ x - x) (A *ᵥ v) = 0 ∨ sy (A *ᵥ x - x) v = 0 := fun v => by_contra fun z => n (bk _ _ _ (st _ c d v (by
      rw [← Matrix.mulVec_mulVec, one_add_smul_tv_mulVec, symplecticForm_add_left, e, symplecticForm_smul_left, zero_add, one_mul]; exact mt mul_eq_zero.1 z)))
    have i : A *ᵥ (symplecticAdjoint₂ A *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (mem_symplecticGroup_iff_symplecticAdjoint_mul.1 a), Matrix.one_mulVec]
    have k1 := (k y).resolve_right hy
    have k2 := (k (symplecticAdjoint₂ A *ᵥ y)).resolve_left (by rwa [i])
    have := k (y + symplecticAdjoint₂ A *ᵥ y)
    rw [Matrix.mulVec_add, symplecticForm_add_right, symplecticForm_add_right, i, k1, k2] at this
    simp [hy] at this
  · obtain ⟨v, n⟩ := not_forall.1 e
    exact st A a b v n
end
variable {p g : ℕ} [Fact p.Prime]
abbrev up : Matrix (Ix g) (Ix g) ℤ_[p] →+* Matrix (Ix g) (Ix g) ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
def MatrixZariskiClosure (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])) : Set (Matrix (Ix g) (Ix g) ℚ_[p]) :=
  {A | ∀ f : MvPolynomial (Ix g × Ix g) ℚ_[p], (∀ B ∈ G, f.eval (fun x => up B x.1 x.2) = 0) → f.eval (fun x => A x.1 x.2) = 0}
def ContainsSymplecticCongruenceSubgroup (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])) : Prop := ∃ n : ℕ, ∀ A : Matrix (Ix g) (Ix g) ℤ_[p], (∀ v w, sy (A *ᵥ v) (A *ᵥ w) = sy v w) → (∀ i j, (p : ℤ_[p]) ^ n ∣ (A - 1) i j) → A ∈ G
theorem algHom_aeval_eq_eval {S : Type} [CommRing S] [Algebra ℚ_[p] S] (φ : S →ₐ[ℚ_[p]] ℚ_[p]) (M : Ix g × Ix g → S) (f : MvPolynomial (Ix g × Ix g) ℚ_[p]) :
    φ (MvPolynomial.aeval M f) = f.eval fun x => φ (M x) := MvPolynomial.comp_aeval_apply M φ f
theorem symplecticGroup_mem_Zc_of_Cg (G : Submonoid (Matrix (Ix g) (Ix g) ℤ_[p])) (h : ContainsSymplecticCongruenceSubgroup (G : Set (Matrix (Ix g) (Ix g) ℤ_[p]))) : ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], A ∈ MatrixZariskiClosure (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])) := by
  obtain ⟨n, hn⟩ := h
  refine fun A a => mem_of_symplectic_of_closed_under_transvections _ (fun f hf => by simpa only [map_one] using hf 1 G.one_mem) (fun c u B hB f hf => ?_) ⊥ A a (by simp)
  have l : ∀ C ∈ G, f.eval (fun x => (up C * B) x.1 x.2) = 0 := fun C hC => by
    have e : ∀ D : Matrix (Ix g) (Ix g) ℚ_[p], (MvPolynomial.aeval (fun x : Ix g × Ix g => ∑ k, MvPolynomial.C (up C x.1 k) * MvPolynomial.X (k, x.2)) f).eval (fun x : Ix g × Ix g => D x.1 x.2) =
        f.eval fun x => (up C * D) x.1 x.2 := fun D => (algHom_aeval_eq_eval (MvPolynomial.aeval fun x : Ix g × Ix g => D x.1 x.2) _ f).trans (by simp [Matrix.mul_apply, -Fintype.sum_sum_type])
    rw [← e]
    exact hB _ fun D hD => by rw [e, ← map_mul]; exact hf _ (G.mul_mem hC hD)
  let q := MvPolynomial.aeval (fun x : Ix g × Ix g => Polynomial.C (B x.1 x.2) + Polynomial.X * Polynomial.C ((tv u * B) x.1 x.2)) f
  have e : ∀ t, q.eval t = f.eval fun x => ((1 + t • tv u) * B) x.1 x.2 := fun t =>
    (congrFun (Polynomial.coe_aeval_eq_eval t) q).symm.trans ((algHom_aeval_eq_eval (Polynomial.aeval t) _ f).trans (by simp [add_mul, mul_comm t]))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun x : Ix g × Ix g => tv u x.1 x.2
  choose N hN using hd
  have d0 : ((p ^ n * d.1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (nonZeroDivisors.ne_zero d.2))
  have : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((p ^ n * d.1 : ℤ_[p]) : ℚ_[p]) * m)
    (fun a b h => Nat.cast_injective (mul_left_cancel₀ d0 h)) fun m => by
    have k : up (1 + ((p : ℤ_[p]) ^ n * m) • Matrix.of fun i j => N (i, j)) = 1 + (((p ^ n * d.1 : ℤ_[p]) : ℚ_[p]) * m) • tv u := by
      rw [map_add, map_one]
      congr 1
      ext i j
      have : PadicInt.Coe.ringHom (N (i, j)) = d.1 * tv u i j := hN (i, j)
      simp [this]; ring
    refine (e _).trans (k ▸ l _ (hn _ (preserves_symplecticForm_iff_adjoint_mul_eq_one.2 (Matrix.map_injective (f := PadicInt.Coe.ringHom) Subtype.val_injective ?_)) fun i j => ?_))
    · change up _ = up _
      rw [map_mul, map_one, ← mem_symplecticGroup_iff_symplecticAdjoint_mul.1 (((sp_holds₃ ℚ_[p] g fun _ => True).1 u).2.2 _), ← k]
      exact congrArg (· * _) (symplecticAdjoint_map _ _).symm
    · simp [mul_assoc])
  rw [← e, this, Polynomial.eval_zero]
end ProPGrothendieck.SurfaceZariskiDensity
