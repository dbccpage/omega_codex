import Gln.GaussianModel.Cohomology.Rank.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace GaussianCohomology
open RamanujanBound Function Matrix
open scoped Kronecker ENNReal

theorem Dimension.linear_of_monotone {P : ℝ → ℝ → Prop} (add : ∀ {a b c d}, P a b → P c d → P (a + c) (b + d))
    (mono : ∀ {a b c d}, P a b → P c d → a ≤ c → b ≤ d) {c x y : ℝ} (one : P 1 c) (h : P x y) (pos : 0 ≤ x) : y = c * x := by
  have mul {x y} (h : P x y) (n : ℕ) : P (1 + n * x) (c + n * y) := by
    induction n with
    | zero => simpa
    | succ n k => simpa [add_mul, add_assoc] using add k h
  have p : 0 ≤ c := by simpa using mono one (add one one)
  by_contra e
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_sub_pos.2 e) c
  have a := Nat.floor_le (mul_nonneg n.cast_nonneg pos)
  have b := (Nat.lt_floor_add_one (n * x)).le
  have u := mono (mul one ⌊n * x⌋₊) (mul h n) (by linarith)
  have v := mono (mul h n) (add (mul one ⌊n * x⌋₊) one) (by linarith)
  rw [nsmul_eq_mul] at l
  rcases abs_choice (y - c * x) with e | e <;> rw [e] at l <;> nlinarith

structure IsMatrixRank {A : Type} [Ring A] (r : ∀ (ι κ : Type) [Fintype ι] [Fintype κ], Matrix ι κ A → ℝ) : Prop where
  mul_le {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (a : Matrix ι κ A) (b : Matrix κ μ A) (c : Matrix μ ν A) : r _ _ (a * b * c) ≤ r _ _ b
  blocks {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (a : Matrix ι κ A) (b : Matrix μ ν A) : r _ _ (fromBlocks a 0 0 b) = r _ _ a + r _ _ b

variable {R S : Type} [Ring R] [Norm R] [Neumann R] [Ring S] [Norm S] [Neumann S] {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem isMatrixRank_mrank : IsMatrixRank (A := R) fun _ _ _ _ A => mrank A :=
  ⟨fun _ _ _ => (mrank_mul_le_left ..).trans (mrank_mul_le_right ..), mrank_fromBlocks⟩

theorem IsMatrixRank.comap {A B : Type} [Ring A] [Ring B] {r} (h : IsMatrixRank (A := B) r) (φ : A →+* B) : IsMatrixRank fun ι κ _ _ a => r ι κ (a.map φ) :=
  ⟨by simp [Matrix.map_mul, h.mul_le], by simp [fromBlocks_map, h.blocks]⟩

theorem IsMatrixRank.eq {r} (h : IsMatrixRank (A := R) r) (A : Matrix ι κ R) : r ι κ A = r Unit Unit 1 * mrank A := by
  refine Dimension.linear_of_monotone (P := fun x y => ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (A : Matrix ι κ R), mrank A = x ∧ r ι κ A = y) ?_ ?_
    ⟨Unit, Unit, _, _, 1, by simp, rfl⟩ ⟨_, _, _, _, A, rfl, rfl⟩ (mrank_nonneg A) <;> rintro _ _ _ _ ⟨_, _, _, _, A, rfl, rfl⟩ ⟨_, _, _, _, B, rfl, rfl⟩
  · exact ⟨_, _, _, _, _, mrank_fromBlocks A B, h.blocks A B⟩
  · intro l; obtain ⟨P, Q, rfl⟩ := exists_factor_of_mrank_le l; exact h.mul_le ..

@[simp] theorem mrank_map (A : Matrix ι κ R) {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) : mrank (A.map φ) = mrank A := by
  simpa using (isMatrixRank_mrank.comap (φ : R →+* S)).eq A

protected theorem Neumann.norm_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x : R) : ‖φ x‖ = ‖x‖ := by
  simpa only [mrank_unique, Matrix.map_apply, of_apply] using mrank_map (.of fun _ _ : Unit => x) φ

theorem Neumann.injective {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) : Injective φ :=
  (injective_iff_map_eq_zero φ).2 fun x h => eq_zero (by rw [← Neumann.norm_map φ, h, Neumann.norm_zero])

theorem mrank_kronecker (φ : R →+* S) (A : Matrix ι κ R) {D : Matrix μ ν S} (c : ∀ x i j, Commute (φ x) (D i j)) : mrank (A.map φ ⊗ₖ D) = mrank A * mrank D := by
  classical
  have h : IsMatrixRank (A := R) fun _ _ _ _ A => mrank (A.map φ ⊗ₖ D) := ⟨fun a b d => by
    convert isMatrixRank_mrank.mul_le (a.map φ ⊗ₖ (1 : Matrix μ μ S)) (b.map φ ⊗ₖ D) (d.map φ ⊗ₖ (1 : Matrix ν ν S))
    ext; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, mul_assoc, (c _ _ _).eq, (c _ _ _).left_comm], fun a b => by
    rw [← mrank_fromBlocks, ← mrank_submatrix _ (Equiv.sumProdDistrib ..).symm (Equiv.sumProdDistrib ..).symm]
    congr 1; ext (i | i) (j | j) <;> simp⟩
  rw [h.eq A, mul_comm, ← mrank_submatrix D (.punitProd μ) (.punitProd ν)]
  congr 2; ext; simp

section
variable {k N : Type} [CommRing k] [Ring N] [Norm N] [Neumann N] [Algebra k R] [Algebra k S] [Algebra k N] (P : Pairing k R S N)

theorem Pairing.mrank_kronecker (A : Matrix ι κ R) (D : Matrix μ ν S) : mrank (A.map P.left ⊗ₖ D.map P.right) = mrank A * mrank D :=
  mrank_map D P.right ▸ GaussianCohomology.mrank_kronecker P.left.toRingHom A fun _ _ _ => P.commute ..

theorem Neumann.norm_mul_of_commute (φ : R →+* S) {y : S} (c : ∀ x, Commute (φ x) y) (x : R) : ‖φ x * y‖ = ‖x‖ * ‖y‖ := by
  let _ : Unique (Unit × Unit) := .mk' _
  simpa [mrank_unique] using mrank_kronecker φ (.of fun _ _ : Unit => x) (D := .of fun _ _ : Unit => y) fun _ _ _ => c _

theorem Pairing.norm_mul (x : R) (y : S) : ‖P.left x * P.right y‖ = ‖x‖ * ‖y‖ :=
  Neumann.norm_map P.right y ▸ Neumann.norm_mul_of_commute P.left.toRingHom (P.commute · y) x
end

structure IsLength (ℓ : ∀ (M : Type) [AddCommGroup M] [Module R M], ℝ≥0∞) : Prop where
  add {L M N : Type} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : L →ₗ[R] M} {g : M →ₗ[R] N} :
    Exact f g → Injective f → Surjective g → ℓ M = ℓ L + ℓ N
  le (M : Type) [AddCommGroup M] [Module R M] : ℓ M ≤ ⨆ (A : Submodule R M) (_ : A.FG), ℓ A

namespace IsLength
variable {ℓ : ∀ (M : Type) [AddCommGroup M] [Module R M], ℝ≥0∞} (h : IsLength ℓ) {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
include h

omit [Norm R] [Neumann R] in
theorem mono (f : M →ₗ[R] N) (i : Injective f) : ℓ M ≤ ℓ N := le_self_add.trans (h.add f.exact_map_mkQ_range i (Submodule.mkQ_surjective _)).ge

theorem eq_of_fg {c} (e : ∀ A : Submodule R M, Module.Finite R A → ℓ A = c * moduleLength R A) : ℓ M = c * moduleLength R M := by
  simp only [Module.Finite.iff_fg] at e
  refine ((h.le M).trans (iSup₂_le fun A a => by grw [e A a, moduleLength_submodule_le])).antisymm ((mul_le_mul_right (elength_le_iSup_fg (.of R M)) c).trans ?_)
  simp only [ENNReal.mul_iSup]
  exact iSup₂_le fun A a => (e A a).ge.trans (h.mono _ A.injective_subtype)

theorem eq (fin : ℓ R ≠ ⊤) : ℓ M = ℓ R * moduleLength R M := by
  have prod (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : ℓ (M × N) = ℓ M + ℓ N :=
    h.add Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective
  have free (n : ℕ) : ℓ (Fin n → R) ≠ ⊤ := by
    induction n with
    | zero => exact ne_top_of_le_ne_top fin (h.mono 0 (injective_of_subsingleton _))
    | succ n k => exact ne_top_of_le_ne_top (by simp [prod, fin, k]) (h.mono _ (Fin.consLinearEquiv R fun _ => R).symm.injective)
  have space (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] (m : ℓ M ≠ ⊤) : ℓ M = ℓ R * moduleLength R M := by
    rw [← ENNReal.toReal_eq_toReal_iff' m (ENNReal.mul_ne_top fin FinDim.ne_top), ENNReal.toReal_mul]
    refine Dimension.linear_of_monotone
      (P := fun x y => ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M), Module.Finite R M ∧ Module.Projective R M ∧ ℓ M ≠ ⊤ ∧ rdim R M = x ∧ (ℓ M).toReal = y) ?_ ?_
      ⟨R, _, _, inferInstance, inferInstance, fin, realDim_self, rfl⟩ ⟨M, _, _, ‹_›, ‹_›, m, rfl, rfl⟩ realModuleDim_nonneg <;>
      rintro _ _ _ _ ⟨M, _, _, _, _, m, rfl, rfl⟩ ⟨N, _, _, _, _, n, rfl, rfl⟩
    · exact ⟨M × N, inferInstance, inferInstance, inferInstance, inferInstance, by simp [prod, m, n, ENNReal.toReal_add]⟩
    · exact fun l => let ⟨f, i⟩ := exists_injective_of_realDim_le l; ENNReal.toReal_mono n (h.mono f i)
  refine h.eq_of_fg fun A _ => ?_
  obtain ⟨n, f, s⟩ := Module.Finite.exists_fin' R A
  have k : ℓ f.ker = ℓ R * moduleLength R f.ker := h.eq_of_fg fun B _ =>
    have i : Injective (f.ker.subtype ∘ₗ B.subtype) := Subtype.val_injective.comp Subtype.val_injective
    have := projective_of_injective _ i
    space B (ne_top_of_le_ne_top (free n) (h.mono _ i))
  have e := space _ (free n)
  rwa [h.add f.exact_subtype_ker_map Subtype.val_injective s, moduleLength_eq_add_of_exact f.exact_subtype_ker_map Subtype.val_injective s, k, mul_add,
    ENNReal.add_right_inj (ENNReal.mul_ne_top fin FinDim.ne_top)] at e

end IsLength
end GaussianCohomology
