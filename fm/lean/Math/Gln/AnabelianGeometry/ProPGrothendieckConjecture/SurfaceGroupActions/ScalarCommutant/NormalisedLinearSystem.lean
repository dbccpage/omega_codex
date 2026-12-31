import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix

theorem eq_zero_of_linear_system_map {A R τ I : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Fintype τ] [DecidableEq τ]
    (ψ : A →+* R) (r : I → τ → A) (h : ∀ x : τ → R, (∀ i, ∑ t, x t * ψ (r i t) = 0) → x = 0)
    (x : τ → A) (hx : ∀ i, ∑ t, x t * r i t = 0) : x = 0 := by
  let F := FractionRing R
  let χ : A →+* F := (algebraMap R F).comp ψ
  let v : I → τ → F := fun i t => χ (r i t)
  have hF : ∀ y : τ → F, (∀ i, ∑ t, y t * v i t = 0) → y = 0 := by
    intro y hy
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) y
    choose z hz using hd
    have hz0 : z = 0 := h z fun i => by
      apply IsFractionRing.injective R F
      rw [map_sum, map_zero, ← mul_zero (algebraMap R F d), ← hy i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, hz t, Algebra.smul_def, mul_assoc]; rfl
    funext t
    have := hz t
    rw [hz0, Pi.zero_apply, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2)
  have hsp : Submodule.span F (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h0 := hF (fun t => f (fun j => if t = j then 1 else 0)) fun i => by
      have : f (v i) = 0 := hle (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at this
      simpa [mul_comm] using this
    apply hf
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun t _ => by rw [congrFun h0 t]; simp
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' F v
  let B : Module.Basis κ F (τ → F) := Module.Basis.mk hli (by rw [hs, hsp])
  let e : τ ≃ κ := (Pi.basisFun F τ).indexEquiv B
  let M : Matrix τ τ A := of fun s t => r (a (e s)) t
  have hu : IsUnit (M.map χ) := linearIndependent_rows_iff_isUnit.1 (hli.comp e e.injective)
  have hd : M.det ≠ 0 := by
    intro h0
    have := (isUnit_iff_isUnit_det _).1 hu
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at this
    exact not_isUnit_zero this
  refine eq_zero_of_mulVec_eq_zero hd (funext fun s => ?_)
  simpa [mulVec, dotProduct, M, mul_comm] using hx (a (e s))

theorem eq_zero_of_linear_forms_map {A R τ I : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Fintype τ] [DecidableEq τ]
    (ψ : A →+* R) (f : I → (τ → A) → A) (g : I → (τ → R) → R) (hf : ∀ i, IsLinearMap A (f i)) (hg : ∀ i, IsLinearMap R (g i))
    (hfg : ∀ i x, g i (fun t => ψ (x t)) = ψ (f i x)) (h : ∀ x, (∀ i, g i x = 0) → x = 0)
    (x : τ → A) (hx : ∀ i, f i x = 0) : x = 0 := by
  refine eq_zero_of_linear_system_map ψ (fun i t => f i fun j => if t = j then 1 else 0) (fun y hy => h y fun i => ?_) x fun i => ?_
  · rw [← hy i]
    refine (LinearMap.pi_apply_eq_sum_univ ((hg i).mk' _) y).trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [← hfg]; simp [apply_ite ψ]
  · exact (LinearMap.pi_apply_eq_sum_univ ((hf i).mk' _) x).symm.trans (hx i)

def normalizedLinearSystem {B σ W : Type} [CommRing B] [Fintype σ] (b : σ → B) (N : W → Matrix σ σ B) (k0 k1 : σ) (Z : Matrix σ σ B) :
    (σ × σ) ⊕ (W × σ × σ × σ) ⊕ Option σ → B
  | .inl (k, l) => (Z *ᵥ b) k * b l - (Z *ᵥ b) l * b k
  | .inr (.inl (w, k, l, m)) => (Z * N w - N w * Z) k m * b l - (Z * N w - N w * Z) l m * b k
  | .inr (.inr (some m)) => Z k0 m
  | .inr (.inr none) => Z k1 k1

theorem isLinearMap_normalizedLinearSystem {B σ W : Type} [CommRing B] [Fintype σ] (b : σ → B) (N : W → Matrix σ σ B) (k0 k1 : σ) (i) :
    IsLinearMap B fun x : σ × σ → B => normalizedLinearSystem b N k0 k1 (of fun k l => x (k, l)) i := by
  have : IsLinearMap B fun Z => normalizedLinearSystem b N k0 k1 Z i := by
    rcases i with ⟨k, l⟩ | ⟨w, k, l, m⟩ | _ | m <;> constructor <;> intro x y <;>
      simp [normalizedLinearSystem, add_mulVec, smul_mulVec, Matrix.add_mul, Matrix.mul_add] <;> ring
  exact ⟨fun x y => this.1 (of fun k l => x (k, l)) (of fun k l => y (k, l)), fun c x => this.2 c (of fun k l => x (k, l))⟩

theorem normalizedLinearSystem_eq_zero_descent {A R σ W : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]
    (ψ : A →+* R) (b : σ → A) (N : W → Matrix σ σ A) (k0 k1 : σ)
    (h : ∀ Z, (∀ i, normalizedLinearSystem (fun l => ψ (b l)) (fun w => (N w).map ψ) k0 k1 Z i = 0) → Z = 0)
    (Z : Matrix σ σ A) (hZ : ∀ i, normalizedLinearSystem b N k0 k1 Z i = 0) : Z = 0 := by
  have := eq_zero_of_linear_forms_map ψ _ _ (isLinearMap_normalizedLinearSystem b N k0 k1) (isLinearMap_normalizedLinearSystem (fun l => ψ (b l)) (fun w => (N w).map ψ) k0 k1) (fun i x => by
    rcases i with ⟨k, l⟩ | ⟨w, k, l, m⟩ | _ | m <;> simp [normalizedLinearSystem, mulVec, dotProduct, Matrix.mul_apply])
    (fun x hx => funext fun p => congrFun (congrFun (h _ hx) p.1) p.2) (fun p => Z p.1 p.2) hZ
  ext k l
  exact congrFun this (k, l)

theorem exists_smul_sub_scalar_proportional {A σ W : Type} [CommRing A] [IsDomain A] [Fintype σ] [DecidableEq σ]
    (b : σ → A) (N : W → Matrix σ σ A) (hN : ∀ w, N w *ᵥ b = 0) (k0 k1 : σ) (h01 : k0 ≠ k1) (h0 : b k0 ≠ 0)
    (h : ∀ Z, (∀ i, normalizedLinearSystem b N k0 k1 Z i = 0) → Z = 0)
    (Z : Matrix σ σ A) (z1 : ∀ k l, (Z *ᵥ b) k * b l = (Z *ᵥ b) l * b k) (z2 : ∀ w k l m, (Z * N w - N w * Z) k m * b l = (Z * N w - N w * Z) l m * b k) :
    ∃ s t : A, s ≠ 0 ∧ ∀ k l m, (s • Z - scalar σ t) k m * b l = (s • Z - scalar σ t) l m * b k := by
  refine ⟨b k0, b k0 * Z k1 k1 - b k1 * Z k0 k1, h0, ?_⟩
  generalize ht : b k0 * Z k1 k1 - b k1 * Z k0 k1 = t
  have hsc : scalar σ t = t • (1 : Matrix σ σ A) := by rw [scalar_apply, smul_one_eq_diagonal]
  rw [hsc]
  have key := h (b k0 • (b k0 • Z - t • 1) - vecMulVec b ((b k0 • Z - t • (1 : Matrix σ σ A)) k0)) fun i => by
    rcases i with ⟨k, l⟩ | ⟨w, k, l, m⟩ | _ | m
    · generalize (b k0 • Z - t • (1 : Matrix σ σ A)) k0 = r
      simp only [normalizedLinearSystem, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      linear_combination (b k0 * b k0) * z1 k l
    · generalize (b k0 • Z - t • (1 : Matrix σ σ A)) k0 = r
      have := z2 w k l m
      simp only [normalizedLinearSystem, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul, mul_vecMulVec, hN,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.zero_apply] at this ⊢
      linear_combination (b k0 * b k0) * this
    · simp [normalizedLinearSystem, vecMulVec_apply, one_apply_ne h01, ← ht]; ring
    · simp [normalizedLinearSystem, vecMulVec_apply]
  generalize b k0 • Z - t • (1 : Matrix σ σ A) = D at key
  intro k l m
  have e1 := congrFun (congrFun key k) m
  have e2 := congrFun (congrFun key l) m
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Matrix.zero_apply] at e1 e2
  apply mul_left_cancel₀ h0
  linear_combination b l * e1 - b k * e2
end ProPGrothendieck.SurfaceGroupOuterActions.K
