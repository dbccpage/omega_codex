import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.RegularityDefs
namespace ArtinAllFields.EisensteinContinuation₃.PlainPoints
open Gal IsLocalRing Polynomial Filter
variable {G A R K ι : Type} [Group G] [CommGroup A] [CommRing R] [Field K] [Fintype ι] {n : ℕ}

def HasTorsionFreeImage (φ : G →* A) : Prop := ∀ g, IsOfFinOrder (φ g) → φ g = 1

theorem eventually_free {a b : A} (h : ¬ (IsOfFinOrder a ∧ IsOfFinOrder b)) : ∀ᶠ k : ℕ in atTop, ¬ IsOfFinOrder (a * b ^ k) := by
  by_cases! e : ∀ k : ℕ, ¬ IsOfFinOrder (a * b ^ k)
  · exact .of_forall e
  obtain ⟨k, hk⟩ := e
  filter_upwards [eventually_gt_atTop k] with l lt hl
  have : IsOfFinOrder b := .of_pow (n := l - k) (by
    have := hl.mul hk.inv
    rwa [← div_eq_mul_inv, mul_div_mul_left_eq_div, div_eq_mul_inv, ← pow_sub _ lt.le] at this) (by omega)
  exact h ⟨by simpa using hk.mul (this.pow (n := k)).inv, this⟩

theorem exists_avoid (φ : ι → G →* A) (h : ∀ i, ∃ g, ¬ IsOfFinOrder (φ i g)) : ∃ g, ∀ i, ¬ IsOfFinOrder (φ i g) := by
  classical
  suffices ∀ s : Finset ι, ∃ g, ∀ i ∈ s, ¬ IsOfFinOrder (φ i g) by simpa using this .univ
  refine Finset.induction (by simp) fun i s _ ⟨g, hg⟩ => ?_
  obtain ⟨γ, hγ⟩ := h i
  obtain ⟨k, hk⟩ := ((insert i s).eventually_all.2 fun l m => eventually_free (a := φ l g) (b := φ l γ) fun z =>
    (Finset.mem_insert.1 m).elim (fun e => hγ (e ▸ z.2)) (hg l · z.1)).exists
  exact ⟨g * γ ^ k, by simpa only [map_mul, map_pow] using hk⟩

theorem span_le_of_pow {B : Type} [Ring B] [Algebra K B] (Y : G →* B) (χ : ι → G →* Kˣ) (ch : ∀ g, aeval (Y g) (∏ i, (X - C (χ i g).1)) = 0)
    (Γ Δ : Subgroup G) (pw : ∀ g ∈ Γ, ∃ m, 0 < m ∧ g ^ m ∈ Δ) {γ} (hγ : γ ∈ Γ) (sep : ∀ i l, i ≠ l → ¬ IsOfFinOrder (χ i γ / χ l γ)) :
    Submodule.span K (Y '' Γ) ≤ Submodule.span K (Y '' Δ) := by
  classical
  have key (g) (hg : g ∈ Γ) (sep : ∀ i l, i ≠ l → ¬ IsOfFinOrder (χ i g / χ l g)) : Y g ∈ Algebra.adjoin K (Δ.toSubmonoid.map Y : Set B) := by
    obtain ⟨m, pos, h⟩ := pw g hg
    have inj : Function.Injective fun i => (χ i g).1 ^ m := fun i l h => by_contra fun ne => sep i l ne
      (isOfFinOrder_iff_pow_eq_one.2 ⟨m, pos, by rw [div_pow, div_eq_one]; exact Units.ext h⟩)
    obtain ⟨P, hP⟩ : ∃ P : K[X], ∀ i, P.eval ((χ i g).1 ^ m) = χ i g :=
      ⟨_, fun i => Lagrange.eval_interpolate_at_node (fun i => (χ i g).1) inj.injOn (Finset.mem_univ i)⟩
    have : aeval (Y g) (P.comp (X ^ m) - X) = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero (Fintype.prod_dvd_of_coprime
      (pairwise_coprime_X_sub_C (s := fun i => (χ i g).1) fun i l h => inj (congrArg (· ^ m) h)) fun i => by simp [dvd_iff_isRoot, hP]) (ch g)
    rw [map_sub, aeval_comp, aeval_X_pow, aeval_X, sub_eq_zero] at this
    rw [← this]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (by exact ⟨_, h, map_pow ..⟩)) (aeval_mem_adjoin_singleton K _)
  rw [Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun ne =>
    eventually_free (a := χ i g / χ l g) fun z => sep i l ne z.2).exists
  have := mul_mem (key (g * γ ^ k) (mul_mem hg (pow_mem hγ k)) (by simpa only [map_mul, map_pow, div_pow, mul_div_mul_comm] using hk))
    (pow_mem (key γ⁻¹ (inv_mem hγ) fun i l ne => by rw [map_inv, map_inv, inv_div_inv]; exact sep l i ne.symm) k)
  rwa [← map_pow, ← map_mul, inv_pow, mul_inv_cancel_right, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at this

omit [Group G] in
theorem eq_top_of_res [IsLocalRing R] (Y : G → Mat n R) (s : Set G) (h : Submodule.span (ResidueField R) ((fun g => (Y g).map (residue R)) '' s) = ⊤)
    (f : R →+* K) {t : Fin n → R} (ht : ∀ i, f (t i) ≠ 0) {V : Submodule K (Mat n K)} (hV : ∀ g ∈ s, (toMat t (Y g)).map f ∈ V) : V = ⊤ := by
  let := f.toAlgebra
  let W := (V.restrictScalars R).comap ((Algebra.linearMap R K).mapMatrix ∘ₗ toMatLin t)
  have : ⊤ ≤ W := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun M _ => by
    have : Submodule.span R ((fun g => (Y g).map (residue R)) '' s) ≤ W.map (Algebra.linearMap R _).mapMatrix :=
      Submodule.span_le.2 fun _ ⟨g, m, e⟩ => ⟨Y g, hV g m, e⟩
    rw [← Submodule.restrictScalars_span R (ResidueField R) residue_surjective, h] at this
    obtain ⟨N, hN, e⟩ := @this (M.map (residue R)) trivial
    refine Submodule.mem_sup.2 ⟨N, hN, M - N, ?_, add_sub_cancel ..⟩
    rw [Matrix.matrix_eq_sum_single (M - N)]
    exact sum_mem fun i _ => sum_mem fun k _ => by
      simpa using Submodule.smul_mem_smul (Ideal.Quotient.eq.1 (congrFun₂ e.symm i k) : M i k - N i k ∈ _) (Submodule.mem_top (x := Matrix.single i k (1 : R)))
  refine Submodule.eq_top_iff'.2 fun M => Matrix.induction_on M (fun _ _ => add_mem) fun i k c => ?_
  have w : f (wt t i k) ≠ 0 := by rw [map_wt, wt, Finset.prod_ne_zero_iff]; intros; split_ifs; exacts [ht _, one_ne_zero]
  convert V.smul_mem (c / f (wt t i k)) (show (toMat t (.single i k 1)).map f ∈ V from this trivial) using 1
  ext a b
  by_cases e : i = a ∧ k = b
  · simp [toMat_apply, ← e.1, ← e.2, w]
  · simp [toMat_apply, e]

theorem charpoly_zero (f : R →+* K) {t : Fin n → R} (ht : ∀ i, f (t i) = 0) (y : Mat n R) : (toMat t y).charpoly.map f = ∏ i, (X - C (f (y i i))) := by
  rw [← Matrix.charpoly_map, Matrix.charpoly_of_upperTriangular]
  · simp [toMat_apply]
  intro i k (h : k < i)
  rw [Matrix.map_apply, toMat_apply, map_mul, map_wt, wt, Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) (by simp [h, ht]), zero_mul]

theorem charpoly_conj {t : Fin n → R} {k : Mat n R} {s s'} (u : IsUni s k) {g : El n R} (h : (unipotentConj t k g).y ∈ tri n R s') :
    (toMat t g.y).charpoly = ∏ i, (X - C ((unipotentConj t k g).y i i)) := by
  have : triangularAlgebraMul t k (uinv t k) = 1 := congrArg El.y (u.uinv t).2.2
  rw [← charpoly_tri t h, unipotentConj, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.charpoly_mul_comm, ← toMat_orderMul, ← orderMul_assoc, this, one_orderMul]

theorem exists_roots [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {P : R[X]} (m : P.Monic) {c : ι → ResidueField R}
    (inj : Function.Injective c) (h : P.map (residue R) = ∏ i, (X - C (c i))) : ∃ a : ι → R, (∀ i, residue R (a i) = c i) ∧ P = ∏ i, (X - C (a i)) := by
  have (i : ι) : ∃ a, P.IsRoot a ∧ residue R a = c i := by
    obtain ⟨x, e⟩ := residue_surjective (c i)
    have z : (∏ i, (X - C (c i))).eval (c i) = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨a, r, k⟩ := HenselianRing.is_henselian (I := maximalIdeal R) P m x (by rw [← residue_eq_zero_iff, ← eval_map_apply, h, e, z]) (.map _ (by
      rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, ← derivative_map, h, e]
      exact (separable_prod_X_sub_C_iff.2 inj).eval₂_derivative_ne_zero (.id _) z))
    exact ⟨a, r, (Ideal.Quotient.eq.2 k).trans e⟩
  choose a r e using this
  refine ⟨a, e, eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) m (Fintype.prod_dvd_of_coprime
    (fun i l ne => isCoprime_X_sub_C_of_isUnit_sub ?_) fun i => dvd_iff_isRoot.2 (r i)) ?_⟩
  · rw [← residue_ne_zero_iff_isUnit, map_sub, e, e, sub_ne_zero]; exact inj.ne ne
  · rw [← m.natDegree_map (residue R), h]; simp

variable [DecidableEq ι]

theorem charpoly_smul [Infinite K] {M : Matrix ι ι K} {u : K} (hu : u ≠ 0) {a : ι → K} (h : M.charpoly = ∏ i, (X - C (a i))) :
    (u • M).charpoly = ∏ i, (X - C (u * a i)) := Polynomial.funext <| (mul_left_surjective₀ hu).forall.2 fun x => by
  rw [Matrix.eval_charpoly, show Matrix.scalar ι (u * x) = u • Matrix.scalar ι x from Matrix.diagonal_smul u fun _ => x, ← smul_sub,
    Matrix.det_smul, ← Matrix.eval_charpoly, h]
  simp [eval_prod, ← mul_sub, Finset.prod_mul_distrib]

theorem det_sub_one {M : Matrix ι ι K} {u : K} (hu : u ≠ 0) (h : M.charpoly.eval u ≠ 0) : (u⁻¹ • M - 1).det ≠ 0 := by
  have : Matrix.scalar ι u - M = -u • (u⁻¹ • M - 1) := by rw [neg_smul, smul_sub, smul_inv_smul₀ hu, neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [Matrix.eval_charpoly, this, Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

open Matrix in
theorem isCoord_of_mem [IsLocalRing R] {u t : ι → R} (h : IsCoord u) (ht : ∀ i, t i ∈ maximalIdeal R) (m : ∀ i, u i ∈ ideal t) : IsCoord t := by
  choose A hA using fun i => Ideal.mem_span_range_iff_exists_fun.1 (m i)
  have key (c : ι → R) (z : c ᵥ* of A ⬝ᵥ t ∈ maximalIdeal R ^ 2) : ∀ i, c i ∈ maximalIdeal R :=
    h.2.2 c (by rwa [← dotProduct_mulVec, show of A *ᵥ t = u from _root_.funext hA] at z)
  have : IsUnit (of A) := by
    rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, Ne, ← exists_vecMul_eq_zero_iff]
    rintro ⟨c, ne, z⟩
    obtain ⟨c, rfl⟩ := residue_surjective.comp_left c
    refine ne (_root_.funext fun i => (residue_eq_zero_iff _).2 (key c (sum_mem fun k _ => ?_) i))
    exact sq (maximalIdeal R) ▸ Ideal.mul_mem_mul ((residue_eq_zero_iff _).1 ((RingHom.map_vecMul ..).trans (congrFun z k))) (ht k)
  exact ⟨h.1, ht, (vecMul_surjective_iff_isUnit.2 this).forall.2 fun c z i => sum_mem fun k _ => Ideal.mul_mem_right _ _ (key c z k)⟩

end ArtinAllFields.EisensteinContinuation₃.PlainPoints
