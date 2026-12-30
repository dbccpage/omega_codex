import Gln.ForMathlib.Compatibility02.Lemmas

open Polynomial

theorem Module.End.apply_aeval {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {f : End R V} {g : End R W} {T : V →ₗ[R] W}
    (eq : ∀ v, T (f v) = g (T v)) (p : R[X]) (v : V) : T (aeval f p v) = aeval g p (T v) :=
  (LinearMap.ofAEval f ((AEval'.of g).toLinearMap ∘ₗ T)
    fun x ↦ by simp [AEval'.X_smul_of, eq]).map_smul p (AEval'.of f v)

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

theorem map_aeval {A : Matrix ι ι R} (φ : R →+* S) (p : R[X]) :
    (aeval A p).map φ = aeval (A.map φ) (p.map φ) :=
  map_aeval_eq_aeval_map (ψ := φ.mapMatrix)
    (RingHom.ext fun c => by simp [algebraMap_eq_diagonal, Pi.algebraMap_def]) p A

theorem aeval_mulVecLin (A : Matrix ι ι R) (p : R[X]) :
    aeval A.mulVecLin p = (aeval A p).mulVecLin :=
  aeval_algHom_apply toLinAlgEquiv' A p

theorem pow_mul_eq_mul_pow_of_mul_eq_mul {A : Matrix ι ι S} {B : Matrix κ κ S} {X : Matrix ι κ S}
    (intertwines : A * X = X * B) (m : ℕ) : A ^ m * X = X * B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, intertwines, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]

variable [Algebra R S]

theorem map_algebraMap_aeval (A : Matrix ι ι R) (p : R[X]) :
    (aeval A p).map (algebraMap R S) = aeval (A.map (algebraMap R S)) p :=
  (aeval_algHom_apply (Algebra.ofId R S).mapMatrix A p).symm

theorem aeval_intertwine {A : Matrix ι ι S} {B : Matrix κ κ S} {X : Matrix ι κ S}
    (intertwines : A * X = X * B) (p : Polynomial R) : aeval A p * X = X * aeval B p := by
  simp only [aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    pow_mul_eq_mul_pow_of_mul_eq_mul intertwines]

end Semiring

variable {K L : Type*} [Field K] [Field L] {A : Matrix ι ι K}

theorem _root_.Algebra.lie_mem_adjoin {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {S : Set B} {a z : B}
    (lie_mem : ∀ x ∈ S, ⁅a, x⁆ ∈ Algebra.adjoin R S) (mem : z ∈ Algebra.adjoin R S) :
    ⁅a, z⁆ ∈ Algebra.adjoin R S := by
  induction mem using Algebra.adjoin_induction with
  | mem x hx => exact lie_mem x hx
  | algebraMap c => simp [Ring.lie_def, Algebra.commutes]
  | add x y _ _ hx hy =>
    simpa [Ring.lie_def, mul_add, add_mul, add_sub_add_comm] using add_mem hx hy
  | mul x y x_mem y_mem hx hy =>
    simpa [Ring.lie_def, mul_sub, sub_mul, mul_assoc] using
      add_mem (mul_mem hx y_mem) (mul_mem x_mem hy)

section

variable {R : Type*} [CommRing R] {A X : Matrix ι ι R} {W : Submodule R (ι → R)}

theorem mulVec_mem_of_mem_adjoin {O : Type*} [CommRing O] [Algebra O R]
    {W : Submodule O (ι → R)} {S}
    (mem : A ∈ Algebra.adjoin O S) (stable : ∀ X ∈ S, ∀ w ∈ W, X *ᵥ w ∈ W) : ∀ w ∈ W,
    A *ᵥ w ∈ W := by
  induction mem using Algebra.adjoin_induction with
  | mem x hx => exact stable x hx
  | algebraMap c => simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using fun w => W.smul_mem c
  | add x y _ _ hx hy => exact fun w hw => add_mulVec x y w ▸ add_mem (hx w hw) (hy w hw)
  | mul x y _ _ hx hy => exact fun w hw => mulVec_mulVec w x y ▸ hx _ (hy w hw)

theorem mulVec_mem_of_mem_adjoin_singleton (mem : A ∈ Algebra.adjoin R {X})
    (stable : ∀ w ∈ W, X *ᵥ w ∈ W) : ∀ w ∈ W, A *ᵥ w ∈ W :=
  mulVec_mem_of_mem_adjoin mem (by simpa)

end

theorem map_mem_adjoin_singleton (φ : K →+* L) {A X : Matrix ι ι K}
    (mem : A ∈ Algebra.adjoin K {X}) : A.map φ ∈ Algebra.adjoin L {X.map φ} := by
  obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval K X mem
  rw [map_aeval]
  exact aeval_mem_adjoin_singleton L _

theorem aeval_mulVec_eq_eval_smul {S : Type*} [CommRing S] {A : Matrix ι ι S} {v : ι → S} {a : S}
    (eigen : A *ᵥ v = a • v) (p : S[X]) : aeval A p *ᵥ v = p.eval a • v := by
  simpa [aeval_mulVecLin] using Module.End.aeval_apply_of_mem_apply_eq_smul (f := A.mulVecLin) eigen

theorem mem_spectrum_iff_exists_mulVec_eq {a : K} :
    a ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]

theorem aeval_eq_zero_of_mem_spectrum {R : Type*} [CommSemiring R] [Algebra R K] {p : R[X]}
    (kills : aeval A p = 0) {a : K} (ha : a ∈ spectrum K A) : aeval a p = 0 := by
  obtain ⟨v, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  simpa [kills, ne] using (aeval_mulVec_eq_eval_smul eigen (p.map (algebraMap R K))).symm

theorem _root_.IsIdempotentElem.trace_eq_rank (idem : IsIdempotentElem A) : A.trace = A.rank := by
  rw [← trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ (idem.map toLinAlgEquiv')).trace

theorem minpoly_map_dvd_map_iff (φ : K →+* L) {p : K[X]} :
    minpoly L (A.map φ) ∣ p.map φ ↔ minpoly K A ∣ p := by
  rw [minpoly.dvd_iff, minpoly.dvd_iff, ← map_aeval]
  exact map_eq_zero_iff φ.mapMatrix (map_injective φ.injective)

theorem isSemisimple_mulVecLin_iff :
    Module.End.IsSemisimple A.mulVecLin ↔ Squarefree (minpoly K A) := by
  rw [← minpoly_toLin' A]
  exact ⟨fun h => h.minpoly_squarefree,
    fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval K _)⟩

theorem isSemisimple_of_map (φ : K →+* L)
    (semisimple : Module.End.IsSemisimple (A.map φ).mulVecLin) :
    Module.End.IsSemisimple A.mulVecLin := by
  rw [isSemisimple_mulVecLin_iff] at semisimple ⊢
  refine IsRadical.squarefree (minpoly.ne_zero A.isIntegral) fun n p ↦ ?_
  simpa only [← Polynomial.map_pow, minpoly_map_dvd_map_iff] using semisimple.isRadical n (p.map φ)

theorem isSemisimple_map [PerfectField K] (φ : K →+* L)
    (semisimple : Module.End.IsSemisimple A.mulVecLin) :
    Module.End.IsSemisimple (A.map φ).mulVecLin :=
  isSemisimple_mulVecLin_iff.2 <| .squarefree_of_dvd ((minpoly_map_dvd_map_iff φ).2 dvd_rfl)
    (PerfectField.separable_iff_squarefree.2
      (isSemisimple_mulVecLin_iff.1 semisimple)).map.squarefree

end Matrix
