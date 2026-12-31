import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.Statement
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open MvPolynomial GaussianVarieties

noncomputable section
namespace GeneralLinearForms.KahlerHodge.PatchA

theorem complete {K ι α : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype α] {v : α → ι → K} (h : LinearIndependent K v) (d : ℕ)
    (hd : Fintype.card α + d ≤ Fintype.card ι) : ∃ s : Fin d → ι, LinearIndependent K (Sum.elim v fun k => (Pi.single (s k) 1 : ι → K)) := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    convert h.comp (Equiv.sumEmpty α (Fin 0)) (Equiv.injective _) using 1
    ext (a | a) : 1
    · rfl
    · exact a.elim0
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    have : ∃ b, (Pi.single b 1 : ι → K) ∉ Submodule.span K (Set.range (Sum.elim v fun k => (Pi.single (s k) 1 : ι → K))) := by
      by_contra! H
      have t : Submodule.span K (Set.range (Sum.elim v fun k => (Pi.single (s k) 1 : ι → K))) = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        simpa using H b
      have := finrank_span_eq_card hs
      rw [t] at this
      simp at this
      omega
    obtain ⟨b, hb⟩ := this
    refine ⟨Fin.cons b s, ?_⟩
    convert (hs.option hb).comp (Sum.elim (fun a => some (.inl a)) (Fin.cases none fun k => some (.inr k))) ?_ using 1
    · ext (a | a) : 1
      · rfl
      · cases a using Fin.cases <;> rfl
    · rintro (a | a) (a' | a')
      · simp
      · cases a' using Fin.cases <;> simp
      · cases a using Fin.cases <;> simp
      · cases a using Fin.cases <;> cases a' using Fin.cases <;> simp

theorem euler {σ A K : Type} [Fintype σ] [CommRing A] [CommRing K] [Algebra A K] {f : MvPolynomial σ A} {n} (h : f.IsHomogeneous n) (x : σ → K) :
    ∑ j, aeval x (pderiv j f) * x j = n * aeval x f := by
  have := congrArg (aeval x) h.sum_X_mul_pderiv
  simpa [map_sum, mul_comm] using this

theorem aeval_cast {σ K : Type} [Field K] [Algebra ℚ K] [Algebra ℤ K] (x : σ → K) (f : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom ℚ) f) = aeval x f := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

def eqn {σ : Type} {c d : ℕ} (f : Fin c → MvPolynomial σ ℤ) (j : σ) (s : Fin d → σ) : Option (Fin c) ⊕ Fin d → MvPolynomial σ ℤ :=
  Sum.elim (fun o => o.elim (X j) f) fun k => X (s k)

theorem jacobian (P : Factor) {x : P.Var → ℂ} (hx : x ∈ cone P) {j} (hj : x j = 1) (e : P.Var ≃ Option (Fin P.c) ⊕ Fin P.d) :
    ∃ (f : Fin P.c → MvPolynomial P.Var ℤ) (s : Fin P.d → P.Var) (u : MvPolynomial P.Var ℚ), (∀ i, f i ∈ P.eqs) ∧ aeval x u ≠ 0 ∧
      ∀ z : P.Var → ℂ, aeval z u ≠ 0 → (Matrix.of fun a b => aeval z (pderiv b (eqn f j s (e a)))).det ≠ 0 ∧ ((∀ i, aeval z (f i) = 0) → ∀ g ∈ P.eqs, aeval z g = 0) := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : P.Var → Qbar, ∀ p : MvPolynomial P.Var ℚ, aeval x p = 0 → aeval y p = 0 := by
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal (vanishingIdeal ℚ {x}) (Ideal.IsPrime.ne_top inferInstance)
    obtain ⟨y, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal Qbar hm
    exact ⟨y, fun p h => (mem_vanishingIdeal_singleton_iff y p).1 (le ((mem_vanishingIdeal_singleton_iff x p).2 h))⟩
  have yj : y j = 1 := by
    have := hy (X j - 1) (by simp [hj])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  have y0 : ∀ g ∈ P.eqs, aeval y g = 0 := fun g h => by rw [← aeval_cast]; exact hy _ (by rw [aeval_cast]; exact hx.2 g h)
  obtain ⟨f, hf, li, hu⟩ := P.smooth.2 y (fun h => by simp [h] at yj) (by rintro _ ⟨g, h, rfl⟩; rw [aeval_cast]; exact y0 g h)
  choose f hf e' using hf
  obtain rfl := funext e'
  simp only [pderiv_map, aeval_cast] at li
  have nj : (Pi.single j 1 : P.Var → Qbar) ∉ Submodule.span Qbar (Set.range fun i b => aeval y (pderiv b (f i))) := by
    intro h
    have : ∀ w ∈ Submodule.span Qbar (Set.range fun i b => aeval y (pderiv b (f i))), ∑ b, w b * y b = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w h =>
        obtain ⟨i, rfl⟩ := h
        obtain ⟨n, hn⟩ := P.homogeneous (hf i)
        rw [euler hn, y0 _ (hf i), mul_zero]
      | zero => simp
      | add a b _ _ h k => simp [add_mul, Finset.sum_add_distrib, h, k]
      | smul a b _ h => simp [mul_assoc, ← Finset.mul_sum, h]
    simpa [Pi.single_apply, yj] using this _ h
  obtain ⟨s, hs⟩ := complete (li.option nj) P.d (by simp; omega)
  choose! u hu hu' using hu
  let J : MvPolynomial P.Var ℤ := (Matrix.of fun a b => pderiv b (eqn f j s (e a))).det
  have hJ {K : Type} [Field K] [Algebra ℤ K] (z : P.Var → K) : aeval z J = (Matrix.of fun a b => aeval z (pderiv b (eqn f j s (e a)))).det := AlgHom.map_det _ _
  refine ⟨f, s, map (Int.castRingHom ℚ) J * ∏ g ∈ P.finite.toFinset, u (map (Int.castRingHom ℚ) g), hf, fun h => ?_, fun z hz => ?_⟩
  · have := hy _ h
    rw [map_mul, map_prod, aeval_cast, hJ] at this
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun g k => hu _ ⟨g, by simpa using k, rfl⟩) this
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    convert hs.comp e e.injective using 1
    ext a b
    simp only [Matrix.row, Matrix.of_apply, Function.comp]
    rcases e a with (_ | i) | k <;> simp [eqn, pderiv_X, Pi.single_apply, eq_comm]
  · rw [map_mul, map_prod, aeval_cast, hJ] at hz
    refine ⟨left_ne_zero_of_mul hz, fun h g k => ?_⟩
    have ne := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hz) g (by simpa using k)
    have : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (f i)) ≤ RingHom.ker (aeval z) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simpa [aeval_cast] using h i)
    have := this (hu' _ ⟨g, k, rfl⟩)
    rw [RingHom.mem_ker, map_mul, aeval_cast] at this
    exact (mul_eq_zero.1 this).resolve_left ne

end GeneralLinearForms.KahlerHodge.PatchA
