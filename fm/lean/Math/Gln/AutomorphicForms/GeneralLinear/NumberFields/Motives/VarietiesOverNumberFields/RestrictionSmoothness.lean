import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionAlgebra
import Gln.GaussianModel.Cohomology.Weil.Statement

open MvPolynomial GaussianCohomology.Weil

namespace GeneralLinearForms.Link.W.Res
variable {ι σ k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] {c c' : ℕ} {S : Set (MvPolynomial ι K)} {S' : Set (MvPolynomial σ k)}

theorem jacobian [Algebra K L] [IsAlgClosure K L] (s : SmoothEquations S c) {x : ι → L} (x0 : x ≠ 0) (h : ∀ a ∈ S, aeval x a = 0) :
    ∃ a : Fin c → MvPolynomial ι K, (∀ r, a r ∈ S) ∧ LinearIndependent L (fun r j => aeval x (pderiv j (a r))) ∧
      ∀ g ∈ Ideal.span S, ∃ u, aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range a) := by
  let ε := IsAlgClosure.equiv K L (AlgebraicClosure K)
  have t (p : MvPolynomial ι K) : aeval (fun i => ε (x i)) p = ε (aeval x p) := (comp_aeval_apply x ε.toAlgHom p).symm
  obtain ⟨a, m, l, u⟩ := s.jacobian (fun i => ε (x i)) (fun c => x0 (funext fun i => by simpa using congrFun c i)) (by simpa [t] using h)
  simp only [t, Fintype.linearIndependent_iff, map_ne_zero] at l u
  refine ⟨a, m, Fintype.linearIndependent_iff.2 fun w hw r => ?_, fun g hg => ?_⟩
  · simpa using l (fun r => ε (w r)) (funext fun j => by simpa using congrArg ε (congrFun hw j)) r
  · refine Submodule.span_induction u ⟨1, by simp⟩ ?_ ?_ hg
    · rintro p q - - ⟨v, v0, hv⟩ ⟨w, w0, hw⟩
      exact ⟨v * w, by simp [v0, w0], by convert add_mem (Ideal.mul_mem_left _ w hv) (Ideal.mul_mem_left _ v hw) using 1; ring⟩
    · rintro p q - ⟨v, v0, hv⟩
      exact ⟨v, v0, by convert Ideal.mul_mem_left _ p hv using 1; simp; ring⟩

variable [DecidableEq ι] {e : ι ⊕ ι ≃ σ} {θ : K} {N : k} {f : Polynomial k}

theorem Gen.kernel (G : Gen θ 1 f) (i) {J : Ideal (MvPolynomial σ k)} (h : ∀ j, plane e f i j ∈ J) {g} (hg : sub e k θ g = 0) :
    ∃ n, X (e (.inl i)) ^ n * g ∈ J := by
  let P := Localization.Away (X (e (.inl i)) : MvPolynomial σ k)
  let π := (Ideal.Quotient.mkₐ k (J.map (algebraMap _ P))).comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) P)
  have p (g) : π g = 0 ↔ ∃ m ∈ Submonoid.powers (X (e (.inl i))), m * g ∈ J :=
    Ideal.Quotient.eq_zero_iff_mem.trans (IsLocalization.algebraMap_mem_map_algebraMap_iff ..)
  have q (g) : aeval (fun s => π (X s)) g = π g := by rw [← comp_aeval_apply, aeval_X_left_apply]
  obtain ⟨t, z, ht⟩ := of_plane e (f := f) (i := i) (z := fun s => π (X s)) ((IsLocalization.Away.algebraMap_isUnit (S := P) _).map (Ideal.Quotient.mk _))
    fun j => (q _).trans ((p _).2 ⟨1, one_mem _, by simpa using h j⟩)
  obtain ⟨φ, rfl⟩ := G.root (by simp) ht
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (p g).1 (by rw [← q, z, ← eval_sub, hg, eval₂_zero])
  exact ⟨n, hn⟩

theorem Cut.smooth [Fintype ι] [Fintype σ] (cut : Cut e θ N f S S') (G : Gen θ 1 f) (N0 : N ≠ 0) (sep : f.Separable) (b : ι ⊕ Fin c ≃ Fin c')
    (s : SmoothEquations S c) : SmoothEquations S' c' := by
  classical
  refine ⟨cut.homogeneous, fun z z0 hz => ?_⟩
  let L := AlgebraicClosure k
  have N1 : algebraMap k L N ≠ 0 := by simpa
  obtain ⟨φ, x, x0, rfl⟩ := cut.point G (by simp) z0 hz
  let := (φ : K →+* L).toAlgebra
  have : IsScalarTower k K L := .of_algHom φ
  have : IsAlgClosure K L := ⟨inferInstance, .tower_top (K := k) K⟩
  have hx : ∀ a ∈ S, aeval x a = 0 := (cut.iff N1 φ x0).1 hz
  have ev (g) : aeval x (sub e k θ g) = aeval (pt e x (φ θ)) g := eval_sub e φ θ x g
  obtain ⟨a, m, l, u⟩ := jacobian s x0 hx
  obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 x0
  choose g gm hg using fun r => cut.lift i (a r) (m r)
  have f0 := (G.ker f).2 dvd_rfl
  refine ⟨Sum.elim (Res.plane e f i) g ∘ b.symm, fun r => ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨r | r, rfl⟩ := b.surjective r <;> simp [cut.plane, gm]
  · refine (linearIndependent_equiv b).1 (Fintype.linearIndependent_iff.2 fun w hw => ?_)
    replace hw (s) : ∑ r, w r * aeval (pt e x (φ θ)) (pderiv s (Sum.elim (Res.plane e f i) g r)) = 0 := by simpa using congrFun hw s
    have d {B : Type} [CommRing B] [Algebra k B] (D : Derivation k B B) (y t) (χ : B →ₐ[k] L) (hy : ∀ j, χ (y j) = x j) (ht : χ t = φ θ) :
        ∑ r, w r * χ (D (aeval (pt e y t) (Sum.elim (Res.plane e f i) g r))) = 0 := by
      simp only [chain, map_sum, map_mul, map_pt, hy, ht, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hw, zero_mul, Finset.sum_const_zero]
    have w2 (r) : w (.inr r) = 0 := by
      refine Fintype.linearIndependent_iff.1 l (fun r => w (.inr r)) (funext fun j => ?_) r
      have := d ((pderiv j).restrictScalars k) X (C θ) ((aeval x).restrictScalars k) (by simp) (aeval_C ..)
      simp [sub_plane e f0, hg, hx _ (m _), mul_left_comm (w _), ← Finset.mul_sum, hi, N0] at this
      simpa using this
    have w1 : w (.inl i) = 0 := by
      have := d (Polynomial.derivative'.restrictScalars k) (fun j => .C (x j)) .X ((Polynomial.aeval (R := L) (φ θ)).restrictScalars k) (by simp [L]) (by simp)
      have n : Polynomial.aeval (φ θ) f = 0 := by rw [Polynomial.aeval_algHom_apply, f0, map_zero]
      simpa [w2, eval_plane, apply_ite, Polynomial.aeval_X_left_eq_map, n, hi, sep.aeval_derivative_ne_zero n] using this
    rintro (j | r)
    · by_cases h : j = i
      · exact h ▸ w1
      have := hw (e (.inr j))
      rw [Fintype.sum_sum_type, Finset.sum_eq_single j] at this
      · simpa [w2, Res.plane, h, Ne.symm h, hi] using this
      · intro j' _ h'
        by_cases h : j' = i <;> simp [*, Res.plane]
      · simp
    · exact w2 r
  · obtain ⟨v, v0, hv⟩ := u _ (cut.mem p hp)
    obtain ⟨y, hy⟩ := Ideal.mem_span_range_iff_exists_fun.1 hv
    choose l hl _ using G.lift e i
    have J (r) : Sum.elim (Res.plane e f i) g r ∈ Ideal.span (.range (Sum.elim (Res.plane e f i) g ∘ b.symm)) := Ideal.subset_span ⟨b r, by simp⟩
    obtain ⟨n, hn⟩ := G.kernel i (fun j => J (.inl j)) (g := l (C (algebraMap k K N) * X i ^ f.natDegree * v) * p - ∑ r, l (y r) * g r) (by
      simp only [map_sub, map_mul, map_sum, hl, hg, mul_assoc, ← hy, Finset.mul_sum, mul_left_comm (y _), sub_self])
    refine ⟨X (e (.inl i)) ^ n * l (C (algebraMap k K N) * X i ^ f.natDegree * v), by simp [← ev, hl, hi, N0, v0], ?_⟩
    convert add_mem hn (Ideal.mul_mem_left _ (X (e (.inl i)) ^ n) (sum_mem fun r (_ : r ∈ Finset.univ) => Ideal.mul_mem_left _ (l (y r)) (J (.inr r)))) using 1
    simp; ring

end GeneralLinearForms.Link.W.Res
