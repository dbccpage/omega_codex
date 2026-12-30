import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedPolynomialFunctions.AlgebraicIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension

namespace AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.UniformWeights AbsoluteGrothendieck.UniformWeights.Jet
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tw_ind : Ind_Cut p := fun _ _ _ φ h1 h2 P hP => tw_alg_indep φ h1 h2 P hP

abbrev tw_Pi (m : ℕ) : Subalgebra ℂ_[p] ((Fin m → ℂ_[p]) → ℂ_[p]) :=
  PolynomialFunctionAlgebra p fun (i : Fin m) (x : Fin m → ℂ_[p]) => x i

variable {p}

def tw_pt {V : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (v : V) : Fin m → ℂ_[p] := fun i => φ i v

theorem tw_pull {V W : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (S : Subalgebra ℂ_[p] (W → ℂ_[p])) (i : W → V)
    (T : ℂ_[p] →+* ℂ_[p]) (h : ∀ k, (fun w => T (φ k (i w))) ∈ S) (g : V → ℂ_[p])
    (hg : g ∈ PolynomialFunctionAlgebra p φ) : (fun w => T (g (i w))) ∈ S := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h k
  | algebraMap r => exact S.algebraMap_mem (T r)
  | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact S.add_mem hx hy
  | mul x y _ _ hx hy => simp only [Pi.mul_apply, map_mul]; exact S.mul_mem hx hy

theorem tw_lin {W : Type} {m : ℕ} (ψ : Fin m → W → ℂ_[p]) (k : Fin m) (a b : ℂ_[p]) :
    (fun w => a + b * ψ k w) ∈ PolynomialFunctionAlgebra p ψ :=
  (PolynomialFunctionAlgebra p ψ).add_mem ((PolynomialFunctionAlgebra p ψ).algebraMap_mem a)
    ((PolynomialFunctionAlgebra p ψ).smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) b)

theorem tw_aff {W : Type} {m : ℕ} (ψ : Fin m → W → ℂ_[p]) {Q : (Fin m → ℂ_[p]) → ℂ_[p]} (hQ : Q ∈ tw_Pi p m)
    (a : Fin m → ℂ_[p]) : (fun w => Q (a + tw_pt ψ w)) ∈ PolynomialFunctionAlgebra p ψ :=
  tw_pull _ _ (fun w => a + tw_pt ψ w) (RingHom.id _)
    (fun k => by simpa [tw_pt] using tw_lin ψ k (a k) 1) Q hQ

theorem tw_sh {m : ℕ} {Q : (Fin m → ℂ_[p]) → ℂ_[p]} (hQ : Q ∈ tw_Pi p m) (a : Fin m → ℂ_[p]) :
    (fun x => Q (a + x)) ∈ tw_Pi p m := tw_aff _ hQ a

theorem exists_polynomial_map_of_mem_polynomial_functions {V : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (g : V → ℂ_[p]) (hg : g ∈ PolynomialFunctionAlgebra p φ) :
    ∃ Q ∈ tw_Pi p m, ∀ v, g v = Q (tw_pt φ v) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact ⟨fun x => x k, Algebra.subset_adjoin ⟨k, rfl⟩, fun _ => rfl⟩
  | algebraMap r => exact ⟨_, (tw_Pi p m).algebraMap_mem r, fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, h1, h2⟩ := hx
    obtain ⟨R, h3, h4⟩ := hy
    exact ⟨Q + R, (tw_Pi p m).add_mem h1 h3, fun v => by simp [h2, h4]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Q, h1, h2⟩ := hx
    obtain ⟨R, h3, h4⟩ := hy
    exact ⟨Q * R, (tw_Pi p m).mul_mem h1 h3, fun v => by simp [h2, h4]⟩

theorem tw_line {m : ℕ} {Q : (Fin m → ℂ_[p]) → ℂ_[p]} (hQ : Q ∈ tw_Pi p m) (x : Fin m → ℂ_[p]) :
    ∃ q : Polynomial ℂ_[p], ∀ t : ℂ_[p], Q (t • x) = q.eval t := by
  induction hQ using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨Polynomial.X * Polynomial.C (x k), fun t => by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; rfl⟩
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q, h1⟩ := hx
    obtain ⟨r, h2⟩ := hy
    exact ⟨q + r, fun t => by simp [h1, h2]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨q, h1⟩ := hx
    obtain ⟨r, h2⟩ := hy
    exact ⟨q * r, fun t => by simp [h1, h2]⟩

theorem tw_dif_mem {V W : Type} [Group V] (S : Subalgebra ℂ_[p] (W → ℂ_[p])) (l : List V)
    (h : V → W → ℂ_[p]) (hh : ∀ z, h z ∈ S) : dif l h ∈ S := by
  induction l generalizing h with
  | nil => exact hh 1
  | cons v l ih => exact ih _ fun z => S.sub_mem (hh _) (hh _)

theorem tw_dif_fwd {V : Type} [Group V] (a : V) (j : ℕ) : ∀ (h : V → ℂ_[p]) (q : ℂ_[p] → ℂ_[p]) (c : ℂ_[p]),
    (∀ n : ℕ, h (a ^ n) = q (c + n)) → dif (List.replicate j a) h = (fwdDiff 1)^[j] q c := by
  induction j with
  | zero => intro h q c e; simpa [dif] using e 0
  | succ j ih =>
    intro h q c e
    rw [List.replicate_succ, Function.iterate_succ_apply]
    refine ih _ _ c fun n => ?_
    rw [← pow_succ', e, e, fwdDiff]
    push_cast
    rw [add_assoc]

theorem tw_deg (q : Polynomial ℂ_[p]) (j : ℕ) (h : ∀ n : ℕ, (fwdDiff 1)^[j] q.eval (n : ℂ_[p]) = 0) :
    q.degree < j := by
  by_contra hd
  have h0 : q ≠ 0 := by rintro rfl; exact hd (by simp)
  have hj : j ≤ q.natDegree := by
    rw [Polynomial.degree_eq_natDegree h0] at hd
    exact_mod_cast not_lt.1 hd
  have e1 := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial q) 0
  have e2 := tw_dif_fwd (1 : Multiplicative ℤ) (q.natDegree - j) (fun _ => 0) ((fwdDiff 1)^[j] q.eval) 0
    fun n => by rw [zero_add, h]
  rw [dif_fun_zero₂, ← Function.iterate_add_apply, Nat.sub_add_cancel hj, e1] at e2
  have e3 : q.leadingCoeff * (q.natDegree.factorial : ℂ_[p]) = 0 := by simpa using e2.symm
  rcases mul_eq_zero.1 e3 with e | e
  · exact h0 (Polynomial.leadingCoeff_eq_zero.1 e)
  · exact (Nat.factorial_ne_zero _) (by exact_mod_cast e)

section
variable {V : Type} [Group V] {m : ℕ} {φ : Fin m → V → ℂ_[p]}

theorem tw_F_mul (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (u v : V) :
    tw_pt φ (u * v) = tw_pt φ u + tw_pt φ v := funext fun i => hφ i u v

theorem tw_F_pow (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (u : V) (n : ℕ) :
    tw_pt φ (u ^ n) = (n : ℂ_[p]) • tw_pt φ u := funext fun i => AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_hom_pow (hφ i) u n

theorem tw_eq (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (hli : LinearIndependent ℂ_[p] φ)
    {Q R : (Fin m → ℂ_[p]) → ℂ_[p]} (hQ : Q ∈ tw_Pi p m) (hR : R ∈ tw_Pi p m)
    (h : ∀ v, Q (tw_pt φ v) = R (tw_pt φ v)) (x : Fin m → ℂ_[p]) : Q x = R x := by
  have hD := (tw_Pi p m).sub_mem hQ hR
  rw [tw_Pi, PolynomialFunctionAlgebra, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hD
  obtain ⟨P, hP⟩ := hD
  have h0 : P = 0 := tw_alg_indep φ hφ hli P fun v => by
    have := congrFun hP (tw_pt φ v)
    rw [tw_eval_aeval, Pi.sub_apply, h, sub_self] at this
    exact this
  have := congrFun hP x
  rw [h0, map_zero] at this
  exact sub_eq_zero.1 this.symm

theorem tw_top (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (hli : LinearIndependent ℂ_[p] φ) :
    Submodule.span ℂ_[p] (Set.range (tw_pt φ)) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  have hf : (f : (Fin m → ℂ_[p]) → ℂ_[p]) ∈ tw_Pi p m := by
    have e : (f : (Fin m → ℂ_[p]) → ℂ_[p]) =
        ∑ i, fun x : Fin m → ℂ_[p] => 0 + f (fun j => if i = j then 1 else 0) * x i := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [zero_add, smul_eq_mul, mul_comm]
    rw [e]
    exact Subalgebra.sum_mem _ fun i _ => tw_lin _ i _ _
  exact hf0 (LinearMap.ext fun x => tw_eq hφ hli hf (tw_Pi p m).zero_mem
    (fun v => hle (Submodule.subset_span ⟨v, rfl⟩)) x)
end

end
end AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
