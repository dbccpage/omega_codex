import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.OneParameterConjugacy.Deviation

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module Submodule ProPGrothendieck.VirtuallySolubleAction
open IsNilpotent (exp exp_eq_sum exp_add_of_commute map_exp exp_neg_mul_exp_self)
variable {p : ℕ} [hp : Fact p.Prime]
theorem in_t2 (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] [TopologicalSpace M] [IsModuleTopology ℚ_[p] M] : T2Space M :=
  .of_injective_continuous (finBasis ℚ_[p] M).equivFun.injective (IsModuleTopology.continuous_of_linearMap (finBasis ℚ_[p] M).equivFun.toLinearMap)
section
variable {M : Type} [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] [TopologicalSpace M] [IsModuleTopology ℚ_[p] M]
theorem tendsto_of_forall_dual_tendsto {s : ℕ → M} {x : M} (h : ∀ g : Dual ℚ_[p] M, Tendsto (fun n => g (s n)) atTop (𝓝 (g x))) : Tendsto s atTop (𝓝 x) := by
  have := IsModuleTopology.topologicalAddGroup ℚ_[p] M
  let e := (finBasis ℚ_[p] M).equivFun
  simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using (e.symm.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
    (show Tendsto (fun n => e (s n)) atTop (𝓝 (e x)) from tendsto_pi_nhds.2 fun i => h ((finBasis ℚ_[p] M).coord i))
theorem tendsto_end_of_tendsto_on_span [TopologicalSpace (End ℚ_[p] M)] [IsModuleTopology ℚ_[p] (End ℚ_[p] M)] {I : Type} {v : I → M} (sp : ⊤ ≤ span ℚ_[p] (Set.range v)) {s : ℕ → End ℚ_[p] M} {x : End ℚ_[p] M}
    (h : ∀ i, Tendsto (fun n => s n (v i)) atTop (𝓝 (x (v i)))) : Tendsto s atTop (𝓝 x) := by
  have := IsModuleTopology.topologicalAddGroup ℚ_[p] M
  have := IsModuleTopology.topologicalAddGroup ℚ_[p] (End ℚ_[p] M)
  have := in_t2 p M
  let e := (finBasis ℚ_[p] M).constr (M' := M) ℚ_[p]
  have k : ∀ b ∈ span ℚ_[p] (Set.range v), Tendsto (fun n => s n b) atTop (𝓝 (x b)) := fun b m => by
    induction m using span_induction with
    | mem _ m => exact m.elim fun i e => e ▸ h i
    | zero => simp
    | add _ _ _ _ a b => simpa only [map_add] using a.add b
    | smul t _ _ a => simpa only [map_smul] using a.const_smul t
  simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using (e.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
    (show Tendsto (fun n => e.symm (s n)) atTop (𝓝 (e.symm x)) from tendsto_pi_nhds.2 fun i => k _ (sp trivial))
end
variable (p) in
def inL {E : Type} [Ring E] [Algebra ℚ_[p] E] [TopologicalSpace E] (u D : E) : Prop := Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (u ^ p ^ k - 1)) atTop (𝓝 D)
theorem in_p0 : Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
section
variable {E : Type} [Ring E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [TopologicalSpace E] [IsModuleTopology ℚ_[p] E] {u X D : E}
theorem in_log (h : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1)) : ∃ D, inL p u D := by
  have := IsModuleTopology.topologicalAddGroup ℚ_[p] E
  let b := finBasis ℚ_[p] E
  let M := SenTheoryCharts.Mx (Fin (finrank ℚ_[p] E)) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix _ _ ℚ_[p]))
  let Φ := Algebra.leftMulMatrix b
  obtain ⟨A, hA⟩ : ∃ A : M, MarkedExtensions₂.B.laL p (M := M) (Φ u) A := exists_log_of_tendsto_pow_one (by
    have := ((IsModuleTopology.continuous_of_linearMap Φ.toLinearMap).tendsto _).comp h
    rw [AlgHom.toLinearMap_apply, map_one] at this
    exact this.congr fun i => map_pow Φ u _)
  let π := LinearMap.applyₗ (1 : E) ∘ₗ (Matrix.toLin b b).toLinearMap
  have k : ∀ x, π (Φ x) = x := fun x => by simp [π, Φ, Algebra.leftMulMatrix_apply]
  refine ⟨π A, ((π.continuous_of_finiteDimensional.tendsto _).comp hA).congr fun i => .trans ?_ (k _)⟩
  rw [map_smul Φ, map_sub, map_one, map_pow]; rfl
theorem eq_of_commute_of_isNilpotent_sub_of_log_eq (c : Commute u X) (n : IsNilpotent (u - X)) (a : inL p u D) (b : inL p X D) : u = X := by
  have := IsModuleTopology.isTopologicalRing ℚ_[p] E
  have := in_t2 p E
  have p0 : ∀ k : ℕ, (p : ℚ_[p]) ^ k ≠ 0 := fun k => pow_ne_zero _ padic_natCast_prime_ne_zero₂
  obtain ⟨T, rfl⟩ : ∃ T, u = X + T := ⟨u - X, by simp⟩
  rw [add_sub_cancel_left] at n
  replace c : Commute X T := by simpa using c.symm.sub_right (Commute.refl X)
  have bi : ∀ m : ℕ, ∃ r, (X + T) ^ m * X = X ^ m * X + m • (T * X ^ m) + T * T * r := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨r, e⟩ := ih
      refine ⟨m • X ^ m + r * (X + T), ?_⟩
      rw [pow_succ, mul_assoc, ((Commute.refl X).add_left c.symm).eq, ← mul_assoc, e, pow_succ, add_smul, one_smul]
      have := (c.pow_left m).eq
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, c.eq, this]
      simp only [← mul_assoc, this]; abel
  have x1 : Tendsto (fun k : ℕ => X ^ p ^ k) atTop (𝓝 1) := by simpa only [smul_inv_smul₀ (p0 _), sub_add_cancel, zero_smul, zero_add] using ((in_p0 (p := p)).smul b).add_const 1
  suffices T = 0 by simp [this]
  obtain ⟨j, e⟩ := n
  induction j with
  | zero => rw [← mul_one T, ← pow_zero T, e, mul_zero]
  | succ j ih =>
    rcases j with _ | j
    · simpa using e
    refine ih (tendsto_nhds_unique (by simpa only [mul_one] using x1.const_mul (T ^ (j + 1))) ?_)
    have := ((a.sub b).mul_const X).const_mul (T ^ j)
    rw [sub_self, zero_mul, mul_zero] at this
    refine this.congr fun k => ?_
    obtain ⟨r, q⟩ := bi (p ^ k)
    rw [← smul_sub, sub_sub_sub_cancel_right, smul_mul_assoc, sub_mul, q, add_assoc, add_sub_cancel_left, mul_smul_comm, mul_add, ← mul_assoc _ (T * T), ← mul_assoc _ T T, ← pow_succ, ← pow_succ, e, zero_mul, add_zero,
      ← Nat.cast_smul_eq_nsmul ℚ_[p], mul_smul_comm, Nat.cast_pow, inv_smul_smul₀ (p0 k), ← mul_assoc, ← pow_succ]
omit [FiniteDimensional ℚ_[p] E] in
theorem in_exp [Module ℚ E] (n : IsNilpotent D) : inL p (exp D) D := by
  have := IsModuleTopology.topologicalAddGroup ℚ_[p] E
  have pw : ∀ m : ℕ, exp D ^ m = exp (m • D) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, succ_nsmul, exp_add_of_commute ((Commute.refl D).smul_left m) (n.smul m) n]
  obtain ⟨j, e⟩ := n
  have := (tendsto_finsetSum (Finset.range j) fun i _ => (((in_p0 (p := p)).pow (i + 1)).const_mul (((i + 2).factorial : ℚ)⁻¹ : ℚ_[p])).smul_const (D ^ (i + 2))).add_const D
  simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_smul, Finset.sum_const_zero, zero_add] at this
  refine this.congr fun k => ?_
  rw [pw, exp_eq_sum (k := j + 2) (by rw [smul_pow, pow_add D, e, zero_mul, smul_zero]), Finset.sum_range_succ', Finset.sum_range_succ', eq_inv_smul_iff₀ (pow_ne_zero _ padic_natCast_prime_ne_zero₂), smul_add, Finset.smul_sum]
  simp only [smul_pow, ← Nat.cast_smul_eq_nsmul ℚ_[p], fun (q : ℚ) (x : E) => show q • x = (q : ℚ_[p]) • x from ratCast_smul_eq ℚ ℚ_[p] q x, smul_smul]
  simp [pow_succ', mul_left_comm]
end
theorem in_ad {B : Type} [Ring B] [Algebra ℚ_[p] B] [FiniteDimensional ℚ_[p] B] [TopologicalSpace (End ℚ_[p] B)] [IsModuleTopology ℚ_[p] (End ℚ_[p] B)] {N : Submodule ℚ_[p] B} (nn : N * N ≤ N) (tp : 1 ⊔ N = ⊤) {c : ℕ} (hc : N ^ c = ⊥)
    (κ : B →ₐ[ℚ_[p]] B) (h : ∀ y ∈ N, κ y - y ∈ N * N) {β : B} (m : β ∈ N) (l : inL p κ.toLinearMap (LinearMap.mulLeft ℚ_[p] β - LinearMap.mulRight ℚ_[p] β)) : ∃ u, u - 1 ∈ N ∧ ∀ a, u * κ a = a * u := by
  let _ : Module ℚ B := Module.compHom B (algebraMap ℚ ℚ_[p])
  let _ : Module ℚ (End ℚ_[p] B) := Module.compHom _ (algebraMap ℚ ℚ_[p])
  have := IsModuleTopology.isTopologicalRing ℚ_[p] (End ℚ_[p] B)
  have := in_t2 p (End ℚ_[p] B)
  have nb : β ^ c = 0 := hc.le (pow_mem_pow N m c)
  have nb' : (-β) ^ c = 0 := by rw [neg_pow, nb, mul_zero]
  have nL : IsNilpotent (LinearMap.mulLeft ℚ_[p] β) := ⟨c, by rw [LinearMap.pow_mulLeft, nb, LinearMap.mulLeft_zero_eq_zero]⟩
  have nR : LinearMap.mulRight ℚ_[p] (-β) ^ c = 0 := by rw [LinearMap.pow_mulRight, nb', LinearMap.mulRight_zero_eq_zero]
  have cm := LinearMap.commute_mulLeft_right (R := ℚ_[p]) β (-β)
  rw [show LinearMap.mulLeft ℚ_[p] β - LinearMap.mulRight ℚ_[p] β = LinearMap.mulLeft ℚ_[p] β + LinearMap.mulRight ℚ_[p] (-β) from LinearMap.ext fun a => by simp [sub_eq_add_neg]] at l
  have nD := cm.isNilpotent_add nL ⟨c, nR⟩
  have k1 : ∀ j, ∀ y ∈ N ^ (j + 1), κ y - y ∈ N ^ (j + 2) := fun j => by
    induction j with
    | zero => exact fun y o => (sq N).ge (h y ((pow_one N).le o))
    | succ j ih =>
      refine fun y o => Submodule.mul_induction_on ((pow_succ N _).le o) (fun a s b t => ?_) fun a b s t => by rw [map_add, add_sub_add_comm]; exact add_mem s t
      rw [show κ (a * b) - a * b = (κ a - a) * (κ b - b + b) + a * (κ b - b) by rw [map_mul]; noncomm_ring]
      exact add_mem ((pow_succ N _).ge (mul_mem_mul (ih a s) (add_mem (nn (h b t)) t))) ((pow_add N (j + 1) 2).ge (mul_mem_mul s ((sq N).ge (h b t))))
  have k2 : ∀ j y, ((κ.toLinearMap - 1) ^ (j + 1)) y ∈ N ^ (j + 1) := fun j y => by
    induction j with
    | zero =>
      obtain ⟨_, a, b, s, rfl⟩ := mem_sup.1 (tp.ge (mem_top (x := y)))
      obtain ⟨a, rfl⟩ := mem_one.1 a
      simpa using nn (h b s)
    | succ j ih => rw [pow_succ' (κ.toLinearMap - 1)]; exact k1 j _ ih
  have c1 : Commute κ.toLinearMap (LinearMap.mulLeft ℚ_[p] β + LinearMap.mulRight ℚ_[p] (-β)) :=
    tendsto_nhds_unique (l.const_mul _) ((l.mul_const _).congr fun k => ((((Commute.refl _).pow_left _).sub_left (Commute.one_left _)).smul_left _).eq)
  have c2 : Commute κ.toLinearMap (exp (LinearMap.mulLeft ℚ_[p] β + LinearMap.mulRight ℚ_[p] (-β))) := Commute.sum_right _ _ _ fun i _ => (c1.pow_right i).smul_right (algebraMap ℚ ℚ_[p] _)
  have := eq_of_commute_of_isNilpotent_sub_of_log_eq c2 (by
    rw [← sub_sub_sub_cancel_right _ _ 1]
    exact ((c2.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).isNilpotent_sub ⟨c + 1, LinearMap.ext fun y => by simpa [pow_succ N, hc] using k2 c y⟩ nD.isNilpotent_exp_sub_one) l (in_exp nD)
  rw [exp_add_of_commute cm nL ⟨c, nR⟩, show exp (LinearMap.mulLeft ℚ_[p] β) = LinearMap.mulLeft ℚ_[p] (exp β) from (map_exp ⟨c, nb⟩ (Algebra.lmul ℚ_[p] B)).symm] at this
  have r : ∀ a, exp (LinearMap.mulRight ℚ_[p] (-β)) a = a * exp (-β) := fun a => by
    rw [exp_eq_sum nR, exp_eq_sum nb', LinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.pow_mulRight]; exact (mul_smul_comm (algebraMap ℚ ℚ_[p] _) _ _).symm
  refine ⟨exp (-β), ?_, fun a => ?_⟩
  · rw [exp_eq_sum (k := c + 1) (by rw [pow_succ, nb', zero_mul]), Finset.sum_range_succ']
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    exact sum_mem fun i _ => N.smul_mem (algebraMap ℚ ℚ_[p] _) ((pow_one N).le (submodule_pow_le_pow_of_mul_le nn one_ne_zero i.succ_pos (pow_mem_pow N (neg_mem m) _)))
  rw [show κ a = _ from LinearMap.congr_fun this a, End.mul_apply, r, LinearMap.mulLeft_apply, ← mul_assoc, exp_neg_mul_exp_self ⟨c, nb⟩, one_mul]
end ProPGrothendieck.SO.F
