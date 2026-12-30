import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.SeriesBoundedBelow

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P Matrix
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (κ : k) (w : Ω) {r m : ℕ}
def tensorPowerEntry (g : Matrix (Fin r) (Fin r) (Polynomial k)) (I J : Fin m → Fin r) : Polynomial k := ∏ a, g (I a) (J a)
theorem tensorPowerEntry_mul_eq_ite {g h : Matrix (Fin r) (Fin r) (Polynomial k)} (gh : g * h = 1) (I K : Fin m → Fin r) : ∑ J, tensorPowerEntry g I J * tensorPowerEntry h J K = if I = K then 1 else 0 := by
  have q (a : Fin m) : ∑ c, g (I a) c * h c (K a) = if I a = K a then 1 else 0 := by rw [← Matrix.mul_apply, gh, Matrix.one_apply]
  simp only [tensorPowerEntry, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ]
  refine (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin r))) (fun a c => g (I a) c * h c (K a))).symm.trans ?_
  simp only [q]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]
theorem prod_erase_mul_eq_tensorPowerEntry_update (g : Matrix (Fin r) (Fin r) (Polynomial k)) (I J : Fin m → Fin r) (a : Fin m) (b : Fin r) : (∏ a' ∈ Finset.univ.erase a, g (I a') (J a')) * g b (J a) = tensorPowerEntry g (Function.update I a b) J := by
  rw [tensorPowerEntry, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a), Function.update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun a' ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)])
theorem derivative_tensorPowerEntry {β g : Matrix (Fin r) (Fin r) (Polynomial k)} {c : Fin r → k} (e : g.map Polynomial.derivative + β * g = g * diagonal (Polynomial.C ∘ c)) (I J : Fin m → Fin r) :
    Polynomial.derivative (tensorPowerEntry g I J) = tensorPowerEntry g I J * Polynomial.C (∑ a, c (J a)) - ∑ a, ∑ b, β (I a) b * tensorPowerEntry g (Function.update I a b) J := by
  have e' (x y : Fin r) : Polynomial.derivative (g x y) = g x y * Polynomial.C (c y) - ∑ b, β x b * g b y := by
    have := congrFun (congrFun e x) y
    rw [Matrix.add_apply, map_apply, Matrix.mul_apply, mul_diagonal] at this
    exact eq_sub_of_add_eq this
  rw [tensorPowerEntry, Polynomial.derivative_prod_finset, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e', mul_sub, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ a), Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => by rw [← prod_erase_mul_eq_tensorPowerEntry_update, mul_left_comm])
local notation "𝔞" => Polynomial.aeval (scaledShift κ w)
theorem sum_tensorPowerEntry_inverse {g h : Matrix (Fin r) (Fin r) (Polynomial k)} (gh : g * h = 1) (V : (Fin m → Fin r) → k → Polynomial Ω) (I : Fin m → Fin r) : ∑ J, 𝔞 (tensorPowerEntry g I J) (∑ K, 𝔞 (tensorPowerEntry h J K) (V K)) = V I := by
  simp only [map_sum, ← Module.End.mul_apply, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← LinearMap.sum_apply, ← map_sum, tensorPowerEntry_mul_eq_ite gh]
  rw [Finset.sum_eq_single I (fun K _ n => by rw [if_neg n.symm, map_zero, LinearMap.zero_apply]) (fun n => absurd (Finset.mem_univ I) n), if_pos rfl, map_one, Module.End.one_apply]
theorem gauge_solution_supported_on_multiples {β g h : Matrix (Fin r) (Fin r) (Polynomial k)} {c : Fin r → k} (gh : g * h = 1) (hg : h * g = 1) (e : g.map Polynomial.derivative + β * g = g * diagonal (Polynomial.C ∘ c))
    (γ γ' : (Fin m → Fin r) → k) (hγ : ∀ I J, tensorPowerEntry g I J ≠ 0 → γ I = γ' J) (x : (Fin m → Fin r) → k → Polynomial Ω) (xb : ∀ I, x I ∈ mgB Ω κ)
    (sys : ∀ I, mgH (x I) = κ • ∑ a, ∑ b, 𝔞 (Polynomial.X * β (I a) b) (x (Function.update I a b)) + γ I • (scaledShift κ w ^ 2) (x I)) (I : Fin m → Fin r) : x I ∈ mgS Ω κ := by
  obtain ⟨U, hU⟩ : ∃ U : (Fin m → Fin r) → k → Polynomial Ω, ∀ J, U J = ∑ I, 𝔞 (tensorPowerEntry h J I) (x I) := ⟨_, fun _ => rfl⟩
  have xU (I) : ∑ J, 𝔞 (tensorPowerEntry g I J) (U J) = x I := by
    simp only [hU]
    exact sum_tensorPowerEntry_inverse κ w gh x I
  have UB (J) : U J ∈ mgB Ω κ := hU J ▸ sum_mem fun I _ => aeval_scaledShift_mem κ w _ (fun _ => scaledShift_mem_boundedBelow κ w) _ (xb I)
  obtain ⟨V, hV⟩ : ∃ V : (Fin m → Fin r) → k → Polynomial Ω, ∀ J, V J = mgH (U J) - (κ * ∑ a, c (J a)) • scaledShift κ w (U J) - γ' J • (scaledShift κ w ^ 2) (U J) := ⟨_, fun _ => rfl⟩
  have s1 (I) : ∑ J, 𝔞 (tensorPowerEntry g I J) (mgH (U J)) = mgH (x I) + κ • ∑ J, 𝔞 (Polynomial.X * Polynomial.derivative (tensorPowerEntry g I J)) (U J) := by
    rw [← xU I, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun J _ => by rw [aeval_scaledShift_commutation, sub_add_cancel]
  have s2 (I) : ∑ J, 𝔞 (Polynomial.X * Polynomial.derivative (tensorPowerEntry g I J)) (U J) = ∑ J, 𝔞 (tensorPowerEntry g I J) ((∑ a, c (J a)) • scaledShift κ w (U J)) - ∑ a, ∑ b, 𝔞 (Polynomial.X * β (I a) b) (x (Function.update I a b)) := by
    have t (J) : 𝔞 (Polynomial.X * Polynomial.derivative (tensorPowerEntry g I J)) (U J) = 𝔞 (tensorPowerEntry g I J) ((∑ a, c (J a)) • scaledShift κ w (U J)) - ∑ a, ∑ b, 𝔞 (Polynomial.X * β (I a) b) (𝔞 (tensorPowerEntry g (Function.update I a b) J) (U J)) := by
      rw [derivative_tensorPowerEntry e, mul_sub, map_sub, LinearMap.sub_apply]
      congr 1
      · rw [show Polynomial.X * (tensorPowerEntry g I J * Polynomial.C (∑ a, c (J a))) = tensorPowerEntry g I J * (Polynomial.C (∑ a, c (J a)) * Polynomial.X) by ring, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply]
      · rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, map_mul, Module.End.mul_apply]
    simp only [t, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← map_sum, xU]
  have s3 (I) : γ I • (scaledShift κ w ^ 2) (x I) = ∑ J, 𝔞 (tensorPowerEntry g I J) (γ' J • (scaledShift κ w ^ 2) (U J)) := by
    rw [← xU I, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases z : tensorPowerEntry g I J = 0
    · simp [z]
    · rw [hγ I J z, map_smul, show scaledShift κ w ^ 2 = 𝔞 ((Polynomial.X : Polynomial k) ^ 2) by rw [map_pow, Polynomial.aeval_X], ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  have z (I) : ∑ J, 𝔞 (tensorPowerEntry g I J) (V J) = 0 := by
    simp only [hV, map_sub, Finset.sum_sub_distrib]
    rw [s1, s2, sys, ← s3]
    simp only [mul_smul, map_smul, smul_sub, Finset.smul_sum]
    abel
  have V0 (J) : V J = 0 := by
    rw [← sum_tensorPowerEntry_inverse κ w hg V J]
    simp only [z, map_zero, Finset.sum_const_zero]
  have US (J) : U J ∈ mgS Ω κ := fun ξ hξ => ⟨0, by
    have q := sub_eq_zero.1 ((sub_sub _ _ _).symm.trans ((hV J).symm.trans (V0 J)))
    rw [eq_zero_of_scalar_shift_equation κ (UB J) (p₁ := algebraMap k Ω (κ * ∑ a, c (J a)) * w) (p₂ := algebraMap k Ω (γ' J) * w ^ 2) (fun ξ => by
      have := congrFun q ξ
      rw [mgH_apply_eq_smul_add_derivative, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, scaledShift_apply, scaledShift_pow_apply] at this
      rw [this, mul_smul (algebraMap k Ω _) w, mul_smul (algebraMap k Ω _) (w ^ 2), algebraMap_smul, algebraMap_smul, Nat.cast_ofNat]) hξ]
    simp⟩
  rw [← xU I]
  exact sum_mem fun J _ => aeval_scaledShift_mem κ w _ (fun _ => scaledShift_mem_stable_space κ w) _ (US J)
end ProPGrothendieck.SO.A.U
