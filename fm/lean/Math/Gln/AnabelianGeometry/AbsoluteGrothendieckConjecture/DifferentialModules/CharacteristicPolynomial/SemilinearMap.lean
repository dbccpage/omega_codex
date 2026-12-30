import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.Basic

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}
variable {y : Point CC μ0 r} {σ : CC ≃+* CC} {v : CC}

def symmetrySemilinearMap (g : Sym y σ v) : (Fin r → y.Ψ) →+ (Fin r → y.Ψ) where
  toFun w := g.J.mulVec fun i => g.τ (w i)
  map_zero' := by
    have : (fun i => g.τ ((0 : Fin r → y.Ψ) i)) = 0 := by funext i; simp
    rw [this, Matrix.mulVec_zero]
  map_add' w w' := by
    have : (fun i => g.τ ((w + w') i)) = (fun i => g.τ (w i)) + fun i => g.τ (w' i) := by
      funext i; simp
    rw [this, Matrix.mulVec_add]

theorem symmetrySemilinearMap_apply (g : Sym y σ v) (w : Fin r → y.Ψ) : symmetrySemilinearMap g w = g.J.mulVec fun i => g.τ (w i) := rfl

theorem symmetrySemilinearMap_smul (g : Sym y σ v) (f : y.Ψ) (w : Fin r → y.Ψ) : symmetrySemilinearMap g (f • w) = g.τ f • symmetrySemilinearMap g w := by
  have : (fun i => g.τ ((f • w) i)) = g.τ f • fun i => g.τ (w i) := by funext i; simp
  rw [symmetrySemilinearMap_apply, symmetrySemilinearMap_apply, this, Matrix.mulVec_smul]

theorem g_csmul (g : Sym y σ v) (c : CC) (w : Fin r → y.Ψ) : symmetrySemilinearMap g (c • w) = σ c • symmetrySemilinearMap g w := by
  rw [← algebraMap_smul y.Ψ c w, symmetrySemilinearMap_smul, g.tau_algebraMap, algebraMap_smul]

theorem eq_zero_of_symmetry_mulVec_eq_zero (g : Sym y σ v) (u : Fin r → y.Ψ) (h : g.J.mulVec u = 0) : u = 0 := by
  have : (g.J⁻¹ * g.J).mulVec u = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rwa [Matrix.nonsing_inv_mul _ g.J_unit, Matrix.one_mulVec] at this

theorem eq_zero_of_symmetrySemilinearMap_eq_zero (g : Sym y σ v) (w : Fin r → y.Ψ) (h : symmetrySemilinearMap g w = 0) : w = 0 := by
  have h1 := eq_zero_of_symmetry_mulVec_eq_zero g _ h
  funext i
  have h2 : g.τ (w i) = 0 := congrFun h1 i
  exact (map_eq_zero g.τ).mp h2

theorem exists_norm_symmetrySemilinearMap_le (g : Sym y σ v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖symmetrySemilinearMap g w‖ ≤ C * ‖w‖ := by
  refine ⟨‖(fun i j => g.J i j : Fin r → Fin r → y.Ψ)‖, norm_nonneg _, fun w => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖∑ j, g.J i j * g.τ (w j)‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, g.τ_norm]
  refine mul_le_mul ?_ (norm_le_pi_norm w j) (norm_nonneg _) (norm_nonneg _)
  exact (norm_le_pi_norm (fun j => g.J i j) j).trans
    (norm_le_pi_norm (fun i j => g.J i j : Fin r → Fin r → y.Ψ) i)

theorem symmetrySemilinearMap_shifted_nabla (g : Sym y σ v) (hv : v ≠ 0) (x : CC) (w : Fin r → y.Ψ) :
    symmetrySemilinearMap g (y.sh x w) = v • y.sh (σ x / v) (symmetrySemilinearMap g w) := by
  have h : symmetrySemilinearMap g (y.na w) = v • y.na (symmetrySemilinearMap g w) := g.comm w
  simp only [Point.sh, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [map_sub, h, g_csmul, smul_sub, smul_smul, mul_div_cancel₀ _ hv]

theorem symmetrySemilinearMap_shifted_nabla_pow (g : Sym y σ v) (hv : v ≠ 0) (x : CC) (w : Fin r → y.Ψ) (k : ℕ) :
    symmetrySemilinearMap g ((y.sh x ^ k) w) = v ^ k • (y.sh (σ x / v) ^ k) (symmetrySemilinearMap g w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, symmetrySemilinearMap_shifted_nabla g hv, map_smul, smul_smul, pow_succ (y.sh _),
      Module.End.mul_apply, pow_succ]

theorem g_Gr (g : Sym y σ v) (hv : ‖v‖ = 1) (x : CC) (lam : ℝ) (w : Fin r → y.Ψ)
    (hw : w ∈ y.GrowthSpace₂ x lam) : symmetrySemilinearMap g w ∈ y.GrowthSpace₂ (σ x / v) lam := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨C, hC, hle⟩ := exists_norm_symmetrySemilinearMap_le g
  intro s hs
  obtain ⟨K, hK⟩ := hw s hs
  refine ⟨C * K, fun k => ?_⟩
  have h1 := hle ((y.sh x ^ k) w)
  rw [symmetrySemilinearMap_shifted_nabla_pow g hv0, norm_smul, norm_pow, hv, one_pow, one_mul] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (hK k) hC)

theorem linearIndependent_symmetry_image (g : Sym y σ v) {m : ℕ} (b : Fin m → Fin r → y.Ψ) (hb : LinearIndependent y.Ψ b) :
    LinearIndependent y.Ψ fun j => symmetrySemilinearMap g (b j) := by
  classical
  obtain ⟨L, hL⟩ := (Fintype.linearCombination y.Ψ b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hb.fintypeLinearCombination_injective)
  have hLb : ∀ j k, ∑ i, b j i * L (Pi.single i 1) k = (Pi.single j 1 : Fin m → y.Ψ) k := by
    intro j k
    have h1 : L (b j) = Pi.single j 1 := by
      have := LinearMap.congr_fun hL (Pi.single j 1)
      simpa using this
    rw [← h1]
    conv_rhs => rw [pi_eq_sum_univ' (b j)]
    simp
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h0 : ∑ j, c j • (fun i => g.τ (b j i)) = 0 := by
    apply eq_zero_of_symmetry_mulVec_eq_zero g
    rw [← hc, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, symmetrySemilinearMap_apply]
  have h1 : ∀ i, ∑ j, c j * g.τ (b j i) = 0 := fun i => by simpa using congrFun h0 i
  calc c k = ∑ j, c j * g.τ ((Pi.single j 1 : Fin m → y.Ψ) k) := by
        simp [Pi.single_apply, apply_ite g.τ]
    _ = ∑ i, (∑ j, c j * g.τ (b j i)) * g.τ (L (Pi.single i 1) k) := by
        simp only [← hLb, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [h1]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
