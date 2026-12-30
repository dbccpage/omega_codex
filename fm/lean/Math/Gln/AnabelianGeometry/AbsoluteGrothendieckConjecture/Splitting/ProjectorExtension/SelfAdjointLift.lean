import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.ExtensionToChains

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p}

local notation "LA" => padicIntMvPowerSeries p A.h

theorem ex_b_single (v : A.P) (j : Fin A.R) : A.b v (Pi.single j (1 : LA)) = (A.B *ᵥ v) j := by
  simp only [ChainFormData.b, dotProduct]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_apply, hl, ap_inv_zero]) (by simp)]
  simp [ap_inv_one]

theorem ex_b_nondeg (hA : A.Ok) {v : A.P} (hv : ∀ t, A.b v t = 0) : v = 0 := by
  have h1 : A.B *ᵥ v = 0 := funext fun j => by rw [← ex_b_single, hv]; rfl
  have := congrArg (fun x => A.B⁻¹ *ᵥ x) h1
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.2.1] using this

theorem ex_adj (hA : A.Ok) (Φ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) :
    ∃ Ψ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P, ∀ y t, A.b (Ψ y) t = A.b y (Φ t) := by
  let M : Matrix (Fin A.R) (Fin A.R) LA := LinearMap.toMatrix' Φ
  have hM : ∀ t, Φ t = M *ᵥ t := fun t => (LinearMap.toMatrix'_mulVec Φ t).symm
  refine ⟨Matrix.toLin' (A.B⁻¹ * ((M.map (inv p A.h))ᵀ * A.B)), fun y t => ?_⟩
  have h1 : (fun j => inv p A.h ((M *ᵥ t) j)) = M.map (inv p A.h) *ᵥ fun j => inv p A.h (t j) := by
    funext j
    simp only [mulVec, dotProduct, Matrix.map_apply, ← inversionAlgHom_apply, map_sum, map_mul]
  simp only [ChainFormData.b, Matrix.toLin'_apply, hM, h1]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA.2.1, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem ex_lift (hA : A.Ok) (h3 : 3 ≤ A.h) (Φ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) (hd : ∀ y, A.d (Φ y) = 0)
    (hρ : A.Nil (Φ A.ρ)) (hsa : ∀ y t, A.d y = 0 → A.d t = 0 → A.b (Φ y) t = A.b y (Φ t)) :
    ∃ F : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P, (∀ y, A.d (F y) = 0) ∧ F A.ρ = 0 ∧ (∀ y z, A.b (F y) z = A.b y (F z)) ∧
      (∀ y, A.Nil (F y - Φ (Φ y))) ∧ ∀ y, A.Nil (Φ y) → F y = 0 := by
  obtain ⟨Ψ, hΨ⟩ := ex_adj hA Φ
  have h0 : Ψ A.ρ = 0 := ex_b_nondeg hA fun t => by rw [hΨ, hA.2.2.1, hd, ap_inv_zero]
  have hZ : ∀ x, A.d x = 0 → A.d (Ψ x) = 0 := by
    intro x hx
    obtain ⟨e, he⟩ := hρ
    have := hΨ x A.ρ
    rw [he, ap_b_smul_right, hA.2.2.2.1, hA.2.2.2.1, hx] at this
    linear_combination -this
  have hN : ∀ y, A.Nil (Φ y) → Ψ (Φ y) = 0 := by
    rintro y ⟨e, he⟩
    rw [he, map_smul, h0, smul_zero]
  refine ⟨Ψ ∘ₗ Φ, fun y => hZ _ (hd y), hN _ hρ, fun y z => ?_, fun y => ?_, hN⟩
  · show A.b (Ψ (Φ y)) z = A.b y (Ψ (Φ z))
    have h1 := hA.2.2.2.2.1 y (Ψ (Φ z))
    have h2 := hA.2.2.2.2.1 (Φ y) (Φ z)
    rw [hZ _ (hd z), ap_inv_zero, hΨ] at h1
    rw [hd y] at h2
    rw [hΨ]
    linear_combination h2 - h1
  · refine (ex_Kos p A hA h3).2.2.1 _ fun w hw => ?_
    show A.b (Ψ (Φ y) - Φ (Φ y)) w = 0
    rw [ex_b_sub, hΨ, hsa _ _ (hd y) hw, sub_self]

theorem b_eq_zero_of_mem_orthogonal_of_mem_saturation {n z : A.P} (hn : n ∈ orthogonalOfJ A) (hz : z ∈ saturationOfJ A) : A.b n z = 0 := by
  obtain ⟨a, ha, hz⟩ := hz
  have := hn _ hz
  rw [ap_b_smul_right] at this
  exact (mul_eq_zero.1 this).resolve_left fun e => ha (ap_inv_eq_zero.1 e)

theorem ex_q_ne (c : ℕ) : (p : LA) ^ c ≠ 0 := by
  refine pow_ne_zero _ fun e => ?_
  have := congrArg constantCoeff e
  rw [map_natCast, map_zero] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)

theorem ex_inv_q (c : ℕ) : inv p A.h ((p : LA) ^ c) = (p : LA) ^ c := by
  rw [← inversionAlgHom_apply, map_pow, map_natCast]

theorem ex_b_sub_right (v w w' : A.P) : A.b v (w - w') = A.b v w - A.b v w' := by
  simp [ChainFormData.b, dotProduct, ap_inv_sub, sub_mul, Finset.sum_sub_distrib]

theorem ex_Rel_sa (hA : A.Ok) {c : ℕ} {y z y' z' : A.P} (hy' : A.d y' = 0)
    (h : ex_Rel A c y z) (h' : ex_Rel A c y' z') : A.b z y' = A.b y z' := by
  have h1 := b_eq_zero_of_mem_orthogonal_of_mem_saturation h.2 h'.1
  have h2 := b_eq_zero_of_mem_orthogonal_of_mem_saturation h'.2 h.1
  have h3 := hA.2.2.2.2.1 z ((p : LA) ^ c • y' - z')
  rw [h2, ap_inv_zero, d_eq_zero_of_mem_saturationOfJ hA h.1, ex_b_sub_right, ap_b_smul_right, ex_inv_q] at h3
  rw [ex_b_sub, ex_b_smul] at h1
  apply mul_left_cancel₀ (ex_q_ne (A := A) c)
  linear_combination h3 - h1

theorem ex_pos (hA : A.Ok) (h4 : 4 ≤ A.h) (hrk : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1) {c r : ℕ}
    (hJ : Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1) (Φ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) (hd : ∀ y, A.d (Φ y) = 0)
    (hR : ∀ y, A.d y = 0 → ex_Rel A c y (Φ y)) : A.Spl r := by
  have h3 : 3 ≤ A.h := by omega
  have hK : ∀ z ∈ saturationOfJ A, ∃ e : LA, Φ z = (p : LA) ^ c • z + e • A.ρ := by
    intro z hz
    obtain ⟨e, he⟩ := sub_eq_smul_rho_of_rel hA h3 hrk (hR z (d_eq_zero_of_mem_saturationOfJ hA hz)) (rel_pow_smul_of_mem_saturationOfJ hz c)
    exact ⟨e, by rw [← he]; abel⟩
  have hρ : A.Nil (Φ A.ρ) := by
    obtain ⟨e, he⟩ := hK _ (rho_mem_saturationOfJ hA)
    exact ⟨_, by rw [he, ← add_smul]⟩
  obtain ⟨F, hFd, hFρ, hFs, hFΦ, hF0⟩ := ex_lift hA h3 Φ hd hρ
    (fun y t hy ht => ex_Rel_sa hA ht (hR y hy) (hR t ht))
  have hFK : ∀ y, F y ∈ saturationOfJ A := by
    intro y
    obtain ⟨e, he⟩ := hFΦ y
    have : F y = Φ (Φ y) + e • A.ρ := by rw [← he]; abel
    rw [this]
    exact add_mem (hR _ (hd y)).1 (Submodule.smul_mem _ _ (rho_mem_saturationOfJ hA))
  have hFq : ∀ z ∈ saturationOfJ A, ∃ e : LA, F z = (p : LA) ^ (2 * c) • z + e • A.ρ := by
    intro z hz
    obtain ⟨e, he⟩ := hFΦ z
    obtain ⟨e1, he1⟩ := hK z hz
    obtain ⟨e2, he2⟩ := hK (Φ z) (hR z (d_eq_zero_of_mem_saturationOfJ hA hz)).1
    refine ⟨e + e2 + (p : LA) ^ c * e1, ?_⟩
    rw [he2, he1] at he
    funext i
    have := congrFun he i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this
  have hFF : ∀ z ∈ saturationOfJ A, F (F z) = (p : LA) ^ (2 * c) • F z := by
    intro z hz
    obtain ⟨e, he⟩ := hFq z hz
    conv_lhs => rw [he]
    rw [map_add, map_smul, map_smul, hFρ, smul_zero, add_zero]
  refine ⟨h4, hJ, fun z hz hz' => ?_, 2 * c + 2 * c, F ∘ₗ F, fun y => hFd _, ?_, fun y => ?_, fun y z => ?_,
    fun y => hFK _, fun z hz => ?_, fun z hz hz' => ?_⟩
  · obtain ⟨α, β, hα, h⟩ := ex_rad hA (by omega) hrk ((ap_mem_rad A).2 ⟨hz, hz'⟩)
    exact ex_nil_cancel hA h3 hα h
  · show F (F A.ρ) = 0
    rw [hFρ, map_zero]
  · show F (F (F (F y))) = _ • F (F y)
    rw [hFF _ (hFK (F y)), hFF _ (hFK y), smul_smul, ← pow_add]
  · show A.b (F (F y)) z = A.b y (F (F z))
    rw [hFs, hFs]
  · have hz' : z ∈ saturationOfJ A := ⟨1, one_ne_zero, by rwa [one_smul]⟩
    obtain ⟨e, he⟩ := hFq z hz'
    refine ⟨(p : LA) ^ (2 * c) * e, ?_⟩
    show F (F z) - _ = _
    rw [hFF z hz', he, smul_add, smul_smul, smul_smul, ← pow_add]; abel
  · show F (F z) = 0
    obtain ⟨e, he⟩ := sub_eq_smul_rho_of_rel hA h3 hrk (hR z hz) (rel_zero_of_mem_orthogonalOfJ hz' c)
    rw [hF0 z ⟨e, by rw [← he, sub_zero]⟩, map_zero]

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
