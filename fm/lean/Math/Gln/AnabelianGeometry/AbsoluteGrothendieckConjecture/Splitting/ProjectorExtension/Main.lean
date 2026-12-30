import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.TrivialCharacterValue

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p}

local notation "LA" => padicIntMvPowerSeries p A.h

theorem ex_rank (hA : A.Ok) (h1 : 1 ≤ A.h) (hZ : ∀ y, A.d y = 0 → y ∈ saturationOfJ A) {n : ℕ}
    (hJ : Module.finrank (padicIntMvPowerSeries p A.h) A.J = n + 1) : A.R ≤ n + 2 := by
  let o : Fin A.h := ⟨0, h1⟩
  obtain ⟨g, hg⟩ := ex_d_onto hA (ν := X o) (by simp)
  let π : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P := (X o : LA) • LinearMap.id - (chainBoundaryLinearMap A).smulRight g
  have hπ : ∀ y, π y = (X o : LA) • y - A.d y • g := fun y => rfl
  have hπd : ∀ y, A.d (π y) = 0 := by
    intro y; rw [hπ, ex_d_sub, ex_d_smul, ex_d_smul, hg]; ring
  choose a ha haJ using fun r => hZ _ (hπd (Pi.single r (1 : LA)))
  have hmem : ∀ y, ((∏ r, a r) • π) y ∈ A.J := by
    intro y
    rw [ex_map_decomp]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    rw [LinearMap.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ r), mul_smul]
    exact Submodule.smul_mem _ _ (haJ r)
  let θ : LinearMap.ker (chainBoundaryLinearMap A) →ₗ[padicIntMvPowerSeries p A.h] A.J :=
    (((∏ r, a r) • π).codRestrict A.J hmem) ∘ₗ (LinearMap.ker (chainBoundaryLinearMap A)).subtype
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, hy⟩ h
    have hy' : A.d y = 0 := hy
    have h2 : (∏ r, a r) • π y = 0 := congrArg Subtype.val h
    rw [hπ, hy', zero_smul, sub_zero, smul_smul] at h2
    exact Subtype.ext ((smul_eq_zero.1 h2).resolve_left
      (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun r _ => ha r) (ex_X_ne (K := ℤ_[p]) o)))
  haveI : IsDomain (padicIntMvPowerSeries p A.h) := NoZeroDivisors.to_isDomain _
  have e1 := LinearMap.rank_le_of_injective θ hθ
  have e2 := LinearMap.rank_range_add_rank_ker (chainBoundaryLinearMap A)
  have e3 : Module.rank (padicIntMvPowerSeries p A.h) (LinearMap.range (chainBoundaryLinearMap A)) ≤ 1 :=
    (Submodule.rank_le _).trans (Module.rank_self _).le
  have e4 : Module.rank (padicIntMvPowerSeries p A.h) A.J = (n + 1 : ℕ) :=
    (Cardinal.toNat_eq_iff (Nat.succ_ne_zero n)).1 hJ
  have e5 : Module.rank (padicIntMvPowerSeries p A.h) A.P = A.R := rank_fin_fun _
  have e6 : (A.R : Cardinal) ≤ 1 + (n + 1 : ℕ) := by
    rw [← e5, ← e2, ← e4]; exact add_le_add e3 e1
  have e7 : A.R ≤ 1 + (n + 1) := by exact_mod_cast e6
  omega

theorem ex_kill (hA : A.Ok) (Φ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) (μ : LA) (hd : ∀ y, A.d (Φ y) = μ * A.d y)
    (hμ : constantCoeff μ = 0) : ∃ Ψ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P, (∀ y, A.d (Ψ y) = 0) ∧
      ∀ y, A.d y = 0 → Ψ y = Φ y := by
  obtain ⟨t, ht⟩ := ex_d_onto hA hμ
  refine ⟨Φ - (chainBoundaryLinearMap A).smulRight t, fun y => ?_, fun y hy => ?_⟩
  · show A.d (Φ y - A.d y • t) = 0
    rw [ex_d_sub, ex_d_smul, hd, ht]; ring
  · show Φ y - A.d y • t = Φ y
    rw [hy, zero_smul, sub_zero]

theorem ex_Ext (p : ℕ) [Fact p.Prime] : Pt_Cut p → Ext_Cut p := by
  intro hPt A act U N T s hG hC h4 hrk hJ hP
  have hA := hG.1
  have h3 : 3 ≤ A.h := by omega
  obtain ⟨c, hP⟩ := hP
  obtain ⟨Φ, μ, hd, hR⟩ := exists_projector_extension_to_chains hA h4 hrk (c := c) hP
  have hK : ∀ z ∈ saturationOfJ A, A.Nil (Φ z - (p : padicIntMvPowerSeries p A.h) ^ c • z) := fun z hz =>
    sub_eq_smul_rho_of_rel hA h3 hrk (hR z (d_eq_zero_of_mem_saturationOfJ hA hz)) (rel_pow_smul_of_mem_saturationOfJ hz c)
  have hμ := ex_mu hA h3 (Φ ∘ₗ Φ - (p : padicIntMvPowerSeries p A.h) ^ c • Φ) (μ * (μ - (p : padicIntMvPowerSeries p A.h) ^ c))
    (fun y => by
      show A.d (Φ (Φ y) - (p : padicIntMvPowerSeries p A.h) ^ c • Φ y) = _
      rw [ex_d_sub, ex_d_smul, hd, hd]; ring)
    (fun y hy => hK _ (hR y hy).1)
  rw [map_mul] at hμ
  rcases mul_eq_zero.1 hμ with h0 | h0
  · obtain ⟨Ψ, h1, h2⟩ := ex_kill hA Φ μ hd h0
    exact ex_pos hA h4 hrk hJ Ψ h1 fun y hy => by rw [h2 y hy]; exact hR y hy
  exfalso
  obtain ⟨Ψ, h1, h2⟩ := ex_kill hA (Φ - (p : padicIntMvPowerSeries p A.h) ^ c • LinearMap.id) _ (fun y => by
    show A.d (Φ y - (p : padicIntMvPowerSeries p A.h) ^ c • y) = _
    rw [ex_d_sub, ex_d_smul, hd, ← sub_mul]) h0
  have h2' : ∀ y, A.d y = 0 → Ψ y = Φ y - (p : padicIntMvPowerSeries p A.h) ^ c • y := h2
  have hN : ∀ z ∈ saturationOfJ A, A.Nil (Ψ z) := fun z hz => by rw [h2' z (d_eq_zero_of_mem_saturationOfJ hA hz)]; exact hK z hz
  obtain ⟨F, -, hFρ, hFs, hFΨ, hF0⟩ := ex_lift hA h3 Ψ h1 (hN _ (rho_mem_saturationOfJ hA)) (fun y t hy ht => by
    rw [h2' y hy, h2' t ht, ex_b_sub, ex_b_sub_right, ex_b_smul, ap_b_smul_right, ex_inv_q,
      ex_Rel_sa hA ht (hR y hy) (hR t ht)])
  have hFJ : ∀ z ∈ A.J, F z = 0 := fun z hz => hF0 z (hN z ⟨1, one_ne_zero, by rwa [one_smul]⟩)
  have hPp : ∀ n, A.d n = 0 → n ∈ orthogonalOfJ A → n ∈ saturationOfJ A := by
    intro n hn hn'
    obtain ⟨e, he⟩ := sub_eq_smul_rho_of_rel hA h3 hrk (hR n hn) (rel_zero_of_mem_orthogonalOfJ hn' c)
    obtain ⟨e1, he1⟩ := hN _ (rho_mem_saturationOfJ hA)
    obtain ⟨e2, he2⟩ := hFΨ n
    have a1 : Ψ n = e • A.ρ - (p : padicIntMvPowerSeries p A.h) ^ c • n := by rw [h2' n hn, ← he, sub_zero]
    have a2 : ∃ f : padicIntMvPowerSeries p A.h, F n = (p : padicIntMvPowerSeries p A.h) ^ (2 * c) • n + f • A.ρ := by
      rw [a1, map_sub, map_smul, map_smul, he1, a1] at he2
      refine ⟨e2 + e * e1 - (p : padicIntMvPowerSeries p A.h) ^ c * e, funext fun i => ?_⟩
      have := congrFun he2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    obtain ⟨f, hf⟩ := a2
    have a3 := ex_eig hPt hG hC F hFρ hFJ hFs (2 * c) (F n) (by
      conv_lhs => rw [hf]
      rw [map_add, map_smul, map_smul, hFρ, smul_zero, add_zero])
    refine ⟨_, ex_q_ne (2 * c), ?_⟩
    rw [a3] at hf
    rw [eq_neg_of_add_eq_zero_left hf.symm]
    exact neg_mem (Submodule.smul_mem _ _ hA.2.2.2.2.2.1)
  have hZ : ∀ y, A.d y = 0 → y ∈ saturationOfJ A := by
    intro y hy
    have a1 := hPp _ (by rw [ex_d_sub, ex_d_smul, hd, hy]; ring) (hR y hy).2
    obtain ⟨a, ha, h⟩ := add_mem a1 (hR y hy).1
    exact ⟨_, mul_ne_zero ha (ex_q_ne c), by rwa [sub_add_cancel, smul_smul] at h⟩
  have r1 := ex_rank hA (by omega) hZ hJ
  obtain ⟨m, a, k, I, -, hli, -, hk, -⟩ := hG.2.2.2.2.2 1 ap_tor_one
  have r2 := ex_count k s hG.2.2.2.1 hG.2.2.2.2.1 (fun w => by simpa using hk w) hG.2.2.1
  have r3 : LinearIndependent ℂ_[p] a := Fintype.linearIndependent_iff.2 fun c hc =>
    congrFun (hli c 0 (by rw [hc, zero_smul]))
  have r4 := r3.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at r4
  unfold UniformWeightSurfaceGroups.neg at r1
  omega

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
