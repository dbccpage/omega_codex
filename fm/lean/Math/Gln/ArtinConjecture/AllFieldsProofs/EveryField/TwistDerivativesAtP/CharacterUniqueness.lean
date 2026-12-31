import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ScalarContinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.KuranishiAtP
open IsLocalRing ArtinSoluble ArtinAllFields Topology Filter

theorem bKrull {Λ M : Type} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]
    (N : Submodule Λ M) (hN : N.FG) {x : M} (hx : ∀ n : ℕ, x ∈ Ring.jacobson Λ ^ n • N) : x = 0 := by
  simp only [ringJacobson_eq_maximalIdeal] at hx
  have : Module.Finite Λ N := Module.Finite.iff_fg.mpr hN
  have key := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := N) (maximalIdeal Λ) (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top
  have hxN : x ∈ N := by
    have := hx 0
    rwa [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at this
  have hmem : (⟨x, hxN⟩ : N) ∈ ⨅ i : ℕ, (maximalIdeal Λ) ^ i • (⊤ : Submodule Λ N) := by
    rw [Submodule.mem_iInf]
    intro i
    have h := hx i
    rw [← Submodule.map_subtype_top N, ← Submodule.map_smul''] at h
    obtain ⟨y, hy, hyx⟩ := h
    have : y = ⟨x, hxN⟩ := Subtype.ext hyx
    rwa [← this]
  rw [key, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

theorem bChar_unique {p : ℕ} [Fact p.Prime] {G Λ M : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [CommRing M] [Module Λ M]
    (lam : G →ₜ* Multiplicative ℤ_[p]) (fr : G) (hfr : (lam fr).toAdd = 1 ∨ (lam fr).toAdd = -1)
    (ψ₁ ψ₂ : G →* M) (c₁ : IsCont Λ ψ₁) (c₂ : IsCont Λ ψ₂) (h₁ : ∀ c, lam c = 1 → ψ₁ c = ψ₂ c)
    (h₂ : ψ₁ fr = ψ₂ fr) : ψ₁ = ψ₂ := by
  have : IsTopologicalGroup G := IsFiniteZpModule.isTopologicalGroup (p := p)
  have : CompactSpace G := IsFiniteZpModule.compactSpace (p := p)
  let H : Subgroup G :=
    { carrier := {c | ψ₁ c = ψ₂ c}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        rw [ha, hb]
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have e1 : ψ₁ a * ψ₁ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        have e2 : ψ₂ a * ψ₂ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        calc ψ₁ a⁻¹ = ψ₁ a⁻¹ * (ψ₂ a * ψ₂ a⁻¹) := by rw [e2, mul_one]
          _ = (ψ₁ a * ψ₁ a⁻¹) * ψ₂ a⁻¹ := by rw [ha]; ring
          _ = ψ₂ a⁻¹ := by rw [e1, one_mul] }
  have hclosed : IsClosed (H : Set G) := by
    rw [← closure_subset_iff_isClosed]
    intro c hc
    unfold IsCont at c₁ c₂
    obtain ⟨N₁, hN₁, m₁, k₁⟩ := c₁
    obtain ⟨N₂, hN₂, m₂, k₂⟩ := c₂
    show ψ₁ c = ψ₂ c
    rw [← sub_eq_zero]
    refine bKrull (N₁ ⊔ N₂) (hN₁.sup hN₂) fun n => ?_
    obtain ⟨c', hc', hc'H⟩ := mem_closure_iff_nhds.mp hc _ ((k₁ n c).and (k₂ n c))
    obtain ⟨a₁, a₂⟩ := hc'
    have e : ψ₁ c - ψ₂ c = -(ψ₁ c' - ψ₁ c) + (ψ₂ c' - ψ₂ c) := by
      have : ψ₁ c' = ψ₂ c' := hc'H
      rw [this]; abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
    · exact Submodule.smul_mono le_rfl le_sup_left a₁
    · exact Submodule.smul_mono le_rfl le_sup_right a₂
  have hfrH : fr ∈ H := h₂
  have hcl : (Subgroup.zpowers fr).topologicalClosure ≤ H :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr hfrH) hclosed
  have hcomp : IsCompact (lam '' ((Subgroup.zpowers fr).topologicalClosure : Set G)) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact).image lam.continuous
  have hsurj : ∀ z : Multiplicative ℤ_[p], ∃ c' ∈ (Subgroup.zpowers fr).topologicalClosure, lam c' = z := by
    have hdense : Dense (lam '' ((Subgroup.zpowers fr).topologicalClosure : Set G)) := by
      have hd : Dense (Set.range (fun n : ℤ => Multiplicative.ofAdd (n : ℤ_[p]))) :=
        (Multiplicative.ofAdd.surjective.denseRange.comp PadicInt.denseRange_intCast
          (continuous_ofAdd))
      refine hd.mono ?_
      rintro _ ⟨n, rfl⟩
      have hm : ∃ m : ℤ, lam (fr ^ m) = Multiplicative.ofAdd (n : ℤ_[p]) := by
        rcases hfr with h | h
        · refine ⟨n, ?_⟩
          rw [map_zpow]
          apply Multiplicative.toAdd.injective
          rw [toAdd_zpow, h, toAdd_ofAdd, zsmul_eq_mul, mul_one]
        · refine ⟨-n, ?_⟩
          rw [map_zpow]
          apply Multiplicative.toAdd.injective
          rw [toAdd_zpow, h, toAdd_ofAdd, zsmul_eq_mul]; push_cast; ring
      obtain ⟨m, hm⟩ := hm
      exact ⟨fr ^ m, Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers fr m), hm⟩
    have huniv := hdense.closure_eq
    rw [hcomp.isClosed.closure_eq] at huniv
    intro z
    have : z ∈ lam '' ((Subgroup.zpowers fr).topologicalClosure : Set G) := by rw [huniv]; trivial
    obtain ⟨c', hc', e⟩ := this
    exact ⟨c', hc', e⟩
  ext c
  obtain ⟨c', hc', e⟩ := hsurj (lam c)
  have hker : lam (c * c'⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
  have h3 := h₁ _ hker
  have h4 : ψ₁ c' = ψ₂ c' := hcl hc'
  have ec : (c * c'⁻¹) * c' = c := inv_mul_cancel_right c c'
  rw [← ec, map_mul ψ₁ (c * c'⁻¹) c', map_mul ψ₂ (c * c'⁻¹) c', h3, h4]

end ArtinAllFieldsProofs.KuranishiAtP
