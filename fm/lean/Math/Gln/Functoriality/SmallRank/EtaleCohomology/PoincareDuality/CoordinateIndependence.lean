import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
open Matrix

theorem exists_injective_comp_eq_of_range_eq {κ W : Type} [Field κ] [AddCommGroup W] [Module κ W] {d : ℕ} (π π' : (Fin d → κ) →ₗ[κ] W)
    (h : LinearMap.range π = LinearMap.range π') :
    ∃ A : (Fin d → κ) →ₗ[κ] (Fin d → κ), Function.Injective A ∧ π ∘ₗ A = π' := by
  have hk : Module.finrank κ (LinearMap.ker π') = Module.finrank κ (LinearMap.ker π) := by
    have h1 := π.finrank_range_add_finrank_ker
    have h2 := π'.finrank_range_add_finrank_ker
    rw [h] at h1; omega
  let e := LinearEquiv.ofFinrankEq _ _ hk
  obtain ⟨r, hr⟩ := (LinearMap.ker π').subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hr' : ∀ z : LinearMap.ker π', r z = z := fun z => LinearMap.congr_fun hr z
  have hx : ∀ i, ∃ z, π z = π' (Pi.basisFun κ (Fin d) i) := fun i => by
    have : π' (Pi.basisFun κ (Fin d) i) ∈ LinearMap.range π := h ▸ ⟨_, rfl⟩
    exact this
  choose z hz using hx
  let A₀ := (Pi.basisFun κ (Fin d)).constr κ z
  have h0 : π ∘ₗ A₀ = π' := (Pi.basisFun κ (Fin d)).ext fun i => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, hz]
  have h0' : ∀ v, π (A₀ v) = π' v := fun v => LinearMap.congr_fun h0 v
  let A := A₀ ∘ₗ (LinearMap.id - (LinearMap.ker π').subtype ∘ₗ r) + (LinearMap.ker π).subtype ∘ₗ e.toLinearMap ∘ₗ r
  have hA : ∀ v, A v = A₀ (v - r v) + e (r v) := fun v => rfl
  have hπ : ∀ v, π (A v) = π' v := fun v => by
    rw [hA, map_add, h0', map_sub, (r v).2, (e (r v)).2]; simp
  refine ⟨A, (injective_iff_map_eq_zero A).2 fun v hv => ?_, LinearMap.ext hπ⟩
  have h1 : v ∈ LinearMap.ker π' := by rw [LinearMap.mem_ker, ← hπ, hv, map_zero]
  have h2 := hr' ⟨v, h1⟩
  rw [hA, h2] at hv
  simpa using hv

variable {R κ : Type} [CommRing R] [Field κ] (c : κ →+* R) (ε : R →+* κ) (hε : ∀ a, ε (c a) = a) {d : ℕ}
include hε
theorem exists_det_ne_zero_mulVec_sub_mem_ker_sq (h h' : Fin d → R) (m₁ : ∀ i, ε (h i) = 0) (m₂ : ∀ i, ε (h' i) = 0)
    (g₁ : RingHom.ker ε ≤ Ideal.span (Set.range h) ⊔ RingHom.ker ε ^ 2)
    (g₂ : RingHom.ker ε ≤ Ideal.span (Set.range h') ⊔ RingHom.ker ε ^ 2) :
    ∃ g : Matrix (Fin d) (Fin d) κ, g.det ≠ 0 ∧ ∀ i, (g.map c *ᵥ h) i - h' i ∈ RingHom.ker ε ^ 2 := by
  letI : Algebra κ R := c.toAlgebra
  let q := (Ideal.Quotient.mkₐ κ (RingHom.ker ε ^ 2)).toLinearMap
  have sm : ∀ (a : κ) (r : R), a • r = c a * r := fun a r => Algebra.smul_def a r
  have key : ∀ (h h' : Fin d → R), (∀ i, ε (h i) = 0) → (∀ i, ε (h' i) = 0) →
      RingHom.ker ε ≤ Ideal.span (Set.range h) ⊔ RingHom.ker ε ^ 2 →
      LinearMap.range (q ∘ₗ Fintype.linearCombination κ h') ≤ LinearMap.range (q ∘ₗ Fintype.linearCombination κ h) := by
    intro h h' m₁ m₂ g₁
    rw [LinearMap.range_comp, Fintype.range_linearCombination, Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (g₁ (m₂ i))
    obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hy
    refine ⟨fun j => ε (a j), ?_⟩
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, ← e, Fintype.linearCombination_apply, ← sub_sub, ← Finset.sum_sub_distrib]
    refine sub_mem (Ideal.sum_mem _ fun j _ => ?_) hz
    rw [sm, ← sub_mul, pow_two]
    exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker, hε]) (m₁ j)
  obtain ⟨A, hA, e⟩ := exists_injective_comp_eq_of_range_eq _ _ (le_antisymm (key h' h m₂ m₁ g₂) (key h h' m₁ m₂ g₁))
  refine ⟨(LinearMap.toMatrix' A)ᵀ, ?_, fun i => ?_⟩
  · rw [det_transpose, LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo A hA)).ne_zero
  · have := LinearMap.congr_fun e (Pi.single i 1)
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ at this
    rw [Ideal.Quotient.eq, Fintype.linearCombination_apply_single, one_smul, Fintype.linearCombination_apply] at this
    simpa [mulVec, dotProduct, sm, LinearMap.toMatrix'_apply] using this

omit hε c in
theorem exists_one_add_mulVec_eq (hfg : (RingHom.ker ε).FG) (h h' : Fin d → R)
    (g₂ : RingHom.ker ε ≤ Ideal.span (Set.range h') ⊔ RingHom.ker ε ^ 2) (e : ∀ i, h i - h' i ∈ RingHom.ker ε ^ 2) :
    ∃ N N' : Matrix (Fin d) (Fin d) R, (∀ i j, ε (N i j) = 0) ∧ (∀ i j, ε (N' i j) = 0) ∧
      (1 + N) *ᵥ h = (1 + N') *ᵥ h' := by
  obtain ⟨r, hr, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker ε)
    (N := Ideal.span (Set.range h')) hfg le_rfl (by rwa [smul_eq_mul, ← pow_two])
  have key : ∀ y ∈ RingHom.ker ε ^ 2, ∃ a : Fin d → R, (∀ j, ε (a j) = 0) ∧ r * y = ∑ j, a j * h' j := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) ?_
    · obtain ⟨s, hs⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hle (Submodule.smul_mem_pointwise_smul b r _ hb))
      refine ⟨fun j => a * s j, fun j => by rw [map_mul, (RingHom.mem_ker).1 ha, zero_mul], ?_⟩
      simp only [mul_assoc, ← Finset.mul_sum, hs, smul_eq_mul]; ring
    · rintro x y ⟨a, ha, ex⟩ ⟨b, hb, ey⟩
      exact ⟨a + b, fun j => by simp [ha, hb], by simp only [mul_add, ex, ey, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  choose a ha ea using fun i => key _ (e i)
  have hr' : ε (r - 1) = 0 := hr
  have h1 : ∀ i j : Fin d, ε (((r - 1) • (1 : Matrix (Fin d) (Fin d) R)) i j) = 0 := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, hr', zero_mul]
  refine ⟨(r - 1) • 1, (r - 1) • 1 + Matrix.of a, h1, fun i j => by rw [Matrix.add_apply, map_add, h1, of_apply, ha, add_zero], ?_⟩
  funext i
  have := ea i
  simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = _ + (_ + ∑ j, a i j * h' j)
  linear_combination this

end EtaleCohomologyTheory
