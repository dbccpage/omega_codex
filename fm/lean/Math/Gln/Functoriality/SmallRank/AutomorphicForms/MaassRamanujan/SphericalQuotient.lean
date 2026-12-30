import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.SphericalVectors
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup Filter
open scoped MatrixGroups TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct
section
open MaassForm SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.HeckeIntegralRelation
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : AdelicSymplecticBasics.Pl F}
theorem sphQuo' (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)) (hρ : ρ.Good) {y : ρ.Y} (hy : y ≠ 0)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) {c : ℂ} (hc : ∑ i, ρ.π (al _ p hp i) y = c • y) :
    ∃ z : Fin 2 → ℂ, AutomorphicComparison.Quo ((f2 v).InducedFamilySpace z) ρ := by
  obtain ⟨ω, hω⟩ := WhittakerFunctionals.schur_gen ρ.π hρ.1 hρ.2 (ρ.π (sc _ hp)) fun g => by
    rw [← map_mul, ← map_mul, sc_comm]
  have ω0 : ω ≠ 0 := by
    rintro rfl
    have : ρ.π ((sc _ hp)⁻¹ * sc _ hp) y = 0 := by rw [map_mul, hω]; simp
    exact hy (by simpa using this)
  obtain ⟨s, t, le, e1, e2⟩ := exists_par hp c ω0
  refine ⟨![s - 1 / 2, t + 1 / 2], ?_⟩
  let e : (f2 v).Y ≃ₗ[ℂ] ℂ := (PiTensorProduct.constantBaseRingEquiv (Fin 2) ℂ).toLinearEquiv
  let u := e.symm 1
  have hu (x : (f2 v).Y) : ∃ a : ℂ, x = a • u := ⟨e x, e.injective (by simp [u])⟩
  have u0 : u ≠ 0 := by simp [u]
  let σ := ((f2 v).isRightInvariantSpace_inducedFamilySpace ![s - 1 / 2, t + 1 / 2]).rep
  have m0 : f0 u s (t - s) ∈ (f2 v).InducedFamilySpace ![s - 1 / 2, t + 1 / 2] := mem_f2.2
    ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => f0_K u s _ hk⟩, f0_cov u s _⟩
  have sm : Smooth σ := fun ξ => by
    convert (show IsOpen _ from Fam.smooth_of_mem_inducedFamilySpace ξ.2) using 2
    exact funext fun g => propext Subtype.ext_iff
  have x0 : (⟨_, m0⟩ : (f2 v).InducedFamilySpace _) ≠ 0 := fun z => u0 (by
    rw [← f0_one (v := v) u s (t - s)]; exact congrFun (congrArg Subtype.val z) 1)
  have xK : ∀ k ∈ IntegralGLSubgroup v (Fin 2), σ k ⟨_, m0⟩ = ⟨_, m0⟩ := fun k hk => Subtype.ext (f0_K u s _ hk)
  obtain ⟨H1, H2⟩ := cov_hecke h hp hv (f0_cov (v := v) u s (t - s)) fun k hk => f0_K u s _ hk
  rw [add_sub_cancel] at H1 H2
  rw [e1] at H1
  rw [e2] at H2
  have xT : ∑ i, σ (al _ p hp i) ⟨_, m0⟩ = c • ⟨_, m0⟩ := Subtype.ext (by
    rw [Submodule.coe_sum]; exact H1)
  have xZ : σ (sc _ hp) ⟨_, m0⟩ = ω • ⟨_, m0⟩ := Subtype.ext H2
  obtain ⟨l, l1, lK⟩ := exists_inv_form (IntegralGLSubgroup v (Fin 2)) hρ.1 hy hK
  obtain ⟨m, m1, mK⟩ := exists_inv_form (IntegralGLSubgroup v (Fin 2)) sm x0 xK
  have eq := sph_unique h hp hv (φ := fun g => l (ρ.π g y) - m (σ g ⟨_, m0⟩)) (c := c) ω0
    (fun k hk g => by simp only [map_mul, Module.End.mul_apply, lK k hk, mK k hk])
    (fun k hk g => by simp only [map_mul, Module.End.mul_apply, hK k hk, xK k hk])
    (fun g => by
      simp only [map_mul, Module.End.mul_apply, hω, xZ, LinearMap.smul_apply, Module.End.one_apply,
        map_smul, smul_eq_mul, mul_sub])
    (fun g => by
      simp only [map_mul, Module.End.mul_apply, Finset.sum_sub_distrib, ← map_sum, hc, xT, map_smul,
        smul_eq_mul, mul_sub])
    (by simp only [map_one, Module.End.one_apply, l1, m1, sub_self])
  have hr : cp p (t - s) ≠ 1 := fun z => by
    have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have := congrArg norm z
    rw [cp, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_one] at this
    exact (Real.rpow_lt_one_of_one_lt_of_neg p1 (by simp; linarith)).ne this
  obtain ⟨T, T1, T2⟩ := exists_intertw hρ.2 l1 (fun g => sub_eq_zero.1 (eq g)) fun W hW => by
    let S := Submodule.span ℂ (Set.range fun g => rt g (f0 (v := v) u s (t - s)))
    have hS : IsRightInvariantSpace S := fun g f hf => by
      refine Submodule.span_induction (p := fun f _ => rt g f ∈ S) ?_ S.zero_mem
        (fun _ _ _ _ a b => S.add_mem a b) (fun a _ _ b => S.smul_mem a b) hf
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨g * k, (rightTranslate_rightTranslate _ _ _).symm⟩
    have le : S ≤ W.map (Submodule.subtype _) := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact ⟨_, hW g, rfl⟩)
    refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨f', h1, h2⟩ := le (gen_mem h hp hv hr hu hS (Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩)
      (mem_f2.1 f.2).1 (mem_f2.1 f.2).2)
    exact Subtype.ext h2 ▸ h1
  obtain ⟨T', hT'⟩ := LinearMap.exists_extend T
  have ev (f) : T' f.1 = T f := LinearMap.congr_fun hT' f
  refine ⟨T', eq_top_iff.2 fun a _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, rfl⟩ : a ∈ LinearMap.range T := T1 ▸ Submodule.mem_top
    exact ⟨f.1, f.2, ev f⟩
  · exact (ev (σ g ⟨f, hf⟩)).trans ((T2 g _).trans (congrArg _ (ev ⟨f, hf⟩).symm))
end
end AutomorphicTensorProduct
