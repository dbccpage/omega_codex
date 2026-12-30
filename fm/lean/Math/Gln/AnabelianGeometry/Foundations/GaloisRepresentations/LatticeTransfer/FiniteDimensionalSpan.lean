import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

theorem coe_aeval_eq_aeval_of_agree {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {p : Submodule R M}
    (f : Module.End R M) (A : Module.End R p) (hA : ∀ v, (A v).1 = f v.1) (q : R[X]) (v : p) :
    (aeval A q v).1 = aeval f q v.1 := by
  have hpow : ∀ (n : ℕ) (v : p), ((A ^ n) v).1 = (f ^ n) v.1 := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ', Module.End.mul_apply, hA, ih, pow_succ', Module.End.mul_apply]
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hq, hr]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, Submodule.coe_smul, hpow]

theorem linearIndependence_image_of_injOn_span {l : ℕ} [Fact l.Prime] {M M' : Type} [AddCommGroup M] [Module ℚ_[l] M] [AddCommGroup M']
    [Module ℚ_[l] M'] (L : AddSubgroup M) (f : M →ₗ[ℚ_[l]] M') (hId : PreservesLinearIndependence l L)
    (hinj : ∀ j ∈ Submodule.span ℚ_[l] (L : Set M), f j = 0 → j = 0) :
    PreservesLinearIndependence l (AddSubgroup.closure {x | ∃ j ∈ L, x = f j}) := by
  have hcl : ∀ z ∈ AddSubgroup.closure {x | ∃ j ∈ L, x = f j}, ∃ y ∈ L, z = f y := by
    intro z hz
    have hle : AddSubgroup.closure {x | ∃ j ∈ L, x = f j} ≤ L.map f.toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro w ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hle hz
    exact ⟨y, hy, hyz.symm⟩
  intro n x hxL hxli
  choose y hyL hyx using fun i => hcl (x i) (hxL i)
  have hyZ : LinearIndependent ℤ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.1 hxli
    have := congrArg f hg
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun i _ => by rw [hyx i, map_zsmul])
  have hyQ := hId n y hyL hyZ
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.1 hyQ
  apply hinj _ (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hyL i))))
  rw [map_sum, ← hc]
  exact Finset.sum_congr rfl (fun i _ => by rw [hyx i, map_smul])

theorem exists_int_polynomial_eq_minpoly_mul_C {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [Nontrivial V]
    (θ : ℂ_[l]) (N : ℕ) (hN : N ≠ 0) (A : Module.End ℚ_[l] V) (hA : aeval A (minpoly ℚ_[l] θ) = 0)
    (p : ℤ[X]) (hdeg : p.natDegree = (minpoly ℚ_[l] θ).natDegree)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ_[l]))) (hp : aeval A p = 0) :
    ∃ (Q : ℤ[X]) (c : ℚ_[l]), c ≠ 0 ∧ Q.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] ((N : ℂ_[l]) * θ) * C c := by
  have hpA : aeval A (p.map (Int.castRingHom ℚ_[l])) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hp
  have hpm0 : p.map (Int.castRingHom ℚ_[l]) ≠ 0 := hirr.ne_zero
  have hAint : IsIntegral ℚ_[l] A := by
    by_contra h
    have := minpoly.dvd ℚ_[l] A hpA
    rw [minpoly.eq_zero h, zero_dvd_iff] at this
    exact hpm0 this
  have hθint : IsIntegral ℚ_[l] θ := by
    by_contra h
    have h0 := minpoly.eq_zero h
    have hd : (p.map (Int.castRingHom ℚ_[l])).natDegree = 0 := by
      have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ_[l]) (p := p)
      rw [hdeg, h0, natDegree_zero] at this; omega
    have hpos := minpoly.natDegree_pos hAint
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ_[l] A hpA) hpm0
    omega
  have hmθ : minpoly ℚ_[l] θ = minpoly ℚ_[l] A :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hθint) hA (minpoly.monic hθint)
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ_[l] A hpA
  have hru : IsUnit r := (hirr.isUnit_or_isUnit hr).resolve_left (minpoly.not_isUnit ℚ_[l] A)
  obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.1 hru
  have hpmθ : p.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ * C c := by rw [hr, ← hcr, hmθ]
  have hsmon : (scaleRoots (minpoly ℚ_[l] θ) (N : ℚ_[l])).Monic :=
    (monic_scaleRoots_iff _).2 (minpoly.monic hθint)
  have hsroot : aeval ((N : ℂ_[l]) * θ) (scaleRoots (minpoly ℚ_[l] θ) (N : ℚ_[l])) = 0 := by
    have := scaleRoots_aeval_eq_zero (r := (N : ℚ_[l])) (minpoly.aeval ℚ_[l] θ)
    rwa [map_natCast] at this
  have hsmin : scaleRoots (minpoly ℚ_[l] θ) (N : ℚ_[l]) = minpoly ℚ_[l] ((N : ℂ_[l]) * θ) := by
    apply minpoly.unique ℚ_[l] _ hsmon hsroot
    intro q hqm hq
    rw [degree_scaleRoots]
    have h1 : aeval θ (scaleRoots q ((N : ℚ_[l])⁻¹)) = 0 := by
      have := scaleRoots_aeval_eq_zero (r := (N : ℚ_[l])⁻¹) hq
      rwa [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN), one_mul] at this
    have h2 := minpoly.min ℚ_[l] θ ((monic_scaleRoots_iff _).2 hqm) h1
    rwa [degree_scaleRoots] at h2
  refine ⟨scaleRoots p (N : ℤ), c, hc.ne_zero, ?_⟩
  have hlc : (Int.castRingHom ℚ_[l]) p.leadingCoeff ≠ 0 := by
    rw [eq_intCast, Int.cast_ne_zero, Ne, leadingCoeff_eq_zero]
    rintro rfl; exact hpm0 (by rw [Polynomial.map_zero])
  rw [map_scaleRoots _ _ _ hlc, hpmθ, mul_scaleRoots_of_noZeroDivisors, scaleRoots_C, eq_intCast,
    Int.cast_natCast, hsmin]

theorem finiteDimensional_span_lattice_of_factors {l : ℕ} [Fact l.Prime] {Z Z' I : Type} [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup Z']
    [Module ℚ_[l] Z'] [Fintype I] (La : AddSubgroup (Z' →ₗ[ℚ_[l]] Z)) (N : ℕ) (hN : N ≠ 0)
    (J : I → Z' →ₗ[ℚ_[l]] Z) (J' : I → Z →ₗ[ℚ_[l]] Z') (F : Set (Module.End ℚ_[l] Z)) (hF : F.Finite)
    (h1 : ∀ j ∈ La, N • j = ∑ s, j ∘ₗ J' s ∘ₗ J s) (h2 : ∀ j ∈ La, ∀ s, IsInSaturation (AddSubgroup.closure F) (j ∘ₗ J' s)) :
    FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (La : Set (Z' →ₗ[ℚ_[l]] Z))) := by
  have : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] F) := FiniteDimensional.span_of_finite ℚ_[l] hF
  let G : Submodule ℚ_[l] (Z' →ₗ[ℚ_[l]] Z) := ⨆ s, (Submodule.span ℚ_[l] F).map (LinearMap.lcomp ℚ_[l] Z (J s))
  have hG : FiniteDimensional ℚ_[l] G := by infer_instance
  have hle : Submodule.span ℚ_[l] (La : Set (Z' →ₗ[ℚ_[l]] Z)) ≤ G := by
    rw [Submodule.span_le]
    intro j hj
    have hcl : AddSubgroup.closure F ≤ (Submodule.span ℚ_[l] F).toAddSubgroup :=
      (AddSubgroup.closure_le _).2 Submodule.subset_span
    have hmem : ∀ s, j ∘ₗ J' s ∘ₗ J s ∈ G := by
      intro s
      obtain ⟨M, hM, hMx⟩ := h2 j hj s
      have hx : j ∘ₗ J' s ∈ Submodule.span ℚ_[l] F := by
        have h3 : M • (j ∘ₗ J' s) ∈ Submodule.span ℚ_[l] F := hcl hMx
        have h4 : ((M : ℚ_[l])⁻¹) • (M • (j ∘ₗ J' s)) = j ∘ₗ J' s := by
          rw [← Int.cast_smul_eq_zsmul ℚ_[l] M, inv_smul_smul₀ (Int.cast_ne_zero.2 hM)]
        rw [← h4]; exact Submodule.smul_mem _ _ h3
      apply Submodule.mem_iSup_of_mem s
      exact ⟨_, hx, by rw [LinearMap.lcomp_apply', LinearMap.comp_assoc]⟩
    have hN' : N • j ∈ G := by rw [h1 j hj]; exact Submodule.sum_mem _ (fun s _ => hmem s)
    have h5 : ((N : ℚ_[l])⁻¹) • (N • j) = j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ_[l] N, inv_smul_smul₀ (Nat.cast_ne_zero.2 hN)]
    rw [SetLike.mem_coe, ← h5]; exact Submodule.smul_mem _ _ hN'
  exact Submodule.finiteDimensional_of_le hle

end PadicSections.G.LocalCurveModels
