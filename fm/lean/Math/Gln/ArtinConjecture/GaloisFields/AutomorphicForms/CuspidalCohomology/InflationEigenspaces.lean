import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.c4
abbrev gE {ι T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (x : ι → T) : Submodule T M :=
  ⨅ p, ⨆ k : ℕ, Submodule.torsionBy T M (x p ^ k)

theorem mem_gE {ι T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (x : ι → T) (y : M) :
    y ∈ gE x ↔ ∀ p, ∃ k : ℕ, x p ^ k • y = 0 := by
  rw [Submodule.mem_iInf]
  refine forall_congr' fun p => ?_
  rw [Submodule.mem_iSup_of_directed]
  · exact exists_congr fun k => Submodule.mem_torsionBy_iff _ _
  · exact Monotone.directed_le fun a b h =>
      Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow _ h)

theorem gE_map {ι T M N : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (f : M →ₗ[T] N) (x : ι → T) {y : M} (hy : y ∈ gE x) : f y ∈ gE x := by
  rw [mem_gE] at hy ⊢
  intro p
  obtain ⟨k, hk⟩ := hy p
  exact ⟨k, by rw [← map_smul, hk, map_zero]⟩

theorem gE_inj {ι T M N : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (f : M →ₗ[T] N) (hf : Function.Injective f) (x : ι → T) {y : M} (hy : f y ∈ gE x) : y ∈ gE x := by
  rw [mem_gE] at hy ⊢
  intro p
  obtain ⟨k, hk⟩ := hy p
  exact ⟨k, hf (by rw [map_smul, hk, map_zero])⟩

variable {T G H : Type} [CommRing T] [Group G] [Group H]

theorem inf_zero (M : Rep T G) (y : groupCohomology (AutomorphicCohomology.GroupCohomologySplitting.rA M) 0) :
    (AutomorphicCohomology.GroupCohomologySplitting.rI M).coh 0 ((AutomorphicCohomology.GroupCohomologySplitting.rR M).coh 0 y) = y := by
  apply cohomologyZeroIncl_injective (AutomorphicCohomology.GroupCohomologySplitting.rA M)
  rw [cohomologyZeroIncl_coh, cohomologyZeroIncl_coh]
  rfl

theorem inf_succ {ι : Type} (M : Rep T G) (x : ι → T) (k : ℕ)
    (h0 : (gE x : Submodule T (groupCohomology M k)) = ⊥)
    {y : groupCohomology (AutomorphicCohomology.GroupCohomologySplitting.rA M) (k + 1)} (hy : y ∈ gE x) :
    (AutomorphicCohomology.GroupCohomologySplitting.rI M).coh (k + 1) ((AutomorphicCohomology.GroupCohomologySplitting.rR M).coh (k + 1) y) = y := by
  obtain ⟨E1, h1⟩ := AutomorphicCohomology.GroupCohomologySplitting.shapiro_int_functions M (k + 1)
  obtain ⟨E0, -⟩ := AutomorphicCohomology.GroupCohomologySplitting.shapiro_int_functions M k
  set d := y - (AutomorphicCohomology.GroupCohomologySplitting.rI M).coh (k + 1) ((AutomorphicCohomology.GroupCohomologySplitting.rR M).coh (k + 1) y) with hd
  have hdm : d ∈ gE x := sub_mem hy (gE_map _ x (gE_map _ x hy))
  have hR : (AutomorphicCohomology.GroupCohomologySplitting.rR M).coh (k + 1) d = 0 := by
    rw [hd, map_sub, AutomorphicCohomology.GroupCohomologySplitting.res_inf, sub_self]
  have hi : (AutomorphicCohomology.GroupCohomologySplitting.iR M).coh (k + 1) d = 0 := E1.injective (by rw [h1, hR, map_zero])
  obtain ⟨z, hz⟩ := ((AutomorphicCohomology.GroupCohomologySplitting.seq M).ex1 k _).1 hi
  have hzm : z ∈ gE x := gE_inj _ (AutomorphicCohomology.GroupCohomologySplitting.dl_injective M k) x (by rw [hz]; exact hdm)
  have hz0 : E0 z = 0 := by
    have := gE_map E0.toLinearMap x hzm
    rw [h0] at this
    exact (Submodule.mem_bot T).1 this
  have hz1 : z = 0 := E0.injective (by rw [hz0, map_zero])
  have hd0 : d = 0 := by rw [← hz, hz1, map_zero]
  exact (sub_eq_zero.1 hd0).symm

variable {M : Rep T G} {B : Rep T H} (p : H ≃* G × Multiplicative ℤ)
  (φ : EquivariantRepMap ((MonoidHom.fst G (Multiplicative ℤ)).comp p.toMonoidHom) M B) (hb : Function.Bijective φ.l)

def phA : EquivariantRepMap p.toMonoidHom (AutomorphicCohomology.GroupCohomologySplitting.rA M) B := ⟨φ.l, fun g x => φ.h g x⟩

def phB : EquivariantRepMap p.symm.toMonoidHom B (AutomorphicCohomology.GroupCohomologySplitting.rA M) :=
  ⟨(LinearEquiv.ofBijective φ.l hb).symm.toLinearMap, fun g x => by
    apply hb.1
    have e : ∀ z, φ.l ((LinearEquiv.ofBijective φ.l hb).symm z) = z := fun z =>
      (LinearEquiv.ofBijective φ.l hb).apply_symm_apply z
    refine (e _).trans ?_
    have h2 := φ.h (p.symm g) ((LinearEquiv.ofBijective φ.l hb).symm x)
    rw [e] at h2
    refine h2.symm.trans ?_
    show φ.l (M.ρ (p (p.symm g)).1 _) = _
    rw [p.apply_symm_apply]
    rfl⟩

def phE (i : ℕ) : groupCohomology (AutomorphicCohomology.GroupCohomologySplitting.rA M) i ≃ₗ[T] groupCohomology B i :=
  AutomorphicCohomology.ProductCohomologyBijection.cohEquiv p (phA p φ) (phB p φ hb)
    (fun x => (LinearEquiv.ofBijective φ.l hb).symm_apply_apply x)
    (fun x => (LinearEquiv.ofBijective φ.l hb).apply_symm_apply x) i

theorem inflationEquiv_coh_apply (i : ℕ) (x : groupCohomology M i) :
    phE p φ hb i ((AutomorphicCohomology.GroupCohomologySplitting.rI M).coh i x) = φ.coh i x :=
  coh_comp (AutomorphicCohomology.GroupCohomologySplitting.rI M) (phA p φ) φ (fun _ => rfl) (fun _ => rfl) i x

include hb in
theorem infl_inj (i : ℕ) : Function.Injective (φ.coh i) := by
  intro a b h
  rw [← inflationEquiv_coh_apply p φ hb, ← inflationEquiv_coh_apply p φ hb] at h
  have h2 := congrArg ((AutomorphicCohomology.GroupCohomologySplitting.rR M).coh i) ((phE p φ hb i).injective h)
  rwa [AutomorphicCohomology.GroupCohomologySplitting.res_inf, AutomorphicCohomology.GroupCohomologySplitting.res_inf] at h2

include hb in
theorem infl_onto {ι : Type} (x : ι → T) (i : ℕ)
    (h0 : i = 0 ∨ (gE x : Submodule T (groupCohomology M (i - 1))) = ⊥)
    {y : groupCohomology B i} (hy : y ∈ gE x) : ∃ u, u ∈ gE x ∧ φ.coh i u = y := by
  let y' := (phE p φ hb i).symm y
  have hy' : y' ∈ gE x := gE_map (phE p φ hb i).symm.toLinearMap x hy
  refine ⟨(AutomorphicCohomology.GroupCohomologySplitting.rR M).coh i y', gE_map _ x hy', ?_⟩
  have key : (AutomorphicCohomology.GroupCohomologySplitting.rI M).coh i ((AutomorphicCohomology.GroupCohomologySplitting.rR M).coh i y') = y' := by
    cases i with
    | zero => exact inf_zero M y'
    | succ k =>
      exact inf_succ M x k (h0.resolve_left (Nat.succ_ne_zero k)) hy'
  rw [← inflationEquiv_coh_apply p φ hb, key]
  exact (phE p φ hb i).apply_symm_apply y

theorem infl_nat (ψ : M ⟶ M) (ψ' : B ⟶ B) (h : ∀ v, φ.l (ψ.hom v) = ψ'.hom (φ.l v)) (i : ℕ) (x : groupCohomology M i) :
    φ.coh i (((groupCohomology.functor T G i).map ψ).hom x) = ((groupCohomology.functor T H i).map ψ').hom (φ.coh i x) :=
  coh_sq (AutomorphicCohomology.ProductCohomologyBijection.toR ψ) φ φ (AutomorphicCohomology.ProductCohomologyBijection.toR ψ') (fun _ => rfl) h i x

end ArtinGaloisProofs.c4
end
