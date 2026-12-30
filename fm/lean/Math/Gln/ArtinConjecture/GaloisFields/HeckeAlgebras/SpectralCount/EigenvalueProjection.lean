import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.FiniteSubsum
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.B3spec

theorem proj {G X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
    (ρ : G → X →ₗ[ℂ] X) {r : ℕ} (p : Fin r → Submodule ℂ X) (hp : iSupIndep p) (hinv : ∀ y, Inv ρ (p y))
    (φ : V →ₗ[ℂ] X) (hφ : ∀ v, φ v ∈ ⨆ y, p y) :
    ∃ φs : Fin r → (V →ₗ[ℂ] X), (∀ y v, φs y v ∈ p y) ∧ φ = ∑ y, φs y ∧
      ∀ g (c : ℂ) (A : V →ₗ[ℂ] V), (∀ v, ρ g (φ v) = c • φ (A v)) → ∀ y v, ρ g (φs y v) = c • φs y (A v) := by
  let L : (Π₀ y, p y) →ₗ[ℂ] X := DFinsupp.lsum ℕ (fun y => (p y).subtype)
  have hinj : Function.Injective L := hp.dfinsupp_lsum_injective
  have hr : ∀ v, φ v ∈ LinearMap.range L := fun v => by
    rw [← Submodule.iSup_eq_range_dfinsupp_lsum]; exact hφ v
  let e := LinearEquiv.ofInjective L hinj
  let ψ : V →ₗ[ℂ] (Π₀ y, p y) := e.symm.toLinearMap ∘ₗ (φ.codRestrict (LinearMap.range L) hr)
  have hψ : ∀ v, L (ψ v) = φ v := fun v => by
    have h1 : e (ψ v) = ⟨φ v, hr v⟩ := by
      show e (e.symm _) = _
      rw [LinearEquiv.apply_symm_apply]; rfl
    have h2 := congrArg Subtype.val h1
    simpa [e] using h2
  have hLs : L = ∑ y, (p y).subtype ∘ₗ DFinsupp.lapply y := by
    refine DFinsupp.lhom_ext' (fun i => ?_)
    ext x
    simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, LinearMap.coe_sum, Finset.sum_apply,
      DFinsupp.lapply_apply, Submodule.subtype_apply, L, DFinsupp.lsum_single]
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [DFinsupp.single_eq_of_ne hb]; rfl)
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  refine ⟨fun y => (p y).subtype ∘ₗ (DFinsupp.lapply y) ∘ₗ ψ, fun y v => (ψ v y).2, ?_, ?_⟩
  · ext v
    rw [← hψ v, hLs]
    simp
  · intro g c A h y v
    let M : (Π₀ y, p y) →ₗ[ℂ] (Π₀ y, p y) :=
      DFinsupp.mapRange.linearMap (fun y => (ρ g).restrict (hinv y g))
    have hM : L ∘ₗ M = ρ g ∘ₗ L := by
      refine DFinsupp.lhom_ext' (fun i => ?_)
      ext x
      simp [L, M]
    have key : M (ψ v) = c • ψ (A v) := hinj (by
      rw [← LinearMap.comp_apply L M, hM, LinearMap.comp_apply, hψ, map_smul, hψ, h])
    have h3 := congrArg Subtype.val (DFunLike.congr_fun key y)
    simpa [M] using h3

theorem filt {M Y β ι : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup Y] [Module ℂ Y]
    (T : β → M →ₗ[ℂ] Y) (e : M →ₗ[ℂ] Y) (he : Function.Injective e)
    (W : ι → Submodule ℂ M) (lam : ι → β → ℂ) (P Bd : Finset ι) (wit : ι → β)
    (hW : ∀ i ∈ P, ∀ j ∈ Bd, ∀ x ∈ W i, T (wit j) x = lam i (wit j) • e x)
    (φ : M) (c : ι → ℂ) (hc : ∀ j ∈ Bd, T (wit j) φ = c j • e φ ∧ c j ≠ lam j (wit j))
    (hφ : φ ∈ ⨆ i ∈ P, W i) : φ ∈ ⨆ i ∈ P \ Bd, W i := by
  have main : ∀ D : Finset ι, D ⊆ Bd → ∃ s : ℂ, s ≠ 0 ∧ s • φ ∈ ⨆ i ∈ P \ D, W i := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_ne_zero, by simpa using hφ⟩
    | insert j D hj ih =>
      intro hD
      obtain ⟨s, hs, hsφ⟩ := ih ((Finset.subset_insert j D).trans hD)
      have hjB : j ∈ Bd := hD (Finset.mem_insert_self j D)
      obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hsφ
      set b := wit j
      let z : M := ∑ i ∈ P \ D, (lam i b - lam j b) • (μ i : M)
      have hz : z ∈ ⨆ i ∈ P \ insert j D, W i := by
        refine Submodule.sum_mem _ (fun i hi => ?_)
        by_cases hij : i = j
        · subst hij; simp
        · have hi' : i ∈ P \ insert j D := by
            simp only [Finset.mem_sdiff, Finset.mem_insert] at hi ⊢; tauto
          exact Submodule.smul_mem _ _ ((le_iSup₂ (f := fun i (_ : i ∈ P \ insert j D) => W i) i hi') (μ i).2)
      have hez : e z = T b (s • φ) - lam j b • e (s • φ) := by
        rw [← hμ]
        simp only [z, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hiP : i ∈ P := (Finset.mem_sdiff.1 hi).1
        rw [hW i hiP j hjB _ (μ i).2, sub_smul]
      have h2 : e z = e ((s * (c j - lam j b)) • φ) := by
        rw [hez, map_smul, (hc j hjB).1, map_smul, map_smul, smul_smul, smul_smul, ← sub_smul, mul_sub, mul_comm s (c j), mul_comm s (lam j b)]
      refine ⟨s * (c j - lam j b), mul_ne_zero hs (sub_ne_zero.2 (hc j hjB).2), ?_⟩
      rw [← he h2]; exact hz
  obtain ⟨s, hs, h⟩ := main Bd subset_rfl
  have := Submodule.smul_mem _ s⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

end ArtinGaloisProofs.B3spec
