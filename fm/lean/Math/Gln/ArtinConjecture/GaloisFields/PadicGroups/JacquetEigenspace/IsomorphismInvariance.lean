import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.BlockMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceIsoInvariance
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem diag_lev (i : ℕ) (d : Fin n → x.Kˣ) : IsLev i (diagonalGL₂ d) := fun a b h => by
  have hne : a ≠ b := fun e => by subst e; tauto
  exact Matrix.diagonal_apply_ne _ hne

theorem out_stable {i : ℕ} (τ : LocalCorrespondence.Irr x n) {l : GL (Fin n) x.K} (hl : IsLev i l)
    {h : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i}
    (hh : h ∈ MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (l : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i))
    {v : τ.V} (hv : v ∈ JacquetKernel τ i) : τ.π (Quotient.out h) v ∈ JacquetKernel τ i := by
  obtain ⟨k, rfl⟩ := hh
  obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) (k.1 * l)
  show τ.π (Quotient.out ((k.1 * l : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i)) v ∈ JacquetKernel τ i
  rw [hk']
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  exact ArtinGaloisProofs.f43.jacquetKernel_le_comap_levi τ (ArtinGaloisProofs.f43.mem_integralLevi_iff.1 k.2).1
    (ArtinGaloisProofs.f43.jacquetKernel_le_comap_levi τ hl (ArtinGaloisProofs.f43.jacquetKernel_le_comap_levi τ (ArtinGaloisProofs.f43.mem_integralLevi_iff.1 k'.2).1 hv))

theorem hecke_congr_of_mk_eq {i : ℕ} (τ : LocalCorrespondence.Irr x n) (χ : x.K →*₀ ℂ) {l : GL (Fin n) x.K} (hl : IsLev i l) {a b : τ.V}
    (hab : (Submodule.Quotient.mk a : Jac τ i) = Submodule.Quotient.mk b) : hk τ i χ l a = hk τ i χ l b := by
  refine finsum_mem_congr rfl fun h hh => ?_
  congr 1
  rw [Submodule.Quotient.eq] at hab ⊢
  rw [← map_sub]
  exact out_stable τ hl hh hab

theorem map_sum_mem {α M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (f : M ≃ₗ[ℂ] N)
    (s : Set α) (g : α → M) : f (∑ᶠ a ∈ s, g a) = ∑ᶠ a ∈ s, f (g a) :=
  (f.toAddEquiv.map_finsum _).trans (finsum_congr fun a => f.toAddEquiv.map_finsum _)

section transport
variable {σ τ : LocalCorrespondence.Irr x n} (e : σ.V ≃ₗ[ℂ] τ.V) (he : ∀ g a, τ.π g (e a) = e (σ.π g a))
include he

theorem map_jacquetKernel (i : ℕ) : (JacquetKernel σ i).map (e : σ.V →ₗ[ℂ] τ.V) = JacquetKernel τ i := by
  rw [JacquetKernel, Submodule.map_span]
  refine congrArg _ (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨u, a, rfl⟩, rfl⟩
    exact ⟨u, e a, by rw [LinearEquiv.coe_coe, map_sub, he]⟩
  · rintro ⟨u, b, rfl⟩
    exact ⟨_, ⟨u, e.symm b, rfl⟩, by rw [LinearEquiv.coe_coe, map_sub, ← he, e.apply_symm_apply]⟩

def jEquiv (i : ℕ) : Jac σ i ≃ₗ[ℂ] Jac τ i := Submodule.Quotient.equiv _ _ e (map_jacquetKernel e he i)

theorem jEquiv_mk (i : ℕ) (a : σ.V) :
    jEquiv e he i (Submodule.Quotient.mk a) = Submodule.Quotient.mk (e a) := rfl

theorem map_jacquetEigenspace (i : ℕ) (χ : x.K →*₀ ℂ) : (JacquetModuleEigenspace σ i χ).map (jEquiv e he i : Jac σ i →ₗ[ℂ] Jac τ i) = JacquetModuleEigenspace τ i χ := by
  rw [JacquetModuleEigenspace, Submodule.map_span]
  refine congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨a, rfl, ha⟩, rfl⟩
    refine ⟨e a, rfl, fun l hl => ?_⟩
    rw [he, ← jEquiv_mk e he, ha l hl, map_smul, jEquiv_mk]
  · rintro ⟨b, rfl, hb⟩
    refine ⟨_, ⟨e.symm b, rfl, fun l hl => (jEquiv e he i).injective ?_⟩, ?_⟩
    · rw [map_smul, jEquiv_mk, jEquiv_mk, ← he, e.apply_symm_apply, hb l hl]
    · rw [LinearEquiv.coe_coe, jEquiv_mk, e.apply_symm_apply]

theorem jacquetEquiv_heckeOnJacquet {i : ℕ} (χ : x.K →*₀ ℂ) {l : GL (Fin n) x.K} (hl : IsLev i l) (y : Jac σ i) :
    jEquiv e he i (hkQ σ i χ l y) = hkQ τ i χ l (jEquiv e he i y) := by
  have h0 : hkQ τ i χ l (jEquiv e he i y) = hk τ i χ l (e (Quotient.out y)) := by
    refine hecke_congr_of_mk_eq τ χ hl ?_
    rw [← jEquiv_mk e he]
    exact (Quotient.out_eq _).trans (congrArg _ (Quotient.out_eq y).symm)
  rw [h0]
  show jEquiv e he i (hk σ i χ l (Quotient.out y)) = _
  rw [hk, hk, map_sum_mem]
  refine finsum_mem_congr rfl fun h _ => ?_
  rw [map_smul, jEquiv_mk, he]

theorem genEigenvector_jacquetEquiv_iff {i : ℕ} (χ : x.K →*₀ ℂ) {l : GL (Fin n) x.K} (hl : IsLev i l) (c : ℂ) (y : Jac σ i) :
    GEv (hkQ τ i χ l) c (jEquiv e he i y) ↔ GEv (hkQ σ i χ l) c y := by
  have key : Function.Semiconj (jEquiv e he i) (fun u => hkQ σ i χ l u - c • u)
      (fun u => hkQ τ i χ l u - c • u) := fun u => by
    simp only [map_sub, map_smul, jacquetEquiv_heckeOnJacquet e he χ hl]
  refine exists_congr fun m => ?_
  rw [← (key.iterate_right m).eq y, LinearEquiv.map_eq_zero_iff]

theorem map_jacquetGenEigenspace (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) :
    (JacquetGenEigenspace σ ϖ χ i A B).map (jEquiv e he i : Jac σ i →ₗ[ℂ] Jac τ i) = JacquetGenEigenspace τ ϖ χ i A B := by
  have hJ : ∀ y, jEquiv e he i y ∈ JacquetModuleEigenspace τ i χ ↔ y ∈ JacquetModuleEigenspace σ i χ := fun y => by
    rw [← map_jacquetEigenspace e he i χ, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  have hP : ∀ j y, GEv (hkQ τ i χ (lp j ϖ)) (chP (n := n) ϖ i A j) (jEquiv e he i y) ↔
      GEv (hkQ σ i χ (lp j ϖ)) (chP (n := n) ϖ i A j) y := fun j y => genEigenvector_jacquetEquiv_iff e he χ (diag_lev i _) _ y
  have hM : ∀ j y, GEv (hkQ τ i χ (lm i j ϖ)) (chM ϖ i B j) (jEquiv e he i y) ↔
      GEv (hkQ σ i χ (lm i j ϖ)) (chM ϖ i B j) y := fun j y => genEigenvector_jacquetEquiv_iff e he χ (diag_lev i _) _ y
  rw [JacquetGenEigenspace, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(hJ y).2 h1, fun j a b => (hP j y).2 (h2 j a b), fun j a b => (hM j y).2 (h3 j a b)⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨y, rfl⟩ := (jEquiv e he i).surjective z
    exact ⟨y, ⟨(hJ y).1 h1, fun j a b => (hP j y).1 (h2 j a b), fun j a b => (hM j y).1 (h3 j a b)⟩, rfl⟩

end transport
end ArtinGaloisProofs.GenEigenspaceIsoInvariance

namespace ArtinGalois.PrincipalSeriesJacquet

theorem genEigenspaceDimIsoInvariant_holds : ArtinGalois.PrincipalSeriesJacquet.GenEigenspaceDimIsoInvariant := by
  unfold ArtinGalois.PrincipalSeriesJacquet.GenEigenspaceDimIsoInvariant
  intro x n i c σ τ h _ _ ϖ χ _ A B
  obtain ⟨e, he⟩ := h
  have he' : ∀ g a, τ.π g (e a) = e (σ.π g a) := fun g a => by simpa using he g a
  rw [← ArtinGaloisProofs.GenEigenspaceIsoInvariance.map_jacquetGenEigenspace e he' ϖ χ i A B]
  exact (LinearEquiv.finrank_map_eq (ArtinGaloisProofs.GenEigenspaceIsoInvariance.jEquiv e he' i) _).symm

end ArtinGalois.PrincipalSeriesJacquet
