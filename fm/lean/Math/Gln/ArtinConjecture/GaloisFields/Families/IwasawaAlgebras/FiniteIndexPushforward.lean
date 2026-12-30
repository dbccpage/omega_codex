import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Subgroup
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaPushforwardFinite
open ArtinSoluble

theorem slices_finite {p : ℕ} {W : Type} [CommGroup W] [TopologicalSpace W] [ArtinSoluble.IsFiniteZpModule p W]
    (W₀ : Subgroup W) [W₀.FiniteIndex] [ArtinSoluble.IsFiniteZpModule p W₀] (A : Type) [CommRing A] :
    ((ArtinSoluble.Iwasawa.push A (⟨W₀.subtype, continuous_subtype_val⟩ : W₀ →ₜ* W)).toRingHom).Finite := by
  classical
  obtain ⟨ι, r, w, -, hw, H⟩ := ArtinSoluble.Iwasawa.exists_slices (p := p)
    (⟨W₀.subtype, continuous_subtype_val⟩ : W₀ →ₜ* W) Subtype.val_injective
  have hι : Finite ι := by
    obtain ⟨e, -, he⟩ := H ℤ
    obtain ⟨δ, hδ⟩ := (ArtinSoluble.Iwasawa.integral_bijective (B := ℤ) (G := W₀)).2 (LocallyConstant.evalAddMonoidHom 1)
    let x : ι → Iwasawa ℤ W := fun i => e.symm (Pi.single i δ)
    have key : ∀ i j, ArtinSoluble.Iwasawa.integral (x i) (w j) = if j = i then 1 else 0 := by
      intro i j
      have h1 := he (x i) j 1
      rw [show w j * (1 : LocallyConstant W₀ ℤ).comap r = w j by ext; simp] at h1
      rw [← h1]
      simp only [x, AddEquiv.apply_symm_apply, Pi.single_apply]
      split_ifs
      · rw [hδ]; rfl
      · simp
    let u : ι → (W ⧸ W₀ → ℤ) := fun j q => w j q.out
    have hu : LinearIndependent ℤ u := by
      rw [linearIndependent_iff']
      intro s c hs i hi
      have h0 : ∑ j ∈ s, c j • w j = 0 := by
        ext g
        obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul W₀ g
        have e' : ∀ j, w j (g * h) = w j g := fun j => by rw [mul_comm]; exact hw j h g
        have h2 := congrFun hs (g : W ⧸ W₀)
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, u, hh, e'] at h2
        rw [← LocallyConstant.evalAddMonoidHom_apply g (∑ _ ∈ _, _), map_sum]
        simpa only [map_zsmul, LocallyConstant.evalAddMonoidHom_apply, LocallyConstant.zero_apply] using h2
      have h3 := congrArg (ArtinSoluble.Iwasawa.integral (x i)) h0
      rw [map_sum, map_zero] at h3
      simp only [map_zsmul, key, smul_eq_mul] at h3
      simpa [hi] using h3
    exact hu.finite_of_isNoetherian
  have := Fintype.ofFinite ι
  obtain ⟨e, he, -⟩ := H A
  let _ := ((ArtinSoluble.Iwasawa.push A (⟨W₀.subtype, continuous_subtype_val⟩ : W₀ →ₜ* W)).toRingHom).toAlgebra
  let y : ι → Iwasawa A W := fun i => e.symm (Pi.single i 1)
  have hx : ∀ x, x = ∑ i, ArtinSoluble.Iwasawa.push A (⟨W₀.subtype, continuous_subtype_val⟩ : W₀ →ₜ* W) (e x i) * y i := by
    intro x
    apply e.injective
    funext j
    rw [map_sum, Finset.sum_apply]
    simp only [he, y, AddEquiv.apply_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  show Module.Finite _ _
  refine ⟨⟨Finset.univ.image y, eq_top_iff.2 fun x _ => ?_⟩⟩
  rw [hx x]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ (e x i) (Submodule.subset_span (by simp))

end ArtinGaloisProofs.IwasawaPushforwardFinite
