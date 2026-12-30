import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.UnitaryGroupProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
set_option autoImplicit false
open scoped Matrix Classical

noncomputable section
namespace ArtinGaloisProofs.TypeAtPrimesAbove

theorem sum_single {I M : Type} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℂ M]
    (ψ : (I → ℂ) →ₗ[ℂ] M) (x : I → ℂ) : ψ x = ∑ i, x i • ψ (Pi.single i 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ ψ x]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem ex_single {I M : Type} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℂ M]
    (ψ : (I → ℂ) →ₗ[ℂ] M) (h : ψ ≠ 0) : ∃ i, ψ (Pi.single i 1) ≠ 0 := by
  by_contra! hc
  exact h (LinearMap.ext fun x => by rw [sum_single ψ x]; simp [hc])

theorem reindex_mulVec {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] (e : I ≃ n)
    (M : Matrix I I ℂ) (y : n → ℂ) : (Matrix.reindex e e M *ᵥ y) ∘ e = M *ᵥ (y ∘ e) := by
  have h := Matrix.submatrix_mulVec_equiv M y e.symm e.symm
  rw [Equiv.symm_symm] at h
  show (M.submatrix e.symm e.symm *ᵥ y) ∘ e = _
  rw [h]
  funext a; simp

theorem inj_fix {M K : Type} [AddCommGroup M] [Module ℂ M] [Group K] {d : ℕ}
    (ρ : K →* Matrix (Fin d) (Fin d) ℂ) (hρ : (Set.range ρ).Finite) (a : K → M →ₗ[ℂ] M)
    (j₁ j₂ : (Fin d → ℂ) →ₗ[ℂ] M) (h₁ : Function.Injective j₁) (h₂ : j₂ ≠ 0)
    (e₂ : ∀ k y, j₂ (ρ k *ᵥ y) = a k (j₂ y)) :
    ∃ (d' : ℕ) (ρ' : K → Matrix (Fin d') (Fin d') ℂ) (ι : (Fin d' → ℂ) →ₗ[ℂ] (Fin d → ℂ)),
      0 < d' ∧ Function.Injective (j₁ ∘ₗ ι) ∧ Function.Injective (j₂ ∘ₗ ι) ∧
      ∀ k y, ι (ρ' k *ᵥ y) = ρ k *ᵥ ι y := by
  let U : K →* (Matrix (Fin d) (Fin d) ℂ)ˣ := ρ.toHomUnits
  have hU : ∀ k, ((U k : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) = ρ k := fun k =>
    MonoidHom.coe_toHomUnits ρ k
  have hQ : Finite U.range := by
    have : Finite (Set.range ρ) := hρ.to_subtype
    refine Finite.of_injective (β := Set.range ρ)
      (fun q => ⟨(q.1 : Matrix (Fin d) (Fin d) ℂ), ?_⟩) ?_
    · obtain ⟨k, hk⟩ := q.2
      exact ⟨k, by rw [← hk, hU]⟩
    · intro p q h
      exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  let A : U.range →* Module.End ℂ (Fin d → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d)).toMonoidHom.comp ((Units.coeHom _).comp U.range.subtype)
  have hA : ∀ k x, A ⟨U k, ⟨k, rfl⟩⟩ x = ρ k *ᵥ x := fun k x => by
    show Matrix.toLinAlgEquiv' ((U k : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) x = _
    rw [Matrix.toLinAlgEquiv'_apply, hU]
  have hA' : ∀ q : U.range, ∃ k, ∀ x, A q x = ρ k *ᵥ x := fun q => by
    obtain ⟨k, hk⟩ := q.2
    refine ⟨k, fun x => ?_⟩
    have : q = ⟨U k, ⟨k, rfl⟩⟩ := Subtype.ext hk.symm
    rw [this, hA]
  obtain ⟨P, hP1, hP2, hP3⟩ := AutomorphicTensorProduct.avg_proj A (LinearMap.ker j₂) fun q v hv => by
    obtain ⟨k, hk⟩ := hA' q
    rw [hk, LinearMap.mem_ker, e₂, LinearMap.mem_ker.1 hv, map_zero]
  have hPP : ∀ x, P (P x) = P x := fun x => hP2 _ (hP1 x)
  let W : Submodule ℂ (Fin d → ℂ) := LinearMap.ker P
  have hWs : ∀ k, ∀ x ∈ W, ρ k *ᵥ x ∈ W := fun k x hx => by
    have := hP3 ⟨U k, ⟨k, rfl⟩⟩ x
    rw [hA, hA, LinearMap.mem_ker.1 hx, Matrix.mulVec_zero] at this
    exact this
  have hinj : ∀ x ∈ W, j₂ x = 0 → x = 0 := fun x hx h0 => by
    have := hP2 x (LinearMap.mem_ker.2 h0)
    rw [LinearMap.mem_ker.1 hx] at this
    exact this.symm
  have hWne : W ≠ ⊥ := fun hb => h₂ (LinearMap.ext fun x => by
    have h1 : x - P x ∈ W := by
      show P (x - P x) = 0
      rw [map_sub, hPP, sub_self]
    rw [hb, Submodule.mem_bot, sub_eq_zero] at h1
    rw [h1]; exact LinearMap.mem_ker.1 (hP1 x))
  let b := Module.finBasis ℂ W
  let ι : (Fin (Module.finrank ℂ W) → ℂ) →ₗ[ℂ] (Fin d → ℂ) := W.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hιW : ∀ y, ι y ∈ W := fun y => Submodule.coe_mem _
  have hιi : Function.Injective ι := Subtype.val_injective.comp b.equivFun.symm.injective
  let f : K → (Fin (Module.finrank ℂ W) → ℂ) →ₗ[ℂ] W := fun k =>
    LinearMap.codRestrict W ((Matrix.toLin' (ρ k)) ∘ₗ ι) fun y => by
      rw [LinearMap.comp_apply, Matrix.toLin'_apply]; exact hWs k _ (hιW y)
  refine ⟨Module.finrank ℂ W, fun k => LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ f k), ι,
    Nat.pos_of_ne_zero fun h0 => hWne (Submodule.finrank_eq_zero.1 h0), h₁.comp hιi, fun x y hxy => ?_,
    fun k y => ?_⟩
  · have e : ι x - ι y = 0 := by
      refine hinj _ (W.sub_mem (hιW x) (hιW y)) ?_
      rw [map_sub, sub_eq_zero]; exact hxy
    exact hιi (sub_eq_zero.1 e)
  · rw [LinearMap.toMatrix'_mulVec]
    show ((b.equivFun.symm (b.equivFun (f k y)) : W) : Fin d → ℂ) = _
    rw [LinearEquiv.symm_apply_apply]
    show (Matrix.toLin' (ρ k)) (ι y) = _
    rw [Matrix.toLin'_apply]

end ArtinGaloisProofs.TypeAtPrimesAbove
