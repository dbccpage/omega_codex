import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.BlockDiagonal
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mem_inv_iff (V : WD x n) (y : Fin n → ℂ) : y ∈ V.inv ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w *ᵥ y = y := by
  simp [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem mem_inertiaInvariants_ker_iff (V : WD x n) (y : Fin n → ℂ) :
    y ∈ V.inertiaInvariantsKerMonodromy ↔ (∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w *ᵥ y = y) ∧ V.N *ᵥ y = 0 := by
  rw [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, mem_inv_iff]
  rfl

theorem sum_equivJ {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n}
    (hn : n = ∑ i, d i) (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ)
    (hsp : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤)
    (hj : ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w, U.ρ w * j i = LocalCorrespondence.LF.nrm (s i) w • (j i * (V i).ρ w)) :
    ∃ ψ : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), (∀ c, ψ c = ∑ i, j i *ᵥ c i) ∧
      (∀ c, U.N *ᵥ ψ c = ψ fun i => (V i).N *ᵥ c i) ∧
      ∀ w c, U.ρ w *ᵥ ψ c = ψ fun i => LocalCorrespondence.LF.nrm (s i) w • ((V i).ρ w *ᵥ c i) := by
  let f : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hf : ∀ c, f c = ∑ i, j i *ᵥ c i := fun c => by simp [f, LinearMap.sum_apply]
  have hs : Function.Surjective f := by
    refine LinearMap.range_eq_top.1 ?_
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single i b, ?_⟩
    rw [hf, Finset.sum_eq_single i (fun o _ ho => by simp [ho]) (by simp)]
    simp
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hn])).2 hs
  refine ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, hf, fun c => ?_, fun w c => ?_⟩
  · show U.N *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).1]
  · show U.ρ w *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).2 w, Matrix.smul_mulVec, Matrix.mulVec_smul]

theorem RF_eq_sum_of_isSum {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) (Φ : x.W) : InertiaInvariantFrobeniusRoots U Φ = ∑ i, (InertiaInvariantFrobeniusRoots (V i) Φ).map (LocalCorrespondence.LF.nrm (s i) Φ * ·) := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  obtain ⟨ψ, -, hN, hρ⟩ := sum_equivJ hn j hsp hj
  have hm : ∀ c, ψ c ∈ U.inertiaInvariantsKerMonodromy ↔ ∀ i, c i ∈ (V i).inertiaInvariantsKerMonodromy := fun c => by
    simp only [mem_inertiaInvariants_ker_iff, hN, hρ]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine ⟨fun w hw => ?_, ?_⟩
      · have := congrFun (ψ.injective ((h1 w hw).trans rfl)) i
        simpa [nrm_deg0 _ hw] using this
      · have := congrFun (ψ.injective (h2.trans (map_zero ψ).symm)) i
        simpa using this
    · intro h
      refine ⟨fun w hw => ?_, ?_⟩
      · congr 1; funext i; rw [nrm_deg0 _ hw, one_smul, (h i).1 w hw]
      · rw [show (fun i => (V i).N *ᵥ c i) = 0 from funext fun i => (h i).2, map_zero]
  let E : (∀ i, (V i).inertiaInvariantsKerMonodromy) ≃ₗ[ℂ] U.inertiaInvariantsKerMonodromy :=
    { toFun := fun c => ⟨ψ fun i => (c i).1, (hm _).2 fun i => (c i).2⟩
      map_add' := fun a b => Subtype.ext (map_add ψ (fun i => (a i).1) fun i => (b i).1)
      map_smul' := fun z a => Subtype.ext (map_smul ψ z fun i => (a i).1)
      invFun := fun a i => ⟨ψ.symm a.1 i, (hm (ψ.symm a.1)).1 (by rw [LinearEquiv.apply_symm_apply]; exact a.2) i⟩
      left_inv := fun c => by
        funext i
        exact Subtype.ext (congrFun (ψ.symm_apply_apply fun i => (c i).1) i)
      right_inv := fun a => Subtype.ext (ψ.apply_symm_apply a.1) }
  let T : ∀ i, (V i).inertiaInvariantsKerMonodromy →ₗ[ℂ] (V i).inertiaInvariantsKerMonodromy := fun i =>
    LocalCorrespondence.LF.nrm (s i) Φ • ((V i).ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN (V i) Φ)
  have hT : ((U.ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN U Φ)) =
      E.conj (LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i) := by
    refine LinearMap.ext fun a => Subtype.ext ?_
    show U.ρ Φ *ᵥ a.1 = ψ fun i => LocalCorrespondence.LF.nrm (s i) Φ • ((V i).ρ Φ *ᵥ ψ.symm a.1 i)
    conv_lhs => rw [← ψ.apply_symm_apply a.1]
    rw [hρ]
  unfold InertiaInvariantFrobeniusRoots
  rw [hT, LinearEquiv.charpoly_conj, charpoly_pi_comp_proj,
    Polynomial.roots_prod _ _ (Monic.ne_zero (monic_prod_of_monic _ _ fun i _ => LinearMap.charpoly_monic _))]
  rw [Finset.sum_eq_multiset_sum]
  simp only [Multiset.bind, Multiset.join]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  exact roots_smul _ (nrm_ne' _ _)

end wd
end ArtinGaloisProofs.a12_b41
