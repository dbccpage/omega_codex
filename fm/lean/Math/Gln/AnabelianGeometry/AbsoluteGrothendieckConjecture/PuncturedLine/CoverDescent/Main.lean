import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.AlgebraicallyClosedFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.AlgebraicGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.InvariantGaloisExtension

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open Polynomial
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem dn_lift {K : Type} [Field K] (Ω : Type) [Field Ω] [Algebra (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
    (σ : K ≃+* K) : ∃ (S : Ω ≃+* Ω) (τ : RatFunc K ≃+* RatFunc K),
    (∀ f : RatFunc K, S (algebraMap _ Ω f) = algebraMap _ Ω (τ f)) ∧
    ∀ q : K[X], τ (algebraMap K[X] _ q) = algebraMap K[X] _ (q.map (σ : K →+* K)) :=
  ⟨IsAlgClosure.equivOfEquiv Ω Ω (IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)), _,
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _,
    fun q => IsFractionRing.ringEquivOfRingEquiv_algebraMap (Polynomial.mapEquiv σ) q⟩

theorem dn_main : Dn_Cut := by
  intro K _ _ _ Ω _ _ _ _ _ m y Ω0 T h0 ht hy hT V hV γ hγ
  obtain ⟨L, h1, h2, h3, h4⟩ := dn_fld y T hT V hV
  let A : Algebra K[X] L := ((algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  have hA : ∀ q : K[X], ((algebraMap K[X] L q : L) : Ω) = algebraMap (RatFunc K) Ω (algebraMap K[X] _ q) :=
    fun _ => rfl
  have tw : IsScalarTower K[X] (RatFunc K) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hC : ∀ c : K, algebraMap (RatFunc K) Ω (algebraMap K[X] _ (C c)) = algebraMap K Ω c := fun c => by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  let k : Subfield K := Ω0.comap (algebraMap K Ω)
  have hk : (k : Set K).Infinite := Set.infinite_coe_iff.1 (inferInstanceAs (Infinite k))
  obtain ⟨P, hP, h5, h6⟩ := exists_polynomial_coeff_mem_subfield_roots_faithful (L := L) (k : Set K) hk fun c hc => by
    obtain ⟨σ, hσ, hσc⟩ := exists_ringEquiv_moves_transcendental k c fun ⟨p, hp, hpc⟩ => hc (mem_of_isAlgClosed_subfield_of_root Ω0 h0
      (p.map ((algebraMap K Ω).comp (algebraMap k K))) ((Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hp)
      (fun i => by rw [coeff_map]; exact (p.coeff i).2) (algebraMap K Ω c)
      (by rw [eval_map, ← hom_eval₂, ← aeval_def, hpc, map_zero]))
    obtain ⟨S, τ, h, hτ⟩ := dn_lift Ω σ
    have hK : ∀ c : K, S (algebraMap K Ω c) = algebraMap K Ω (σ c) := fun c => by
      rw [← hC, h, hτ, map_C, hC]; rfl
    have hX : τ RatFunc.X = RatFunc.X := by
      have := hτ X
      rwa [map_X, RatFunc.algebraMap_X] at this
    have hyy : ∀ c : Fin m, σ (y c) = y c := fun c => hσ _ (hy c)
    have e1 := h4 S τ σ h hK hX hyy
    have e2 := h4 S.symm τ.symm σ.symm (fun f => by rw [S.symm_apply_eq, h, τ.apply_symm_apply])
      (fun f => by rw [S.symm_apply_eq, hK, σ.apply_symm_apply]) (τ.symm_apply_eq.2 hX.symm)
      fun c => σ.symm_apply_eq.2 (hyy c).symm
    let s : L ≃+* L :=
      { toFun := fun z => ⟨S z, e2 z z.2⟩
        invFun := fun z => ⟨S.symm z, e1 z z.2⟩
        left_inv := fun z => Subtype.ext (S.symm_apply_apply _)
        right_inv := fun z => Subtype.ext (S.apply_symm_apply _)
        map_mul' := fun a b => Subtype.ext (S.map_mul _ _)
        map_add' := fun a b => Subtype.ext (S.map_add _ _) }
    refine ⟨s, σ, fun q => Subtype.ext ?_, hσ, hσc⟩
    show S ((algebraMap K[X] L q : L) : Ω) = _
    rw [hA, hA, h, hτ]
  have h7 : (γ : Ω ≃ₐ[RatFunc K] Ω).restrictNormal L = 1 := h6 _ fun x hx => by
    apply Subtype.ext
    refine (AlgEquiv.restrictNormal_commutes (γ : Ω ≃ₐ[RatFunc K] Ω) L x).trans (hγ _ ?_)
    refine mem_of_isAlgClosed_subfield_of_root Ω0 h0 (P.map (algebraMap L Ω)) ((Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hP)
      (fun i => ?_) _ (by rw [eval_map, eval₂_at_apply, hx, map_zero])
    obtain ⟨q, hq, h⟩ := h5 i
    rw [coeff_map, ← h]
    show ((algebraMap K[X] L q : L) : Ω) ∈ Ω0
    rw [hA, q.as_sum_support_C_mul_X_pow, map_sum, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, map_mul, hC, map_pow, map_pow, RatFunc.algebraMap_X]
    exact mul_mem (hq j) (pow_mem ht j)
  refine h3 γ fun z hz => ?_
  have := AlgEquiv.restrictNormal_commutes (γ : Ω ≃ₐ[RatFunc K] Ω) L ⟨z, hz⟩
  rw [h7] at this
  exact this.symm

end
end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
