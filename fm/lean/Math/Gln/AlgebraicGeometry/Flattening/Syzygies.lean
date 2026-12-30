import Gln.AlgebraicGeometry.Flattening.Saturation

open MvPolynomial TensorProduct

universe u

namespace FlatteningTheory

namespace Syz

variable {A : Type u} [CommRing A]

lemma ker_lTensor {G F Q : Type u} [AddCommGroup G] [Module A G] [AddCommGroup F] [Module A F]
    [AddCommGroup Q] [Module A Q] [Module.Flat A Q] (Φ : G →ₗ[A] F) (p : F →ₗ[A] Q)
    (hp : Function.Surjective p) (H : LinearMap.ker p = LinearMap.range Φ)
    (O : Type u) [AddCommGroup O] [Module A O] (y : O ⊗[A] G) (hy : Φ.lTensor O y = 0) :
    ∃ x, (LinearMap.ker Φ).subtype.lTensor O x = y := by
  have hi := LinearMap.lTensor_injective_of_exact_of_flat p hp (LinearMap.range Φ).subtype
    (Submodule.subtype_injective _) (H ▸ p.exact_subtype_ker_map) O
  have he : Function.Exact (LinearMap.ker Φ).subtype Φ.rangeRestrict :=
    Φ.ker_rangeRestrict ▸ Φ.rangeRestrict.exact_subtype_ker_map
  refine (lTensor_exact O he Φ.surjective_rangeRestrict y).1 (hi ?_)
  rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  exact hy

variable (n r : ℕ) (A) (O : Type u) [CommRing O] [Algebra A O]

noncomputable def T : O ⊗[A] Fr n r A ≃ₗ[O] Fr n r O :=
  (TensorProduct.piRight A O O fun _ : Fin r => MvPolynomial (Fin n) A).trans
    (LinearEquiv.piCongrRight fun _ => (algebraTensorAlgEquiv A O).toLinearEquiv)

lemma T_tmul (o : O) (w : Fr n r A) : T A n r O (o ⊗ₜ w) = o • fmap (algebraMap A O) w := by
  funext i
  simp [T, fmap]

variable {A n r O}

lemma nat {s : ℕ} (l : Fin s → Fr n r A) (y : O ⊗[A] Fr n s A) :
    T A n r O (((Fintype.linearCombination (MvPolynomial (Fin n) A) l).restrictScalars A).lTensor O y)
      = ∑ j, T A n s O y j • fmap (algebraMap A O) (l j) := by
  induction y with
  | tmul o w =>
    rw [LinearMap.lTensor_tmul, T_tmul, T_tmul, LinearMap.restrictScalars_apply,
      Fintype.linearCombination_apply, fmap_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [fmap_smul, Pi.smul_apply, smul_assoc]; rfl
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma lTensor_mem_baseChange (Z : Sub n r A) (N : Submodule A (Fr n r A)) (h : ∀ w ∈ N, w ∈ Z) (x : O ⊗[A] N) :
    T A n r O (N.subtype.lTensor O x) ∈ bc (algebraMap A O) Z := by
  induction x with
  | tmul o w =>
    rw [LinearMap.lTensor_tmul, T_tmul]
    exact const_smul_mem₂ _ (freeMap_mem_baseChange _ (h _ w.2))
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

lemma step {s : ℕ} (Φ : Fr n s A →ₗ[MvPolynomial (Fin n) A] Fr n r A) (L : Sub n r A)
    (hL : LinearMap.range Φ = L) (hF : FlatQ L) (y : O ⊗[A] Fr n s A)
    (hy : (Φ.restrictScalars A).lTensor O y = 0) :
    ∃ x, (LinearMap.ker (Φ.restrictScalars A)).subtype.lTensor O x = y :=
  have : Module.Flat A (Fr n r A ⧸ L) := hF
  ker_lTensor (Φ.restrictScalars A) (L.mkQ.restrictScalars A) L.mkQ_surjective
    (by rw [LinearMap.ker_restrictScalars, LinearMap.range_restrictScalars, Submodule.ker_mkQ, hL])
    O y hy

lemma step' {s : ℕ} (Φ : Fr n s A →ₗ[MvPolynomial (Fin n) A] Fr n r A) (L : Sub n r A)
    (hL : LinearMap.range Φ = L) (hF : FlatQ L) (y : O ⊗[A] Fr n s A)
    (hy : T A n r O ((Φ.restrictScalars A).lTensor O y) = 0) :
    T A n s O y ∈ bc (algebraMap A O) (LinearMap.ker Φ) := by
  obtain ⟨x, hx⟩ := step Φ L hL hF y ((T A n r O).map_eq_zero_iff.1 hy)
  have h := lTensor_mem_baseChange (LinearMap.ker Φ) (LinearMap.ker (Φ.restrictScalars A)) (fun w hw => hw) x
  rwa [hx] at h

lemma main {s : ℕ} (l : Fin s → Fr n r A) (hF : FlatQ (Submodule.span _ (Set.range l) : Sub n r A))
    (z : Fr n s O) (hz : ∑ j, z j • fmap (algebraMap A O) (l j) = 0) : z ∈ bc (algebraMap A O)
      (LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) A) l)) := by
  obtain ⟨y, rfl⟩ := (T A n s O).surjective z
  exact step' _ _ (Fintype.range_linearCombination _ l) hF y ((nat l y).trans hz)

end Syz

theorem rowSyz : SyzygiesBaseChange.{u} := fun _ _ _ _ _ _ _ φ l hF z hz =>
  let _ := φ.toAlgebra
  Syz.main l hF z hz

end FlatteningTheory
