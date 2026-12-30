import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.Syzygies
import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.Naturality
set_option autoImplicit false
open scoped BigOperators TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SemilinearTraceIntegrality
open ArtinGalois.FA Module

section ToSO
variable {B : Type} [CommRing B] {j : ℕ} {P : Fin j → Polynomial B} {γB : B →+* B}
  {hinv : ∀ k, (P k).map γB = P k}

def restrictScalarsSemilinearObject {M : Type} [AddCommGroup M] [Module (B1 P) M] [Module B M] [IsScalarTower B (B1 P) M]
    (u : M →ₛₗ[relationAlgebraMap P γB hinv] M) : SO γB j M where
  a k := (LinearMap.lsmul (B1 P) M (yv P k)).restrictScalars B
  u := { toFun := u, map_add' := u.map_add, map_smul' := fun b x => by
          rw [← algebraMap_smul (B1 P) b x, u.map_smulₛₗ, relationAlgebraMap_algebraMap, algebraMap_smul] }
  ca k l x := by simp [smul_smul, mul_comm]
  cu k x := by simp [relationAlgebraMap_generator]

end ToSO

section Good
variable {B S K : Type} [CommRing B] [CommRing S] [Algebra B S] [CommRing K] {γB : B →+* B}
  {σ : S →+* S} (hσ : ∀ x, σ (algebraMap B S x) = algebraMap B S (γB x)) {j : ℕ}
  (π : S →+* K) (d' : Fin j → S →+ K)

lemma good_free (htr : TwistedTraceBasisIndependent) [Nontrivial S] (hd' : ∀ l, IsDer π (d' l))
    (hπσ : ∀ x, π (σ x) = π x) {R0 : Type} [CommRing R0] (πB : B →+* R0) (ψ : R0 →+* K)
    (hπ : ∀ x, π (algebraMap B S x) = ψ (πB x)) (d : Fin j → B →+ R0)
    (hd : ∀ l x, d' l (algebraMap B S x) = ψ (d l x)) {M : Type} [AddCommGroup M] [Module B M]
    [Module.Free B M] [Module.Finite B M] (O : SO γB j M) {n : ℕ} (b : Basis (Fin n) S (S ⊗[B] M)) :
    ∃ z, TwistedTraceInBasis π d' (bcO hσ O) b = ψ z := by
  let b0 := (Module.Free.chooseBasis B M).reindex (Fintype.equivFin _)
  rw [Tv_eq_of_basis_of_any_card htr π d' hd' hπσ (bcO hσ O) (Algebra.TensorProduct.basis S b0) b]
  refine ⟨Ttr d ((mx b0 O.u).map πB) (fun k => mx b0 (O.a k)), ?_⟩
  unfold TwistedTraceInBasis
  rw [mx_baseChange_eq_map b0 O.u (bcO hσ O).u (fun i => by simp [bcO, uT_tmul_eq_tmul])]
  have ha : (fun k => mx (Algebra.TensorProduct.basis S b0) ((bcO hσ O).a k)) =
      fun k => (mx b0 (O.a k)).map (algebraMap B S) :=
    funext fun k => mx_baseChange_eq_map b0 _ _ (fun i => by simp [bcO, LinearMap.baseChange_tmul])
  rw [ha]
  exact Ttr_nat πB π ψ hπ d d' hd _ _

lemma good_step (htr : TwistedTraceBasisIndependent) [IsLocalRing S] [Module.Flat B S] (hd' : ∀ l, IsDer π (d' l))
    (hπσ : ∀ x, π (σ x) = π x) {R0 : Type} [CommRing R0] (πB : B →+* R0) (ψ : R0 →+* K)
    (hπ : ∀ x, π (algebraMap B S x) = ψ (πB x)) (d : Fin j → B →+ R0)
    (hd : ∀ l x, d' l (algebraMap B S x) = ψ (d l x))
    {K' F K'' : Type} [AddCommGroup K'] [Module B K'] [AddCommGroup F] [Module B F]
    [AddCommGroup K''] [Module B K''] [Module.Free B F] [Module.Finite B F]
    (O' : SO γB j K') (O : SO γB j F) (O'' : SO γB j K'') (fi : K' →ₗ[B] F) (gi : F →ₗ[B] K'')
    (hf : Function.Injective fi) (hg : Function.Surjective gi) (hfg : Function.Exact fi gi)
    (hfa : ∀ k y, fi (O'.a k y) = O.a k (fi y)) (hfu : ∀ y, fi (O'.u y) = O.u (fi y))
    (hga : ∀ k x, gi (O.a k x) = O''.a k (gi x)) (hgu : ∀ x, gi (O.u x) = O''.u (gi x))
    [Module.Free S (S ⊗[B] K'')] :
    Module.Free S (S ⊗[B] K') ∧ Module.Finite S (S ⊗[B] K') ∧
      ((∀ n (b : Basis (Fin n) S (S ⊗[B] K')), ∃ z, TwistedTraceInBasis π d' (bcO hσ O') b = ψ z) →
        ∀ m (b : Basis (Fin m) S (S ⊗[B] K'')), ∃ z, TwistedTraceInBasis π d' (bcO hσ O'') b = ψ z) := by
  have hfS : Function.Injective (fi.baseChange S) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap fi hf
  have hgS : Function.Surjective (gi.baseChange S) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective S hg
  have hfgS : Function.Exact (fi.baseChange S) (gi.baseChange S) := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact S hfg hg
  obtain ⟨s, hs⟩ := exists_sec (gi.baseChange S) hgS
  obtain ⟨hfree, hfin⟩ := free_split (fi.baseChange S) (gi.baseChange S) s hfS hfgS hs
  refine ⟨hfree, hfin, fun hgood m b => ?_⟩
  let b' := Module.finBasis S (S ⊗[B] K')
  have hadd := Tv_splitB_eq_add (fi.baseChange S) (gi.baseChange S) s hfS hfgS hs htr π d' hd'
    (bcO hσ O') (bcO hσ O) (bcO hσ O'') (baseChange_commutes_with_operators hσ O' O fi hfa) (baseChange_comm_bcO_u hσ O' O fi hfu)
    (baseChange_commutes_with_operators hσ O O'' gi hga) (baseChange_comm_bcO_u hσ O O'' gi hgu) b' b
  obtain ⟨z1, h1⟩ := good_free hσ π d' htr hd' hπσ πB ψ hπ d hd O
    ((splitB (fi.baseChange S) (gi.baseChange S) s hfS hfgS hs b' b).reindex finSumFinEquiv)
  obtain ⟨z2, h2⟩ := hgood _ b'
  exact ⟨z1 - z2, by rw [map_sub, ← h1, ← h2, hadd]; ring⟩

end Good
end ArtinGaloisProofs.SemilinearTraceIntegrality
