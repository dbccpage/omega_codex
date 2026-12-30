import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.SplitExactSequence
set_option autoImplicit false
open scoped BigOperators TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SemilinearTraceIntegrality
open ArtinGalois.FA Module

section BC
variable {B S : Type} [CommRing B] [CommRing S] [Algebra B S] {γB : B →+* B} {σ : S →+* S}
  (hσ : ∀ x, σ (algebraMap B S x) = algebraMap B S (γB x))
variable {N : Type} [AddCommGroup N] [Module B N]

variable (σ) in
def semilinearTmulHom (u : N →ₛₗ[γB] N) (s : S) : N →+ S ⊗[B] N :=
  (TensorProduct.mk B S N (σ s)).toAddMonoidHom.comp u.toAddMonoidHom

lemma uIn_apply (u : N →ₛₗ[γB] N) (s : S) (n : N) : semilinearTmulHom σ u s n = σ s ⊗ₜ u n := rfl

variable (σ) in
def semilinearTmulBiadditive (u : N →ₛₗ[γB] N) : S →+ N →+ S ⊗[B] N :=
  AddMonoidHom.mk' (fun s => semilinearTmulHom σ u s) (by intro x y; ext n; simp [uIn_apply, TensorProduct.add_tmul])

def uAdd (u : N →ₛₗ[γB] N) : S ⊗[B] N →+ S ⊗[B] N :=
  TensorProduct.liftAddHom (semilinearTmulBiadditive σ u)
    (by
      intro r s n
      simp only [semilinearTmulBiadditive, AddMonoidHom.mk'_apply, uIn_apply, map_smulₛₗ]
      rw [Algebra.smul_def, map_mul, hσ, ← Algebra.smul_def, TensorProduct.smul_tmul])

lemma uAdd_tmul (u : N →ₛₗ[γB] N) (s : S) (n : N) : uAdd hσ u (s ⊗ₜ n) = σ s ⊗ₜ u n := by
  simp [uAdd, TensorProduct.liftAddHom_tmul, semilinearTmulBiadditive, uIn_apply]

def uT (u : N →ₛₗ[γB] N) : S ⊗[B] N →ₛₗ[σ] S ⊗[B] N where
  toFun := uAdd hσ u
  map_add' := map_add _
  map_smul' t x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s n => rw [TensorProduct.smul_tmul', uAdd_tmul, uAdd_tmul, smul_eq_mul, map_mul,
        TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

lemma uT_tmul_eq_tmul (u : N →ₛₗ[γB] N) (s : S) (n : N) : uT hσ u (s ⊗ₜ n) = σ s ⊗ₜ u n :=
  uAdd_tmul hσ u s n

variable {j : ℕ}

def bcO (O : SO γB j N) : SO σ j (S ⊗[B] N) where
  a k := (O.a k).baseChange S
  u := uT hσ O.u
  ca k l x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s n => simp [LinearMap.baseChange_tmul, O.ca k l n]
    | add x y hx hy => simp only [map_add, hx, hy]
  cu k x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s n => rw [LinearMap.baseChange_tmul, uT_tmul_eq_tmul, uT_tmul_eq_tmul, LinearMap.baseChange_tmul, O.cu k n]
    | add x y hx hy => simp only [map_add, hx, hy]

variable {N' : Type} [AddCommGroup N'] [Module B N']

lemma baseChange_commutes_with_operators (O : SO γB j N) (O' : SO γB j N') (f : N →ₗ[B] N') (hf : ∀ k x, f (O.a k x) = O'.a k (f x))
    (k : Fin j) (x : S ⊗[B] N) : f.baseChange S ((bcO hσ O).a k x) = (bcO hσ O').a k (f.baseChange S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s n => simp [bcO, LinearMap.baseChange_tmul, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma baseChange_comm_bcO_u (O : SO γB j N) (O' : SO γB j N') (f : N →ₗ[B] N') (hf : ∀ x, f (O.u x) = O'.u (f x))
    (x : S ⊗[B] N) : f.baseChange S ((bcO hσ O).u x) = (bcO hσ O').u (f.baseChange S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s n => simp only [bcO, uT_tmul_eq_tmul, LinearMap.baseChange_tmul, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma mx_baseChange_eq_map {n : ℕ} (b : Basis (Fin n) B N) (F : N → N) (FT : S ⊗[B] N → S ⊗[B] N)
    (hF : ∀ i, FT (1 ⊗ₜ b i) = 1 ⊗ₜ F (b i)) :
    mx (Algebra.TensorProduct.basis S b) FT = (mx b F).map (algebraMap B S) := by
  ext i i'
  simp only [mx, Matrix.of_apply, Matrix.map_apply, Algebra.TensorProduct.basis_apply, hF,
    Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply]

lemma Ttr_nat {R0 K : Type} [CommRing R0] [CommRing K] (πB : B →+* R0) (π : S →+* K) (ψ : R0 →+* K)
    (hπ : ∀ x, π (algebraMap B S x) = ψ (πB x)) (d : Fin j → B →+ R0) (d' : Fin j → S →+ K)
    (hd : ∀ l x, d' l (algebraMap B S x) = ψ (d l x)) {n : ℕ} (U : Matrix (Fin n) (Fin n) B)
    (A : Fin j → Matrix (Fin n) (Fin n) B) :
    Ttr d' ((U.map (algebraMap B S)).map π) (fun k => (A k).map (algebraMap B S)) =
      ψ (Ttr d (U.map πB) A) := by
  unfold Ttr
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_intCast, AddMonoidHom.map_trace]
  congr 2
  have h1 : ∀ l, ((A (s l)).map (algebraMap B S)).map (d' l) = ψ.mapMatrix ((A (s l)).map (d l)) := by
    intro l; ext; simp [hd]
  have h2 : (U.map (algebraMap B S)).map π = ψ.mapMatrix (U.map πB) := by ext; simp [hπ]
  simp only [h1, h2]
  have h3 : (List.ofFn fun l => ψ.mapMatrix ((A (s l)).map (d l))) =
      (List.ofFn fun l => (A (s l)).map (d l)).map ψ.mapMatrix := by rw [List.map_ofFn]; rfl
  rw [h3, ← map_list_prod, ← map_mul]
  rfl

end BC
end ArtinGaloisProofs.SemilinearTraceIntegrality
