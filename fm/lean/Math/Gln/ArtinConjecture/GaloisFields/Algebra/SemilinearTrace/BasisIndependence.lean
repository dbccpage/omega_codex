import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.IntegralityStatements
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGaloisProofs.SemilinearTraceIntegrality
open ArtinGalois.FA

section Mx
variable {S : Type} [CommRing S] {N : Type} [AddCommGroup N] [Module S N]

def mx {ι : Type} (b : Module.Basis ι S N) (f : N → N) : Matrix ι ι S :=
  Matrix.of fun i i' => b.repr (f (b i')) i

lemma repr_semi {ι : Type} [Fintype ι] (b c : Module.Basis ι S N) {τ : S →+* S} (v : N →ₛₗ[τ] N)
    (x : N) (i : ι) : c.repr (v x) i = ∑ m, τ (b.repr x m) * c.repr (v (b m)) i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smulₛₗ, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]

lemma mx_comp_eq_mul_map {ι : Type} [Fintype ι] (b : Module.Basis ι S N) {τ : S →+* S} (v : N →ₛₗ[τ] N)
    (w : N → N) : mx b (fun x => v (w x)) = mx b v * (mx b w).map τ := by
  ext i i'
  simp only [mx, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [repr_semi b b v]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

lemma mx_change_of_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : Module.Basis ι S N) {τ : S →+* S}
    (v : N →ₛₗ[τ] N) : mx b' v = b'.toMatrix b * mx b v * (b.toMatrix b').map τ := by
  ext i i'
  simp only [mx, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, Module.Basis.toMatrix_apply]
  have h1 : ∀ x : N, b'.repr (v x) i =
      ∑ m, τ (b.repr x m) * ∑ p, b.repr (v (b m)) p * b'.repr (b p) i := by
    intro x
    rw [repr_semi b b' v x i]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    conv_lhs => rw [← b.sum_repr (v (b m))]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
  rw [h1]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => by ring

lemma matrix_map_ringHom_id {ι : Type} (M : Matrix ι ι S) : M.map (RingHom.id S) = M := by
  ext; simp

end Mx

section T
variable {S R : Type} [CommRing S] [CommRing R]

structure SO (σ : S →+* S) (j : ℕ) (N : Type) [AddCommGroup N] [Module S N] where
  a : Fin j → N →ₗ[S] N
  u : N →ₛₗ[σ] N
  ca : ∀ k l x, a k (a l x) = a l (a k x)
  cu : ∀ k x, u (a k x) = a k (u x)

variable {N : Type} [AddCommGroup N] [Module S N]

def TwistedTraceInBasis {σ : S →+* S} {j : ℕ} (π : S →+* R) (d : Fin j → S →+ R) (O : SO σ j N) {n : ℕ}
    (b : Module.Basis (Fin n) S N) : R :=
  Ttr d ((mx b O.u).map π) (fun k => mx b (O.a k))

lemma Tv_eq_of_basis (htr : TwistedTraceBasisIndependent) {σ : S →+* S} {j : ℕ} (π : S →+* R) (d : Fin j → S →+ R)
    (hd : ∀ l, IsDer π (d l)) (hσ : ∀ x, π (σ x) = π x) (O : SO σ j N) {n : ℕ}
    (b b' : Module.Basis (Fin n) S N) : TwistedTraceInBasis π d O b' = TwistedTraceInBasis π d O b := by
  have hc : ∀ k l, Commute (mx b (O.a k)) (mx b (O.a l)) := by
    intro k l
    have h1 := mx_comp_eq_mul_map b (O.a k) (O.a l)
    have h2 := mx_comp_eq_mul_map b (O.a l) (O.a k)
    rw [matrix_map_ringHom_id] at h1 h2
    have h3 : (fun x => O.a k (O.a l x)) = (fun x => O.a l (O.a k x)) := funext (O.ca k l)
    show _ * _ = _ * _
    rw [← h1, ← h2, h3]
  have hσm : ∀ M : Matrix (Fin n) (Fin n) S, (M.map σ).map π = M.map π := by
    intro M; ext; simp [hσ]
  have hu : ∀ k, Commute ((mx b O.u).map π) ((mx b (O.a k)).map π) := by
    intro k
    have h1 := mx_comp_eq_mul_map b O.u (O.a k)
    have h2 := mx_comp_eq_mul_map b (O.a k) O.u
    rw [matrix_map_ringHom_id] at h2
    have h3 : (fun x => O.u (O.a k x)) = (fun x => O.a k (O.u x)) := funext (O.cu k)
    show _ * _ = _ * _
    calc (mx b O.u).map π * (mx b (O.a k)).map π = (mx b O.u * (mx b (O.a k)).map σ).map π := by
          rw [Matrix.map_mul, hσm]
      _ = (mx b (O.a k) * mx b O.u).map π := by rw [← h1, h3, h2]
      _ = _ := Matrix.map_mul
  have key := (htr S R π j d hd).1 n ((mx b O.u).map π) (fun k => mx b (O.a k))
    (b.toMatrix b') (b'.toMatrix b) hc hu (Module.Basis.toMatrix_mul_toMatrix_flip b b')
  unfold TwistedTraceInBasis
  rw [← key]
  congr 1
  · rw [mx_change_of_basis b b' O.u, Matrix.map_mul, Matrix.map_mul, hσm]
  · funext k
    rw [mx_change_of_basis b b' (O.a k), matrix_map_ringHom_id]

lemma Tv_eq_of_basis_of_any_card (htr : TwistedTraceBasisIndependent) [Nontrivial S] {σ : S →+* S} {j : ℕ} (π : S →+* R)
    (d : Fin j → S →+ R) (hd : ∀ l, IsDer π (d l)) (hσ : ∀ x, π (σ x) = π x) (O : SO σ j N)
    {n n' : ℕ} (b : Module.Basis (Fin n) S N) (b' : Module.Basis (Fin n') S N) :
    TwistedTraceInBasis π d O b' = TwistedTraceInBasis π d O b := by
  have h1 := Module.finrank_eq_card_basis b
  have h2 := Module.finrank_eq_card_basis b'
  simp only [Fintype.card_fin] at h1 h2
  have : n' = n := by omega
  subst this
  exact Tv_eq_of_basis htr π d hd hσ O b b'

end T
end ArtinGaloisProofs.SemilinearTraceIntegrality
